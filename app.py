"""Shopify -> Odoo Online real-time order sync.

Receives Shopify order webhooks (orders/create, orders/updated,
orders/cancelled), verifies the HMAC signature, and creates/updates the
matching sale.order in Odoo via XML-RPC.

Idempotent: matches existing orders by client_order_ref = Shopify's order
"name" (e.g. "#1001"), so Shopify's at-least-once delivery retries never
create duplicates.

Required environment variables (set these in Railway's dashboard, never
commit real values to git):
    ODOO_URL       e.g. https://920d-custom.odoo.com
    ODOO_DB        e.g. 920d-custom
    ODOO_LOGIN     e.g. bheller@920dcustom.com
    ODOO_PASSWORD  Odoo password or API key
    SHOPIFY_WEBHOOK_SECRET   from Shopify admin's webhook settings

Optional -- only needed for the /dashboard read-only sync-status page:
    SHOPIFY_STORE_DOMAIN    e.g. 920d.myshopify.com
    SHOPIFY_CLIENT_ID       from the Shopify Dev Dashboard custom app
    SHOPIFY_CLIENT_SECRET   from the same app
    DASHBOARD_PASSWORD      HTTP Basic Auth password for /dashboard
"""
import base64
import hashlib
import hmac
import json
import os
import re
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import xmlrpc.client
from datetime import datetime, timedelta, timezone

from flask import Flask, Response, request, jsonify

app = Flask(__name__)

ODOO_URL = os.environ["ODOO_URL"]
ODOO_DB = os.environ["ODOO_DB"]
ODOO_LOGIN = os.environ["ODOO_LOGIN"]
ODOO_PASSWORD = os.environ["ODOO_PASSWORD"]
SHOPIFY_WEBHOOK_SECRET = os.environ["SHOPIFY_WEBHOOK_SECRET"]

SHOPIFY_STORE_DOMAIN = os.environ.get("SHOPIFY_STORE_DOMAIN")
SHOPIFY_CLIENT_ID = os.environ.get("SHOPIFY_CLIENT_ID")
SHOPIFY_CLIENT_SECRET = os.environ.get("SHOPIFY_CLIENT_SECRET")
DASHBOARD_PASSWORD = os.environ.get("DASHBOARD_PASSWORD")
SHOPIFY_API_VERSION = "2024-10"

_common = xmlrpc.client.ServerProxy(f"{ODOO_URL}/xmlrpc/2/common", allow_none=True)
_uid = _common.authenticate(ODOO_DB, ODOO_LOGIN, ODOO_PASSWORD, {})
_models = xmlrpc.client.ServerProxy(f"{ODOO_URL}/xmlrpc/2/object", allow_none=True)


def odoo(model, method, args, kwargs=None):
    return _models.execute_kw(ODOO_DB, _uid, ODOO_PASSWORD, model, method, args, kwargs or {})


def odoo_safe(model, method, args, kwargs=None):
    """Some Odoo action methods (reconcile, the invoice-wizard action, etc)
    return a value that fails XML-RPC marshalling even though the
    server-side action succeeded -- swallow only that specific failure."""
    try:
        return odoo(model, method, args, kwargs)
    except Exception as e:
        if "cannot marshal None" in str(e):
            return None
        raise


# A full-catalog inventory sync can run for minutes -- way past any
# request timeout. It runs in a background thread with its OWN xmlrpc
# connection (xmlrpc.client.ServerProxy isn't safe to share across
# threads) so it can't corrupt the main request-handling thread's Odoo
# calls -- webhooks still need to work normally while a sync is running.
_bg_models = xmlrpc.client.ServerProxy(f"{ODOO_URL}/xmlrpc/2/object", allow_none=True)


def odoo_bg(model, method, args, kwargs=None):
    return _bg_models.execute_kw(ODOO_DB, _uid, ODOO_PASSWORD, model, method, args, kwargs or {})


_inventory_sync_jobs = {}  # job_id -> {"status", "started_at", "finished_at", "results"/"error"}

# Persistent history of inventory syncs, surviving process restarts.
# Needs the Starter-plan persistent disk mounted at /data (added
# 2026-12); on any other host (local dev, a free-tier instance with no
# disk) the directory won't exist and writes/reads are skipped rather
# than crashing the sync job over a logging failure.
HISTORY_DIR = os.environ.get("INVENTORY_HISTORY_DIR", "/data")
RUNS_LOG_PATH = os.path.join(HISTORY_DIR, "inventory_sync_runs.jsonl")
SKU_HISTORY_PATH = os.path.join(HISTORY_DIR, "inventory_sku_history.jsonl")
LATEST_SNAPSHOT_PATH = os.path.join(HISTORY_DIR, "inventory_latest_snapshot.json")


# Latest full-catalog quantity-sync result, kept around so the visualizer
# always has something to show without needing a specific job_id -- a
# visitor to the page has no way to know which job_id was the last
# full-catalog one otherwise. Only ever written from a FULL run (no sku
# filter); a small manual test batch would otherwise wipe out the real
# picture with just 1-2 products. Mirrored to LATEST_SNAPSHOT_PATH on
# every write and reloaded from there at import time -- the in-memory
# dict alone doesn't survive a restart (a redeploy, or Render swapping
# instances during a zero-downtime deploy), which left the Inventory/
# Overview tabs showing "never run yet" right after every single deploy
# even though a real sync had completed minutes earlier.
_latest_inventory_snapshot = {"updated_at": None, "results": []}
try:
    with open(LATEST_SNAPSHOT_PATH, "r", encoding="utf-8") as f:
        _latest_inventory_snapshot = json.load(f)
except (OSError, ValueError):
    pass


def _record_inventory_snapshot(results):
    _latest_inventory_snapshot["updated_at"] = time.time()
    _latest_inventory_snapshot["results"] = results
    try:
        with open(LATEST_SNAPSHOT_PATH, "w", encoding="utf-8") as f:
            json.dump(_latest_inventory_snapshot, f)
    except OSError as e:
        print(f"[history] failed to write {LATEST_SNAPSHOT_PATH}: {e}")


def _append_jsonl(path, obj):
    try:
        with open(path, "a", encoding="utf-8") as f:
            f.write(json.dumps(obj) + "\n")
    except OSError as e:
        print(f"[history] failed to write {path}: {e}")


def _read_jsonl_tail(path, limit):
    """Last `limit` records, most-recent-first. Files here stay small (one
    line per run, or one per actual quantity change) so reading the whole
    file is fine -- no need for seek-from-end tricks."""
    if not os.path.exists(path):
        return []
    records = []
    try:
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    records.append(json.loads(line))
                except ValueError:
                    continue
    except OSError:
        return []
    return list(reversed(records[-limit:]))


def _record_run_log(status, progress, error=None):
    rec = {"ts": time.time(), "status": status, "done": progress.get("done"), "total": progress.get("total")}
    if error:
        rec["error"] = error
    _append_jsonl(RUNS_LOG_PATH, rec)


# Last known quantity per SKU, loaded once from SKU_HISTORY_PATH so a
# fresh process doesn't re-log every SKU as "changed" on its first run
# after a restart. Only an actual change from this gets appended --
# logging a full 1,600-row snapshot every run (every 30 min, forever)
# would turn a few-MB-a-year log into gigabytes for no benefit, since
# most SKUs don't move between runs.
_last_known_qty = {}
_sku_history_loaded = False


def _record_sku_quantity_changes(results):
    global _sku_history_loaded
    if not _sku_history_loaded:
        for rec in reversed(_read_jsonl_tail(SKU_HISTORY_PATH, 100000)):
            _last_known_qty[rec["sku"]] = rec["qty"]
        _sku_history_loaded = True
    ts = time.time()
    for r in results:
        if "error" in r or "skipped" in r or r.get("available_to_sell") is None:
            continue
        sku = r["sku"]
        qty = int(r["available_to_sell"])
        if _last_known_qty.get(sku) == qty:
            continue
        _append_jsonl(SKU_HISTORY_PATH, {"ts": ts, "sku": sku, "title": r.get("product_title"), "qty": qty})
        _last_known_qty[sku] = qty


def verify_hmac(raw_body: bytes, hmac_header: str) -> bool:
    digest = hmac.new(SHOPIFY_WEBHOOK_SECRET.encode("utf-8"), raw_body, hashlib.sha256).digest()
    computed = base64.b64encode(digest).decode()
    return hmac.compare_digest(computed, hmac_header or "")


def find_or_create_partner(shopify_order):
    email = (shopify_order.get("email") or shopify_order.get("contact_email")
             or (shopify_order.get("customer") or {}).get("email"))
    if not email:
        return None

    existing = odoo("res.partner", "search", [[("email", "=", email)]], {"limit": 1})
    if existing:
        return existing[0]

    customer = shopify_order.get("customer") or {}
    shipping = shopify_order.get("shipping_address") or {}
    name = " ".join(filter(None, [customer.get("first_name"), customer.get("last_name")])).strip() or email

    vals = {
        "name": name,
        "email": email,
        "phone": shipping.get("phone") or shopify_order.get("phone") or "",
        "street": shipping.get("address1") or "",
        "street2": shipping.get("address2") or "",
        "city": shipping.get("city") or "",
        "zip": shipping.get("zip") or "",
    }
    country_code = shipping.get("country_code")
    if country_code:
        country = odoo("res.country", "search", [[("code", "=", country_code)]], {"limit": 1})
        if country:
            vals["country_id"] = country[0]
            state_code = shipping.get("province_code")
            if state_code:
                state = odoo("res.country.state", "search", [
                    [("country_id", "=", country[0]), ("code", "=", state_code)]
                ], {"limit": 1})
                if state:
                    vals["state_id"] = state[0]
    return odoo("res.partner", "create", [vals])


def line_discount_percent(item):
    """Real per-line discount %, computed from Shopify's own discount_allocations
    (exact dollar amount actually taken off this line) -- never guessed/assumed,
    works the same regardless of how the discount was applied (code, app,
    automatic) or what rate it happens to be."""
    price = float(item.get("price") or 0.0)
    qty = item.get("quantity") or 1
    list_total = price * qty
    if list_total <= 0:
        return 0.0
    discount_total = sum(float(a.get("amount") or 0.0) for a in (item.get("discount_allocations") or []))
    return round((discount_total / list_total) * 100, 2)


def order_discount_source(shopify_order):
    """Human-readable label for WHY a discount was applied, so Odoo can
    distinguish a dealer/wholesale order from a one-off site promo. Prefers
    an explicit signal (order tags naming the wholesale app) over guessing;
    falls back to the real discount code/title Shopify used; blank if no
    discount was applied at all."""
    if not any(float(li.get("total_discount") or 0.0) > 0 for li in shopify_order.get("line_items", [])):
        return False

    tags = (shopify_order.get("tags") or "").lower()
    if "wholesale" in tags or "dealer" in tags:
        # Report the actual observed rate rather than hardcoding 40 -- if the
        # program's rate ever changes, this stays accurate automatically.
        items = shopify_order.get("line_items", [])
        pct = round(sum(line_discount_percent(i) for i in items) / len(items), 1) if items else 0
        return f"Dealer {pct:g}%"

    for app in shopify_order.get("discount_applications", []):
        code = app.get("code") or app.get("title")
        if code:
            return f"Promo: {code}"

    return "Website discount"


def get_or_create_product(sku, item):
    """Look up a product by SKU; if it genuinely doesn't exist in Odoo yet,
    create a minimal placeholder instead of silently dropping the product
    link (the historical bug this guards against: 38 old orders ended up
    with unmatched-SKU lines that never got fixed because nothing flagged
    them). The placeholder has no cost/category/BOM -- it's deliberately
    bare so it's obviously incomplete, not mistaken for a real finished
    catalog entry."""
    found = odoo("product.template", "search", [[("default_code", "=", sku)]], {"limit": 1})
    if found:
        return found[0], False
    new_id = odoo("product.template", "create", [{
        "name": item.get("name") or item.get("title") or sku,
        "default_code": sku,
        "is_storable": True,
        "sale_ok": True,
        "list_price": float(item.get("price") or 0.0),
    }])
    return new_id, True


def strip_html(html):
    if not html:
        return ""
    return re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", html)).strip()


WEIGHT_TO_KG = {"kg": 1.0, "g": 0.001, "lb": 0.453592, "oz": 0.0283495}


def create_odoo_product_from_shopify(product, variant):
    """Deliberate, full catalog-audit creation -- unlike get_or_create_product
    above (a bare emergency placeholder created mid-order so nothing gets
    silently dropped), this pulls everything real Shopify has for the
    product: description, barcode, weight, and the actual product image,
    not just name/SKU/price."""
    title = product.get("title") or variant.get("sku")
    variant_title = variant.get("title")
    if variant_title and variant_title != "Default Title":
        title = f"{title} - {variant_title}"

    # Sold on Shopify -> one of 920D's own manufactured finished goods, not
    # a purchased part -- matches the catalog-wide convention (every
    # manufactured item has "Can be Purchased" unchecked), and is what
    # makes the missing-BOM check in audit_products() apply to it at all.
    vals = {
        "name": title,
        "default_code": variant.get("sku"),
        "is_storable": True,
        "sale_ok": True,
        "purchase_ok": False,
        "list_price": float(variant.get("price") or 0.0),
    }
    if variant.get("barcode"):
        vals["barcode"] = variant["barcode"]
    description = strip_html(product.get("body_html"))
    if description:
        vals["description_sale"] = description
    weight = variant.get("weight")
    weight_unit = (variant.get("weight_unit") or "kg").lower()
    if weight and weight_unit in WEIGHT_TO_KG:
        vals["weight"] = round(float(weight) * WEIGHT_TO_KG[weight_unit], 4)

    new_id = odoo("product.template", "create", [vals])

    image_url = (product.get("image") or {}).get("src")
    if image_url:
        try:
            req = urllib.request.Request(image_url)
            with urllib.request.urlopen(req, timeout=20) as resp:
                image_b64 = base64.b64encode(resp.read()).decode()
            odoo("product.template", "write", [[new_id], {"image_1920": image_b64}])
        except Exception:
            pass  # image fetch failing shouldn't block the rest of the product existing
    return new_id


_SHIPPING_PRODUCT_ID = None


def _shipping_product_id():
    global _SHIPPING_PRODUCT_ID
    if _SHIPPING_PRODUCT_ID is None:
        found = odoo("product.product", "search", [[("name", "=", "Shipping")]], {"limit": 1})
        _SHIPPING_PRODUCT_ID = found[0] if found else None
    return _SHIPPING_PRODUCT_ID


def build_order_lines(shopify_order, new_products):
    """new_products is a list the caller passes in and this appends to --
    any SKU that had to be auto-created gets recorded there so the caller
    can post a visible chatter warning on the order (see
    _warn_new_products below)."""
    lines = []
    for item in shopify_order.get("line_items", []):
        sku = item.get("sku")
        product_id = None
        if sku:
            product_id, was_created = get_or_create_product(sku, item)
            if was_created:
                new_products.append(sku)
        line_vals = {
            "name": item.get("name") or item.get("title") or sku or "Shopify line item",
            "product_uom_qty": item.get("quantity") or 1,
            "price_unit": float(item.get("price") or 0.0),
            "discount": line_discount_percent(item),
            # Force no tax: products are intentionally configured with no
            # sales tax (Shopify is the system of record for tax actually
            # collected), but Odoo's automated tax engine will otherwise
            # inject a tax guess despite the empty product config.
            "tax_ids": [(6, 0, [])],
        }
        if product_id:
            line_vals["product_id"] = product_id
        lines.append((0, 0, line_vals))

    # Shipping is money the customer actually paid Shopify, same as any
    # other line -- without this, the sale order (and everything downstream:
    # the invoice, and the amount booked into the "920D Shopify" clearing
    # account) undercounts the real order total by the shipping charge,
    # which would show up as a permanent gap when reconciling against the
    # real bank payout. Summed rather than one line per shipping_lines
    # entry since Shopify can rarely split shipping across >1 line.
    # Uses discounted_price (what the customer actually paid), not price
    # (the undiscounted list rate) -- a free-shipping/discounted-shipping
    # promo would otherwise overcharge this line relative to what Shopify
    # really collected, same principle as line_discount_percent() above
    # for product lines.
    shipping_total = sum(float(sl.get("discounted_price") or sl.get("price") or 0.0) for sl in shopify_order.get("shipping_lines", []))
    if shipping_total > 0.01:
        shipping_product_id = _shipping_product_id()
        line_vals = {
            "name": "Shipping",
            "product_uom_qty": 1,
            "price_unit": shipping_total,
            "tax_ids": [(6, 0, [])],
        }
        if shipping_product_id:
            line_vals["product_id"] = shipping_product_id
        lines.append((0, 0, line_vals))

    return lines


def warn_new_products(order_id, new_products):
    if not new_products:
        return
    skus = ", ".join(new_products)
    try:
        odoo_safe("sale.order", "message_post", [[order_id]], {
            "body": (f"⚠️ Auto-created new product(s) for SKU(s) not yet in Odoo: "
                     f"{skus}. No cost, category, or BOM set yet -- needs review."),
        })
    except Exception:
        pass  # warning is best-effort -- never block the real order sync over it


def find_existing_order(order_ref):
    found = odoo("sale.order", "search", [[("client_order_ref", "=", order_ref)]], {"limit": 1})
    return found[0] if found else None


def extract_tracking(shopify_order):
    """Pull the tracking number/company off the first fulfillment with one,
    if any. Shopify puts real fulfillment data (tracking_company,
    tracking_number) in the order payload's fulfillments array once shipped."""
    for f in shopify_order.get("fulfillments", []):
        tracking_number = f.get("tracking_number") or (f.get("tracking_numbers") or [None])[0]
        tracking_company = f.get("tracking_company")
        if tracking_number:
            return tracking_number, tracking_company
    return None, None


_CARRIER_CACHE = {}


def find_carrier_id(tracking_company, shopify_order):
    """Match Shopify's free-text tracking_company to one of our configured
    delivery.carrier records (each has a real tracking_url template), so
    Odoo's computed Tracking URL actually populates. USPS/FedEx have
    separate Domestic/International carriers -- picked via the shipping
    country. Returns None (not fatal) if nothing matches -- the tracking
    number itself still gets saved either way."""
    if not tracking_company:
        return None

    if not _CARRIER_CACHE:
        for c in odoo("delivery.carrier", "search_read", [[]], {"fields": ["id", "name"]}):
            _CARRIER_CACHE[c["name"]] = c["id"]

    company = tracking_company.lower()
    is_us = (shopify_order.get("shipping_address") or {}).get("country_code") == "US"

    if "usps" in company or "postal" in company:
        return _CARRIER_CACHE.get("USPS Domestic" if is_us else "USPS International")
    if "fedex" in company:
        return _CARRIER_CACHE.get("Fedex US" if is_us else "Fedex International")
    if "ups" in company:
        return _CARRIER_CACHE.get("UPS")
    return None


def try_ship_delivery(order_id, shopify_order=None):
    """Validate the order's real delivery (actually deducts on-hand stock)
    if there's enough quantity to fully cover it -- matches real-world
    reality for a live order (unlike the historical backfill, which
    deliberately avoided real stock movement since that history was already
    baked into current on-hand counts). If stock is short, don't force it
    negative -- flag x_delivery_review_needed and leave it for manual
    review. QuickBooks remains the source of truth for inventory in the
    meantime, so an occasional gap here isn't catastrophic, just needs a
    human look."""
    pickings = odoo("stock.picking", "search_read",
        [[("sale_id", "=", order_id), ("state", "not in", ("done", "cancel"))]],
        {"fields": ["id", "move_ids"]})
    if not pickings:
        return

    move_ids = [m for p in pickings for m in p["move_ids"]]
    if not move_ids:
        return
    moves = odoo("stock.move", "read", move_ids, {"fields": ["id", "product_id", "product_uom_qty"]})

    product_ids = list({m["product_id"][0] for m in moves})
    qty_available = {p["id"]: p["qty_available"] for p in odoo("product.product", "read", [product_ids], {"fields": ["qty_available"]})}

    # Sum demand per product across all moves on this order, in case the
    # same product appears on more than one line/move.
    demand_by_product = {}
    for m in moves:
        pid = m["product_id"][0]
        demand_by_product[pid] = demand_by_product.get(pid, 0) + m["product_uom_qty"]

    if any(qty_available.get(pid, 0) < qty for pid, qty in demand_by_product.items()):
        odoo("sale.order", "write", [[order_id], {"x_delivery_review_needed": True}])
        return

    # carrier_tracking_url is a read-only field computed from carrier_id's
    # tracking_url template + carrier_tracking_ref -- setting both is what
    # actually makes the clickable link populate, not just the ref alone.
    tracking_number, tracking_company = extract_tracking(shopify_order or {})
    carrier_id = find_carrier_id(tracking_company, shopify_order or {})

    for m in moves:
        odoo("stock.move", "write", [[m["id"]], {"quantity": m["product_uom_qty"]}])
    for p in pickings:
        if tracking_number:
            update_vals = {"carrier_tracking_ref": tracking_number}
            if carrier_id:
                update_vals["carrier_id"] = carrier_id
            odoo("stock.picking", "write", [[p["id"]], update_vals])
        try:
            odoo("stock.picking", "button_validate", [[p["id"]]])
        except Exception:
            odoo("sale.order", "write", [[order_id], {"x_delivery_review_needed": True}])


BACKORDER_MO_CAP = 10


def split_into_batches(qty, cap=BACKORDER_MO_CAP):
    """15 -> [10, 5]; 25 -> [10, 10, 5]."""
    batches = []
    remaining = qty
    while remaining > 0:
        batch = min(cap, remaining)
        batches.append(batch)
        remaining -= batch
    return batches


def create_backorder_mos(order_id, order_ref):
    """Create an MO for the full ordered quantity of every storable line on
    order_id -- deliberately ignores on-hand stock entirely (Bennett wants
    a build order for what was sold, every time, not just the shortfall).
    Safe to call more than once: dedups on (origin, product_id) rather than
    sale_line_id, because draft-order edits fully delete+recreate
    sale.order.line rows (see the (5,0,0) rebuild above), which would make
    a sale_line_id-keyed dedup check silently miss."""
    order_lines = odoo("sale.order.line", "search_read",
        [[("order_id", "=", order_id), ("product_id", "!=", False)]],
        {"fields": ["id", "product_id", "product_uom_qty"]})
    if not order_lines:
        return

    product_ids = list({l["product_id"][0] for l in order_lines})
    products = {p["id"]: p for p in odoo("product.template", "read",
        [product_ids], {"fields": ["is_storable", "uom_id"]})}

    origin = f"Shopify backorder: {order_ref}"

    for line in order_lines:
        product_id = line["product_id"][0]
        product = products.get(product_id)
        if not product or not product["is_storable"]:
            continue  # service products excluded -- can't manufacture those

        qty_ordered = line["product_uom_qty"] or 0
        if qty_ordered <= 0:
            continue

        # These products carry the native MTO route (for manually-created
        # orders, so Odoo auto-links an MO on confirm). That means the
        # action_confirm() call above may have ALSO just created its own
        # native MO for this exact line -- auto-confirmed, no batching, no
        # x_sale_order_id, not what the floor process expects. Cancel it
        # on every call, including reprocessing of an order whose real MO
        # already exists -- a native dupe from THIS call's action_confirm()
        # would otherwise survive the "already" skip below. Matches how
        # Bennett already resolved this by hand for the first batch of
        # duplicates on 2026-11-09, and again for WH/MO/00523 on 2026-12-22
        # after the same gap let a second native dupe slip through.
        native_dupes = odoo("mrp.production", "search",
            [[("sale_line_id", "=", line["id"]), ("x_sale_order_id", "=", False),
              ("state", "not in", ["cancel", "done"])]])
        for dupe_id in native_dupes:
            try:
                odoo("mrp.production", "action_cancel", [[dupe_id]])
            except Exception:
                pass  # best-effort -- the real MO still gets created below

        already = odoo("mrp.production", "search",
            [[("origin", "=", origin), ("product_id", "=", product_id)]], {"limit": 1})
        if already:
            continue

        for batch_qty in split_into_batches(qty_ordered):
            # Left in "draft" deliberately -- Bennett wants "Confirmed" (=
            # Awaiting Build) to mean the work order has actually been
            # printed and handed to the floor. Draft MOs can still be
            # printed fine; a person clicks Odoo's native "Confirm" button
            # once they've done that, which is what moves it into the
            # Awaiting Build queue the scanning app looks for.
            odoo("mrp.production", "create", [{
                "product_id": product_id,
                "product_qty": batch_qty,
                # the920d-custom (19.0 stable) uses "product_uom_id" here --
                # the old 920d-custom.odoo.com (saas~19.4) used "uom_id" for
                # the same concept; same drift already documented/fixed for
                # mrp.bom.line in import_catalog_snapshot.py.
                "product_uom_id": product["uom_id"][0],
                "origin": origin,
                "sale_line_id": line["id"],
                # Native "Sale" smart button on the MO reads sale_line_id
                # directly and already works. x_sale_order_id is a custom
                # field that drives the reverse direction (a "Manufacturing
                # Orders" section on the Sale Order form) since Odoo's own
                # mrp_production_count/ids there are computed through the
                # procurement/stock-move chain, which this catalog doesn't
                # use yet (no BOM routing configured).
                "x_sale_order_id": order_id,
            }])


_MISC_JOURNAL_ID = None
_SALES_JOURNAL_ID = None
_SHOPIFY_BANK_ACCOUNT_ID = None


def _misc_journal_id():
    global _MISC_JOURNAL_ID
    if _MISC_JOURNAL_ID is None:
        _MISC_JOURNAL_ID = odoo("account.journal", "search", [[("code", "=", "SHOP")]], {"limit": 1})[0]
    return _MISC_JOURNAL_ID


def _sales_journal_id():
    global _SALES_JOURNAL_ID
    if _SALES_JOURNAL_ID is None:
        _SALES_JOURNAL_ID = odoo("account.journal", "search", [[("code", "=", "SALE")]], {"limit": 1})[0]
    return _SALES_JOURNAL_ID


def _shopify_bank_account_id():
    global _SHOPIFY_BANK_ACCOUNT_ID
    if _SHOPIFY_BANK_ACCOUNT_ID is None:
        _SHOPIFY_BANK_ACCOUNT_ID = odoo("account.account", "search", [[("name", "=", "920D Shopify")]], {"limit": 1})[0]
    return _SHOPIFY_BANK_ACCOUNT_ID


def auto_invoice_and_pay(order_id, order_ref):
    """Shopify has already collected real payment for this order --
    financial_status is exactly "paid" by the time this is called (checked
    by the caller). Odoo should reflect that immediately instead of
    sitting in "To Invoice"/"Not Paid" waiting on someone to click through
    the invoice + register-payment flow by hand for every single order.

    Creates a regular invoice (sale.advance.payment.inv wizard -- the
    underlying _create_invoices is a private method, not RPC-callable) for
    the full order, posts it, then settles it with a direct reconciling
    journal entry against the "920D Shopify" account (the real payout
    account Shopify Payments deposits into). Deliberately NOT using
    account.payment/Register Payment here -- verified directly (2026-09)
    that it only flips payment_state to "in_payment" without actually
    reconciling the AR line (amount_residual stays untouched), even on a
    clean single-invoice test with no historical data involved. The manual
    settlement-move-and-reconcile approach is the one proven to actually
    zero out the residual, throughout this whole migration project.
    """
    # Guard against ever creating a second invoice for the same order --
    # x_invoice_checked is meant to prevent a re-call (webhook retry, or the
    # dashboard's manual "Fix" button firing twice), but it's set in a
    # separate write AFTER this function returns, so a crash/retry between
    # "invoice created" and "flag saved" would otherwise re-run this whole
    # function and produce a second, split invoice for the same order (this
    # happened for real with the shipping-line backfill on 920-36537/38/39,
    # cleaned up by hand -- this check is what stops it happening again,
    # for any future cause, not just that specific one).
    existing_invoice = odoo("account.move", "search",
        [[("invoice_origin", "=", order_ref), ("move_type", "=", "out_invoice"), ("state", "!=", "cancel")]], {"limit": 1})
    if existing_invoice:
        return

    wiz_ctx = {"active_model": "sale.order", "active_ids": [order_id], "active_id": order_id}
    wiz_id = odoo("sale.advance.payment.inv", "create", [{"advance_payment_method": "delivered"}], {"context": wiz_ctx})
    odoo_safe("sale.advance.payment.inv", "create_invoices", [[wiz_id]], {"context": wiz_ctx})

    invoices = odoo("account.move", "search_read",
        [[("invoice_origin", "=", order_ref), ("move_type", "=", "out_invoice"), ("state", "=", "draft")]],
        {"fields": ["id"]})
    for inv in invoices:
        inv_id = inv["id"]
        # Default invoice numbering continues the "920-XXXXX" sequence that
        # pre-dates this migration, which is confusingly similar to
        # Shopify's own order-number format (also "920-XXXXX", coincidence
        # of branding, not the same counter). Force these onto the
        # dedicated "Sales" (SALE) journal instead, which has no entangled
        # history and numbers cleanly as SALE/2026/00001 -- distinct at a
        # glance from any Shopify order number.
        odoo("account.move", "write", [[inv_id], {"journal_id": _sales_journal_id()}])
        odoo("account.move", "action_post", [[inv_id]])
        ar_lines = odoo("account.move.line", "search_read",
            [[("move_id", "=", inv_id), ("account_id.account_type", "=", "asset_receivable")]],
            {"fields": ["id", "account_id", "partner_id", "debit", "credit"]})
        if not ar_lines:
            continue
        amt = sum(l["debit"] - l["credit"] for l in ar_lines)
        if abs(amt) < 0.01:
            continue
        settle_id = odoo("account.move", "create", [{
            "journal_id": _misc_journal_id(),
            "ref": f"Shopify auto-pay for {order_ref}",
            "line_ids": [
                (0, 0, {"account_id": _shopify_bank_account_id(), "name": f"Shopify auto-payment - {order_ref}", "debit": amt, "credit": 0.0}),
                (0, 0, {"account_id": ar_lines[0]["account_id"][0], "partner_id": ar_lines[0]["partner_id"][0] if ar_lines[0]["partner_id"] else False,
                        "name": f"Shopify auto-payment - {order_ref}", "debit": 0.0, "credit": amt}),
            ],
        }])
        odoo("account.move", "action_post", [[settle_id]])
        settle_line = odoo("account.move.line", "search_read",
            [[("move_id", "=", settle_id), ("account_id.account_type", "=", "asset_receivable")]], {"fields": ["id"]})[0]
        odoo_safe("account.move.line", "reconcile", [[l["id"] for l in ar_lines] + [settle_line["id"]]])


def total_refunded(shopify_order):
    """Sum of all successful refund transactions Shopify has recorded
    against this order so far. Shopify's order payload carries a growing
    "refunds" array (one entry per refund event, each with its own
    transactions) -- this is always the cumulative total, not just the
    latest refund, which is why the caller diffs it against
    x_refunded_amount rather than treating it as a delta directly."""
    total = 0.0
    for refund in shopify_order.get("refunds", []):
        for txn in refund.get("transactions", []):
            if txn.get("kind") == "refund" and txn.get("status") == "success":
                total += float(txn.get("amount") or 0.0)
    return total


def process_refund(order_id, order_ref, refund_amount):
    """Mirror image of auto_invoice_and_pay: issues a credit note for the
    refunded amount against the original invoice, then settles it with a
    reversing journal entry showing the cash actually leaving the "920D
    Shopify" payout account back to the customer. Only meaningful once the
    order's already been through auto_invoice_and_pay (there must be a
    posted invoice to credit against) -- a no-op otherwise."""
    orig_invoice = odoo("account.move", "search_read",
        [[("invoice_origin", "=", order_ref), ("move_type", "=", "out_invoice"), ("state", "=", "posted")]],
        {"fields": ["id", "partner_id"], "limit": 1})
    if not orig_invoice:
        return
    inv = orig_invoice[0]

    credit_note_id = odoo("account.move", "create", [{
        "move_type": "out_refund",
        "partner_id": inv["partner_id"][0],
        "invoice_origin": order_ref,
        "ref": f"Shopify refund for {order_ref}",
        "journal_id": _sales_journal_id(),
        "invoice_line_ids": [(0, 0, {
            "name": f"Shopify refund for {order_ref}",
            "quantity": 1,
            "price_unit": refund_amount,
            "tax_ids": [(6, 0, [])],
        })],
    }])
    odoo("account.move", "action_post", [[credit_note_id]])

    cn_ar = odoo("account.move.line", "search_read",
        [[("move_id", "=", credit_note_id), ("account_id.account_type", "=", "asset_receivable")]],
        {"fields": ["id", "account_id"]})
    if not cn_ar:
        return

    settle_id = odoo("account.move", "create", [{
        "journal_id": _misc_journal_id(),
        "ref": f"Shopify refund settlement for {order_ref}",
        "line_ids": [
            (0, 0, {"account_id": cn_ar[0]["account_id"][0], "partner_id": inv["partner_id"][0],
                    "name": f"Shopify refund - {order_ref}", "debit": refund_amount, "credit": 0.0}),
            (0, 0, {"account_id": _shopify_bank_account_id(), "name": f"Shopify refund - {order_ref}", "debit": 0.0, "credit": refund_amount}),
        ],
    }])
    odoo("account.move", "action_post", [[settle_id]])
    settle_ar = odoo("account.move.line", "search_read",
        [[("move_id", "=", settle_id), ("account_id.account_type", "=", "asset_receivable")]], {"fields": ["id"]})[0]
    odoo_safe("account.move.line", "reconcile", [[l["id"] for l in cn_ar] + [settle_ar["id"]]])


def cancel_or_flag_mos(order_ref):
    """Shopify order cancellations have no equivalent for a build that's
    already in progress or finished -- so this splits on MO state instead
    of blindly cancelling: anything not yet built is safe to cancel
    outright (the floor should stop), anything already "done" gets a
    chatter flag instead since the physical item (and the builder's pay
    for it) already exists and needs a human decision, not a silent
    deletion."""
    origin = f"Shopify backorder: {order_ref}"
    mos = odoo("mrp.production", "search_read", [[("origin", "=", origin)]], {"fields": ["id", "state", "name"]})
    for mo in mos:
        if mo["state"] == "done":
            odoo_safe("mrp.production", "message_post", [[mo["id"]]], {
                "body": f"Shopify order {order_ref} was cancelled AFTER this build was already marked Done -- review whether it needs to be reworked or returned to stock."
            })
        elif mo["state"] != "cancel":
            try:
                odoo("mrp.production", "write", [[mo["id"]], {"state": "cancel"}])
            except Exception:
                odoo_safe("mrp.production", "message_post", [[mo["id"]]], {
                    "body": f"Shopify order {order_ref} was cancelled but this MO could not be auto-cancelled -- needs manual review."
                })


def cancel_or_flag_pickings(order_ref, sale_order_id):
    """Mirrors cancel_or_flag_mos's safety split, but for the delivery
    itself: a full refund means the package shouldn't go out, but only if
    it hasn't gone out already. Anything not yet done is safe to cancel
    outright (releases the reservation back to stock); anything already
    done gets a chatter flag instead since the item (and the question of
    whether it needs to come back) now needs a human decision, not a
    silent rewrite of history."""
    pickings = odoo("stock.picking", "search_read",
        [[("sale_id", "=", sale_order_id), ("state", "!=", "cancel")]], {"fields": ["id", "state", "name"]})
    for p in pickings:
        if p["state"] == "done":
            odoo_safe("stock.picking", "message_post", [[p["id"]]], {
                "body": f"Shopify order {order_ref} was fully refunded AFTER this delivery was already done -- review whether the item needs to come back to stock."
            })
        else:
            try:
                odoo("stock.picking", "action_cancel", [[p["id"]]])
            except Exception:
                odoo_safe("stock.picking", "message_post", [[p["id"]]], {
                    "body": f"Shopify order {order_ref} was fully refunded but this delivery could not be auto-cancelled -- needs manual review."
                })


def find_order_by_shopify_id(shopify_order_id):
    if not shopify_order_id:
        return None
    found = odoo("sale.order", "search", [[("x_shopify_order_id", "=", str(shopify_order_id))]], {"limit": 1})
    return found[0] if found else None


def describe_return_items(payload):
    items = []
    for li in payload.get("return_line_items", []):
        qty = li.get("quantity")
        reason = li.get("return_reason") or ""
        items.append(f"{qty}x (reason: {reason})" if reason else f"{qty}x")
    return ", ".join(items) if items else "(no line item detail)"


def handle_return_webhook(topic, payload):
    """Returns only get visibility (chatter note + a flag) here, never an
    automatic stock/refund action -- a returned item needs physical
    inspection before it's safe to say it's resellable, and the actual
    money movement still arrives separately through the normal refund
    path (total_refunded/process_refund above) once Shopify issues it.
    Silently no-ops if the order predates x_shopify_order_id being
    tracked (set at order creation, see shopify_webhook below) -- nothing
    to attach the note to in that case."""
    order_id = find_order_by_shopify_id(payload.get("order_id"))
    if not order_id:
        return

    items_desc = describe_return_items(payload)
    return_name = payload.get("name") or payload.get("id")

    if topic == "returns/request":
        odoo("sale.order", "write", [[order_id], {"x_has_open_return": True}])
        body = f"Shopify return {return_name} requested: {items_desc}. Awaiting approval."
    elif topic == "returns/approve":
        body = f"Shopify return {return_name} approved: {items_desc}. Awaiting item(s) back."
    elif topic == "returns/decline":
        odoo("sale.order", "write", [[order_id], {"x_has_open_return": False}])
        body = f"Shopify return {return_name} declined: {items_desc}."
    elif topic == "returns/cancel":
        odoo("sale.order", "write", [[order_id], {"x_has_open_return": False}])
        body = f"Shopify return {return_name} was cancelled."
    elif topic == "returns/close":
        odoo("sale.order", "write", [[order_id], {"x_has_open_return": False}])
        body = (f"Shopify return {return_name} closed: {items_desc}. "
                f"Any refund is handled separately via the normal refund sync.")
    else:
        return

    odoo_safe("sale.order", "message_post", [[order_id]], {"body": body})


def sync_order_from_payload(payload):
    """Core order-sync logic: create-or-update the matching sale.order from
    a real Shopify order payload, plus everything downstream of that
    (confirm, backorder MOs, auto-invoice, refunds, delivery/lock). Shared
    by the live webhook (orders/create, orders/updated) AND the dashboard's
    manual "Fix: create in Odoo" action for orders the webhook never
    caught -- both need the exact same real behavior, not a simplified
    duplicate that could silently diverge from it over time."""
    order_ref = payload.get("name") or str(payload.get("id"))
    existing_id = find_existing_order(order_ref)
    partner_id = find_or_create_partner(payload)
    if not partner_id:
        raise ValueError("no customer email on order")

    discount_source = order_discount_source(payload)
    new_products = []

    if existing_id:
        existing = odoo("sale.order", "read", [[existing_id]], {"fields": ["state", "x_invoice_checked", "x_backorder_checked", "x_refunded_amount", "amount_total"]})[0]
        existing_state = existing["state"]
        invoice_checked = existing["x_invoice_checked"]
        backorder_checked = existing["x_backorder_checked"]
        already_refunded = existing["x_refunded_amount"] or 0.0
        existing_amount_total = existing["amount_total"] or 0.0
        update_vals = {"partner_id": partner_id, "x_discount_source": discount_source}
        if existing_state == "draft":
            # Safe to fully rebuild lines only pre-confirmation -- Odoo
            # blocks removing lines from a confirmed order (invoicing/
            # delivery tracking), so confirmed orders keep their
            # original lines and only get header fields refreshed here.
            update_vals["order_line"] = [(5, 0, 0)] + build_order_lines(payload, new_products)
        odoo("sale.order", "write", [[existing_id], update_vals])
        new_id = existing_id
    else:
        invoice_checked = False
        backorder_checked = False
        already_refunded = 0.0
        existing_amount_total = 0.0  # brand-new order, nothing to compare a refund against yet
        new_id = odoo("sale.order", "create", [{
            # Explicitly set name = order_ref so the Odoo order number
            # IS the Shopify order number (e.g. "920-36218") instead of
            # Odoo's own auto-generated S00001-style sequence. This only
            # bypasses the sequence for this one record -- it keeps
            # counting normally for anything else that doesn't set name.
            "name": order_ref,
            "partner_id": partner_id,
            "client_order_ref": order_ref,
            "x_discount_source": discount_source,
            # Stored so a later Return webhook (a separate Shopify
            # resource that only carries the numeric order_id, never
            # the human-readable order name/number) can find this
            # order directly -- no callback to Shopify's API needed.
            "x_shopify_order_id": str(payload.get("id") or ""),
            "order_line": build_order_lines(payload, new_products),
        }])
    warn_new_products(new_id, new_products)

    financial_status = payload.get("financial_status")
    if financial_status in ("paid", "partially_paid") or payload.get("confirmed"):
        try:
            # NOTE: do NOT pass skip_procurement here -- found 2026-11-19
            # that it doesn't just suppress the native-MTO manufacturing
            # order, it suppresses ALL procurement-triggered stock rules,
            # including the customer delivery itself. Every order confirmed
            # with that flag (2026-11-09 through today) got zero delivery
            # and never left stock. The MTO-duplicate problem it was meant
            # to fix is instead handled below, reactively, by cancelling
            # whichever native MO this produces once create_backorder_mos()
            # is about to create the real one for the same line.
            odoo("sale.order", "action_confirm", [[new_id]])
        except Exception:
            pass  # already confirmed or not confirmable yet -- not fatal

        # Only start production once payment is real -- avoids committing
        # shop floor capacity to orders that might not go through. Gated
        # on x_backorder_checked (not "is this a new order") so a
        # mid-request failure-and-retry doesn't silently skip it forever.
        if not backorder_checked:
            create_backorder_mos(new_id, order_ref)
            odoo("sale.order", "write", [[new_id], {"x_backorder_checked": True}])

        # Only auto-invoice+pay on a real, fully-paid order -- a
        # partially_paid order genuinely only has PART of the money in,
        # so auto-marking the whole invoice paid would misrepresent
        # reality. Gated on x_invoice_checked (not "is this new") so a
        # mid-request failure-and-retry doesn't silently skip it forever.
        if financial_status == "paid" and not invoice_checked:
            try:
                auto_invoice_and_pay(new_id, order_ref)
            except Exception:
                pass  # invoicing issue -- not fatal, doesn't block the order sync itself
            odoo("sale.order", "write", [[new_id], {"x_invoice_checked": True}])

    # Refunds (full or partial) land as orders/updated webhooks with a
    # growing "refunds" array and financial_status flipped to
    # "refunded"/"partially_refunded" -- handled independently of the
    # block above since a refund can arrive well after the order was
    # paid+invoiced, with financial_status no longer even "paid" by
    # then. Only meaningful once there's a real invoice to credit
    # against (invoice_checked), and diffed against what's already
    # been processed so Shopify's at-least-once retries never double
    # the reversal.
    if invoice_checked:
        refunded_now = total_refunded(payload)
        delta = refunded_now - already_refunded
        if delta > 0.01:
            try:
                process_refund(new_id, order_ref, delta)
                odoo("sale.order", "write", [[new_id], {"x_refunded_amount": refunded_now}])
                # Only a FULL refund implies the shipment itself should
                # stop -- a partial refund (price adjustment, goodwill
                # credit, etc.) says nothing about whether the order
                # still ships, so leave pickings alone in that case.
                if existing_amount_total and refunded_now >= existing_amount_total - 0.01:
                    cancel_or_flag_pickings(order_ref, new_id)
            except Exception as e:
                odoo_safe("sale.order", "message_post", [[new_id]], {
                    "body": f"Shopify refund of ${delta:.2f} could not be auto-reconciled ({str(e)[:300]}) -- needs manual review."
                })

    # "Completed" = locked. An order is only truly done once it's fully
    # paid AND fully shipped -- partial payment or partial fulfillment
    # doesn't count. Checked on every delivery (create + updates) since
    # fulfillment almost always happens via a later orders/updated
    # webhook, not the initial create. Idempotent: writing locked=True
    # on an already-locked order is a harmless no-op.
    if financial_status == "paid" and payload.get("fulfillment_status") == "fulfilled":
        try:
            try_ship_delivery(new_id, payload)
        except Exception:
            pass  # delivery issue -- not fatal, doesn't block the order sync itself
        try:
            odoo("sale.order", "write", [[new_id], {"locked": True}])
        except Exception:
            pass  # not confirmed yet or otherwise not lockable -- not fatal

    return new_id


# Frozen ahead of the Odoo 19 stable cutover -- orders keep flowing into
# Shopify normally, but nothing gets written into (the soon-to-be-retired)
# Odoo during this window, so there's nothing live for the new database to
# miss or double up on once it goes live on this date. Returning 200
# (rather than erroring or going offline) is deliberate: Shopify's webhook
# retry budget is finite, and a real error/downtime response risks it
# giving up and losing the delivery before this window even ends.
ORDERS_PAUSED_UNTIL = datetime(2026, 11, 1, tzinfo=timezone.utc)


@app.route("/webhook/shopify", methods=["POST"])
def shopify_webhook():
    raw_body = request.get_data()
    hmac_header = request.headers.get("X-Shopify-Hmac-Sha256", "")
    if not verify_hmac(raw_body, hmac_header):
        return jsonify({"error": "invalid signature"}), 401

    if datetime.now(timezone.utc) < ORDERS_PAUSED_UNTIL:
        return jsonify({"status": "paused", "reason": "Odoo sync paused until cutover to the new database"}), 200

    topic = request.headers.get("X-Shopify-Topic", "")
    payload = json.loads(raw_body)

    # The check above only guards the pause *window* by wall-clock time, so
    # once the cutover date arrives it opens for ALL webhooks -- including
    # orders/updated firing today for an order that was actually placed
    # before cutover (e.g. a late fulfillment edit, a tag change, a refund
    # touch). Those pre-cutover orders were never meant to be CREATED in
    # Odoo via live sync -- but one that's already in Odoo (created during
    # the brief post-cutover leak, or legitimately pre-existing) still
    # needs to receive real updates (fulfillment, refunds, cancellations),
    # so this only blocks the create path, never updates to an order that
    # already exists. Payloads without a created_at (e.g. returns/*,
    # handled separately below) skip this check and fall through unaffected.
    order_created_at = payload.get("created_at")
    if order_created_at:
        try:
            order_created_dt = datetime.fromisoformat(order_created_at)
        except ValueError:
            order_created_dt = None
        if order_created_dt and order_created_dt < ORDERS_PAUSED_UNTIL:
            pre_cutover_order_ref = payload.get("name") or str(payload.get("id"))
            if not find_existing_order(pre_cutover_order_ref):
                return jsonify({
                    "status": "skipped",
                    "reason": "order predates cutover and isn't in Odoo yet, not live-created",
                }), 200

    # Returns are a separate Shopify resource, not an Order payload -- their
    # JSON only carries the numeric order_id (never the order name/number),
    # so this is handled entirely separately from the order-sync logic
    # below, matched via x_shopify_order_id instead of client_order_ref.
    if topic.startswith("returns/"):
        try:
            handle_return_webhook(topic, payload)
            return jsonify({"status": "ok", "topic": topic}), 200
        except Exception as e:
            return jsonify({"error": str(e)}), 500

    order_ref = payload.get("name") or str(payload.get("id"))

    # In-person sales are handled entirely in Odoo's own POS app, not synced
    # from Shopify -- skip anything that came from Shopify POS so the two
    # never double-book the same physical sale.
    if (payload.get("source_name") or "").lower() == "pos":
        return jsonify({"status": "skipped", "reason": "pos order, handled natively in Odoo", "order_ref": order_ref}), 200

    try:
        if topic == "orders/cancelled":
            existing_id = find_existing_order(order_ref)
            if existing_id:
                existing = odoo("sale.order", "read", [[existing_id]], {"fields": ["x_invoice_checked", "amount_total"]})[0]
                cancel_or_flag_mos(order_ref)
                if existing["x_invoice_checked"] and existing["amount_total"]:
                    # Odoo blocks cancelling an order that's already been
                    # invoiced -- a full reversing credit note is the real
                    # equivalent (same mechanism as a partial refund, just
                    # for the whole amount) instead of letting this throw.
                    try:
                        process_refund(existing_id, order_ref, existing["amount_total"])
                        odoo("sale.order", "write", [[existing_id], {"x_refunded_amount": existing["amount_total"]}])
                        odoo_safe("sale.order", "message_post", [[existing_id]], {
                            "body": "Shopify cancelled this order after it was already invoiced -- issued a full reversing credit note instead of blocking the cancel."
                        })
                    except Exception as e:
                        odoo_safe("sale.order", "message_post", [[existing_id]], {
                            "body": f"Shopify cancelled this order but the reversing credit note failed ({str(e)[:300]}) -- needs manual review."
                        })
                else:
                    try:
                        odoo("sale.order", "action_cancel", [[existing_id]])
                    except Exception as e:
                        odoo_safe("sale.order", "message_post", [[existing_id]], {
                            "body": f"Shopify cancelled this order but Odoo could not auto-cancel it ({str(e)[:300]}) -- needs manual review."
                        })
            return jsonify({"status": "cancelled", "order_ref": order_ref}), 200

        new_id = sync_order_from_payload(payload)
        return jsonify({"status": "ok", "order_ref": order_ref, "odoo_order_id": new_id}), 200
    except Exception as e:
        return jsonify({"error": str(e)}), 500


def shopify_access_token():
    """Dev Dashboard custom apps (required for any new custom app since
    Shopify retired legacy custom apps in Jan 2026) don't hand out a
    static Admin API token -- this requests a fresh one via the client
    credentials grant every time instead. It's valid 24h, but re-fetching
    per dashboard load is simpler and cheap enough not to bother caching."""
    data = urllib.parse.urlencode({
        "grant_type": "client_credentials",
        "client_id": SHOPIFY_CLIENT_ID,
        "client_secret": SHOPIFY_CLIENT_SECRET,
    }).encode()
    req = urllib.request.Request(f"https://{SHOPIFY_STORE_DOMAIN}/admin/oauth/access_token", data=data)
    with urllib.request.urlopen(req, timeout=15) as resp:
        return json.loads(resp.read())["access_token"]


def fetch_recent_shopify_orders(token, days):
    """Paginates via the Link header's rel="next" URL -- Shopify's REST
    cursor-based pagination requires following that exact URL rather than
    constructing subsequent pages manually (page_info tokens aren't
    reusable across different query params)."""
    requested_since = datetime.now(timezone.utc) - timedelta(days=days)
    # The new database starts with zero orders by design -- every order
    # before the cutover will always show as "missing from Odoo" and is
    # pure noise until that date actually arrives, so the audit window
    # never reaches earlier than the cutover regardless of "days back".
    since_dt = max(requested_since, ORDERS_PAUSED_UNTIL)
    since = since_dt.strftime("%Y-%m-%dT%H:%M:%SZ")
    url = (f"https://{SHOPIFY_STORE_DOMAIN}/admin/api/{SHOPIFY_API_VERSION}/orders.json"
           f"?status=any&limit=250&created_at_min={urllib.parse.quote(since)}")
    orders = []
    while url:
        req = urllib.request.Request(url, headers={"X-Shopify-Access-Token": token})
        with urllib.request.urlopen(req, timeout=20) as resp:
            link_header = resp.headers.get("Link", "") or ""
            data = json.loads(resp.read())
        orders.extend(data.get("orders", []))
        url = None
        for part in link_header.split(","):
            if 'rel="next"' in part:
                url = part.split(";")[0].strip().strip("<> ")
    return orders


def fetch_all_shopify_products(token):
    """Same Link-header pagination pattern as fetch_recent_shopify_orders,
    just for the full catalog instead of a date-windowed set of orders --
    there's no meaningful "days back" concept for a product catalog."""
    url = f"https://{SHOPIFY_STORE_DOMAIN}/admin/api/{SHOPIFY_API_VERSION}/products.json?limit=250"
    products = []
    while url:
        req = urllib.request.Request(url, headers={"X-Shopify-Access-Token": token})
        with urllib.request.urlopen(req, timeout=30) as resp:
            link_header = resp.headers.get("Link", "") or ""
            data = json.loads(resp.read())
        products.extend(data.get("products", []))
        url = None
        for part in link_header.split(","):
            if 'rel="next"' in part:
                url = part.split(";")[0].strip().strip("<> ")
    return products


def fetch_all_shopify_products_slim(token):
    """Same pagination as fetch_all_shopify_products, but asks Shopify for
    only id/title/variants -- the full-catalog version includes body_html,
    images, etc. for every one of 2000+ products, which is what pushed the
    first full-catalog inventory-sync attempt over Render's timeout.
    Variants still come back with sku/inventory_item_id/inventory_management/
    inventory_policy, everything compute_available_to_sell's caller needs.
    product_type included too -- cheap (Shopify just returns one more key
    per product) and lets the inventory tab group by it."""
    url = (f"https://{SHOPIFY_STORE_DOMAIN}/admin/api/{SHOPIFY_API_VERSION}/products.json"
           f"?limit=250&fields=id,title,product_type,variants")
    products = []
    while url:
        req = urllib.request.Request(url, headers={"X-Shopify-Access-Token": token})
        with urllib.request.urlopen(req, timeout=30) as resp:
            link_header = resp.headers.get("Link", "") or ""
            data = json.loads(resp.read())
        products.extend(data.get("products", []))
        url = None
        for part in link_header.split(","):
            if 'rel="next"' in part:
                url = part.split(";")[0].strip().strip("<> ")
    return products


def fetch_shopify_order_by_name(token, name):
    """Looks up one real order's full payload by its Shopify name (e.g.
    "920-36449") -- used by the dashboard's "Fix" action, which only knows
    the order name from the audit, not the full order JSON the way the
    live webhook already has it handed to it."""
    url = (f"https://{SHOPIFY_STORE_DOMAIN}/admin/api/{SHOPIFY_API_VERSION}/orders.json"
           f"?status=any&name={urllib.parse.quote(name)}")
    req = urllib.request.Request(url, headers={"X-Shopify-Access-Token": token})
    with urllib.request.urlopen(req, timeout=20) as resp:
        data = json.loads(resp.read())
    orders = data.get("orders", [])
    return orders[0] if orders else None


def audit_products():
    """Checks every real Shopify SKU (one per variant) against Odoo's
    catalog by default_code. Deliberately one-directional (Shopify -> Odoo
    only, not the reverse): Odoo's catalog also contains thousands of raw-
    material/component products that were never meant to be sellable on
    Shopify at all, so "Odoo products missing from Shopify" would mostly
    be noise, not real gaps. A SKU sold on Shopify with nothing matching
    in Odoo is the one direction that's unambiguously a real problem."""
    token = shopify_access_token()
    shopify_products = fetch_all_shopify_products(token)

    skus, sku_info = [], {}
    for p in shopify_products:
        for v in p.get("variants", []):
            sku = (v.get("sku") or "").strip()
            if not sku or sku in sku_info:
                continue
            skus.append(sku)
            sku_info[sku] = {
                "shopify_product_id": p.get("id"),
                "title": p.get("title") or sku,
                "variant_title": v.get("title"),
                "status": p.get("status"),
            }

    odoo_by_sku = {}
    CHUNK = 500
    for i in range(0, len(skus), CHUNK):
        chunk = skus[i:i + CHUNK]
        found = odoo("product.template", "search_read", [[("default_code", "in", chunk)]],
                      {"fields": ["id", "default_code", "purchase_ok"]})
        for f in found:
            odoo_by_sku[f["default_code"]] = f

    # A manufactured item with no BOM can't actually be built through a
    # Manufacturing Order -- distinct from "missing from Odoo entirely"
    # (the product record exists, but nothing tells the floor how to make
    # it). Only meaningful for things WE make, not purchased parts/
    # components -- those are correctly purchase_ok=True (per the earlier
    # catalog cleanup this whole project did: every manufactured item had
    # "Can be Purchased" unchecked specifically so it wouldn't show up as
    # purchasable), and were never supposed to have a BOM in the first
    # place. Batched the same way as the SKU match above.
    template_ids = [f["id"] for f in odoo_by_sku.values() if not f["purchase_ok"]]
    has_bom = set()
    for i in range(0, len(template_ids), CHUNK):
        chunk = template_ids[i:i + CHUNK]
        boms = odoo("mrp.bom", "search_read", [[("product_tmpl_id", "in", chunk)]],
                    {"fields": ["product_tmpl_id"]})
        has_bom.update(b["product_tmpl_id"][0] for b in boms)

    rows = []
    for sku in skus:
        info = sku_info[sku]
        match = odoo_by_sku.get(sku)
        odoo_id = match["id"] if match else None
        is_manufactured = bool(match) and not match["purchase_ok"]
        rows.append({
            "sku": sku,
            "title": info["title"],
            "variant_title": info["variant_title"] if info["variant_title"] != "Default Title" else "",
            "status": info["status"],
            "shopify_product_id": info["shopify_product_id"],
            "odoo_id": odoo_id,
            "missing_bom": is_manufactured and odoo_id not in has_bom,
        })
    return rows


_SHOPIFY_LOCATION_ID = None


def shopify_location_id(token):
    """Inventory levels are set per-location in Shopify. 920D only has the
    one real warehouse/location on the Shopify side, so just use whichever
    comes back first -- cached per-process since it never changes."""
    global _SHOPIFY_LOCATION_ID
    if _SHOPIFY_LOCATION_ID is None:
        req = urllib.request.Request(f"https://{SHOPIFY_STORE_DOMAIN}/admin/api/{SHOPIFY_API_VERSION}/locations.json",
                                      headers={"X-Shopify-Access-Token": token})
        with urllib.request.urlopen(req, timeout=15) as resp:
            locations = json.loads(resp.read())["locations"]
        _SHOPIFY_LOCATION_ID = locations[0]["id"]
    return _SHOPIFY_LOCATION_ID


def compute_available_to_sell(template_ids, odoo_call=odoo):
    """For each product template: on-hand (qty_available) plus, for
    anything with a BOM, how many MORE could be built right now from
    current component stock (the most-constrained component sets the
    cap). This is deliberately "buildable", not just "on hand" -- most of
    this catalog is built-to-order, so 0 pre-built units doesn't mean 0
    sellable.

    One level deep only: a BOM component that's itself build-to-order
    with 0 on hand gets treated as 0 available even if IT could also be
    built from ITS OWN components (e.g. a harness sub-assembly). That
    under-counts the parent's real buildable quantity rather than
    over-counting it -- the safe direction for an error to be in, since
    this feeds "should Shopify still let people buy this.\"

    Returns {tmpl_id: {"available": int, "limiting": {...} or None}} --
    "limiting" names whichever component capped the buildable count
    (None if there's no BOM, or no storable component line at all), so
    callers can roll up "what do I actually need to order" without a
    second Odoo round-trip per SKU. "limiting" also carries
    incoming_qty (total not-yet-received quantity on open POs for that
    component) so "needs ordering" can tell "nothing coming" apart from
    "already on order, just not here yet" -- one batched PO lookup
    across every limiting component found, not per-SKU."""
    templates = odoo_call("product.template", "read", [template_ids], {"fields": ["qty_available", "bom_ids"]})
    tmpl_by_id = {t["id"]: t for t in templates}

    bom_ids = [bid for t in templates for bid in t["bom_ids"]]
    boms = odoo_call("mrp.bom", "read", [bom_ids], {"fields": ["product_tmpl_id", "bom_line_ids"]}) if bom_ids else []
    bom_by_tmpl = {b["product_tmpl_id"][0]: b for b in boms}  # one active BOM per template, same assumption the MRP rollout used all session

    all_line_ids = [lid for b in boms for lid in b["bom_line_ids"]]
    lines = odoo_call("mrp.bom.line", "read", [all_line_ids], {"fields": ["product_id", "product_qty"]}) if all_line_ids else []
    lines_by_bom = {}
    for b in boms:
        lines_by_bom[b["id"]] = [l for l in lines if l["id"] in b["bom_line_ids"]]

    component_variant_ids = list({l["product_id"][0] for l in lines})
    component_by_id = {}
    if component_variant_ids:
        comps = odoo_call("product.product", "read", [component_variant_ids],
            {"fields": ["default_code", "display_name", "qty_available", "is_storable"]})
        component_by_id = {c["id"]: c for c in comps}

    result = {}
    for tmpl_id in template_ids:
        t = tmpl_by_id.get(tmpl_id)
        if not t:
            continue
        on_hand = t["qty_available"]
        bom = bom_by_tmpl.get(tmpl_id)
        if not bom:
            result[tmpl_id] = {"available": on_hand, "limiting": None}
            continue
        # Non-storable BOM lines (labor/"Assembly" placeholders, small
        # consumables like screws/templates never set up as stock-tracked)
        # have a meaningless qty_available of 0 -- counting them as a real
        # stock constraint wrongly caps buildable at 0 even when every
        # actual stocked component is plentiful. Found 2026-11-24 on
        # SWPG-HSS-B-S7W-HSS-MT: real components all had hundreds+ on hand,
        # but the untracked "Assembly" line alone drove buildable to 0.
        bom_lines = [l for l in lines_by_bom.get(bom["id"], [])
                     if component_by_id.get(l["product_id"][0], {}).get("is_storable")]
        if not bom_lines:
            result[tmpl_id] = {"available": on_hand, "limiting": None}
            continue
        min_buildable = None
        limiting_comp = None
        for l in bom_lines:
            comp = component_by_id[l["product_id"][0]]
            needed = l["product_qty"]
            buildable_from_this = (comp["qty_available"] / needed) if needed else 0
            if min_buildable is None or buildable_from_this < min_buildable:
                min_buildable = buildable_from_this
                limiting_comp = {
                    "sku": comp.get("default_code"), "name": comp.get("display_name"),
                    "on_hand": comp["qty_available"], "needed_per_unit": needed,
                    "odoo_id": l["product_id"][0],
                }
        result[tmpl_id] = {"available": on_hand + int(min_buildable or 0), "limiting": limiting_comp}

    limiting_comps = [r["limiting"] for r in result.values() if r["limiting"]]
    if limiting_comps:
        variant_ids = list({lc["odoo_id"] for lc in limiting_comps})
        po_lines = odoo_call("purchase.order.line", "search_read",
            [[("product_id", "in", variant_ids), ("state", "=", "purchase")]],
            {"fields": ["product_id", "product_qty", "qty_received"]})
        incoming_by_variant = {}
        for pl in po_lines:
            remaining = pl["product_qty"] - pl["qty_received"]
            if remaining > 0.001:
                incoming_by_variant[pl["product_id"][0]] = incoming_by_variant.get(pl["product_id"][0], 0) + remaining
        for lc in limiting_comps:
            lc["incoming_qty"] = incoming_by_variant.get(lc["odoo_id"], 0)
    return result


def product_availability_detail(sku, odoo_call=odoo):
    """Same inputs compute_available_to_sell actually used for this one
    SKU, broken out line-by-line -- which component is the bottleneck,
    what's incoming to fix it, basic cost/price. Built for the inventory
    tab's "why is this out of stock" click-through."""
    tmpl = odoo_call("product.template", "search_read", [[("default_code", "=", sku)]],
        {"fields": ["id", "name", "qty_available", "bom_ids", "standard_price", "list_price"], "limit": 1})
    if not tmpl:
        return None
    t = tmpl[0]
    detail = {
        "sku": sku, "name": t["name"], "on_hand": t["qty_available"], "odoo_id": t["id"],
        "cost": t.get("standard_price"), "price": t.get("list_price"),
        "has_bom": False, "components": [], "buildable_from_components": 0,
        "incoming": [],
    }
    if not t["bom_ids"]:
        detail["available_to_sell"] = t["qty_available"]
        return detail

    boms = odoo_call("mrp.bom", "read", [t["bom_ids"]], {"fields": ["bom_line_ids"]})
    bom = boms[-1]  # last one wins, same tie-break compute_available_to_sell uses
    detail["has_bom"] = True
    lines = odoo_call("mrp.bom.line", "read", [bom["bom_line_ids"]], {"fields": ["product_id", "product_qty"]})
    component_ids = [l["product_id"][0] for l in lines]
    comps = odoo_call("product.product", "read", [component_ids],
        {"fields": ["default_code", "display_name", "qty_available", "is_storable"]}) if component_ids else []
    comp_by_id = {c["id"]: c for c in comps}

    min_buildable = None
    limiting_variant_id = None
    for l in lines:
        comp = comp_by_id.get(l["product_id"][0])
        if comp and comp["is_storable"]:
            needed = l["product_qty"]
            buildable_from_this = int(comp["qty_available"] / needed) if needed else 0
            if min_buildable is None or buildable_from_this < min_buildable:
                min_buildable = buildable_from_this
                limiting_variant_id = l["product_id"][0]

    rows = []
    for l in lines:
        comp = comp_by_id.get(l["product_id"][0])
        if not comp:
            continue
        needed = l["product_qty"]
        row = {
            "sku": comp.get("default_code"), "name": comp.get("display_name"),
            "qty_available": comp["qty_available"], "needed_per_unit": needed,
            "tracked": comp["is_storable"], "limiting": False, "odoo_id": l["product_id"][0],
        }
        if comp["is_storable"]:
            row["buildable_from_this"] = int(comp["qty_available"] / needed) if needed else 0
            row["limiting"] = (l["product_id"][0] == limiting_variant_id)
        rows.append(row)

    detail["components"] = rows
    detail["buildable_from_components"] = min_buildable or 0
    detail["available_to_sell"] = t["qty_available"] + (min_buildable or 0)

    if limiting_variant_id:
        po_lines = odoo_call("purchase.order.line", "search_read",
            [[("product_id", "=", limiting_variant_id), ("state", "=", "purchase")]],
            {"fields": ["order_id", "product_qty", "qty_received", "date_planned"]})
        for pl in po_lines:
            remaining = pl["product_qty"] - pl["qty_received"]
            if remaining > 0.001:
                detail["incoming"].append({
                    "po": pl["order_id"][1], "po_id": pl["order_id"][0], "qty": remaining,
                    "date_planned": pl.get("date_planned"),
                })
        detail["incoming"].sort(key=lambda r: r["date_planned"] or "")
    return detail


def render_inventory_detail(detail):
    if detail is None:
        return '<s-banner tone="critical"><s-paragraph>No matching Odoo product for this SKU.</s-paragraph></s-banner>'

    def money(v):
        return f"${v:,.2f}" if v is not None else "-"

    odoo_link = (f'<a href="{odoo_product_url(detail["odoo_id"])}" target="_blank" rel="noopener">Open in Odoo &#8599;</a>'
                 if detail.get("odoo_id") else "")
    header = f"""<h2 style="margin:0 0 4px">{detail['name']}</h2>
<p class="muted" style="margin:0 0 16px">{detail['sku']}{' &middot; ' + odoo_link if odoo_link else ''}</p>
<div style="display:flex; gap:16px; margin-bottom:16px">
<div><div class="muted">On hand</div><div style="font-size:18px;font-weight:650">{int(detail['on_hand'])}</div></div>
<div><div class="muted">Buildable from components</div><div style="font-size:18px;font-weight:650">{int(detail['buildable_from_components'])}</div></div>
<div><div class="muted">Available to sell</div><div style="font-size:18px;font-weight:650">{int(detail['available_to_sell'])}</div></div>
<div><div class="muted">Cost / Price</div><div style="font-size:14px">{money(detail['cost'])} / {money(detail['price'])}</div></div>
</div>"""

    if not detail["has_bom"]:
        return header + '<s-paragraph class="muted">No BOM on this product -- available to sell is just on-hand quantity.</s-paragraph>'

    comp_rows = []
    for c in detail["components"]:
        cls = ' class="limiting"' if c["limiting"] else ""
        if c["tracked"]:
            build_cell = f"{c['buildable_from_this']} units ({c['qty_available']} on hand &divide; {c['needed_per_unit']} per unit)"
        else:
            build_cell = '<span class="muted">not stock-tracked, ignored</span>'
        sku_cell = (f'<a href="{odoo_variant_url(c["odoo_id"])}" target="_blank" rel="noopener">{c["sku"]}</a>'
                    if c.get("odoo_id") and c["sku"] else (c["sku"] or "-"))
        comp_rows.append(
            f"<tr{cls}><td>{sku_cell}</td><td>{c['name']}</td>"
            f"<td>{c['qty_available']}</td><td>{c['needed_per_unit']}</td><td>{build_cell}</td></tr>"
        )

    incoming_html = ""
    if detail["incoming"]:
        incoming_rows = "".join(
            f"<tr><td><a href=\"{odoo_po_url(i['po_id'])}\" target=\"_blank\" rel=\"noopener\">{i['po']}</a></td>"
            f"<td>{i['qty']}</td><td>{i['date_planned'] or 'no date set'}</td></tr>"
            for i in detail["incoming"]
        )
        incoming_html = f"""<p style="margin:16px 0 4px"><b>Incoming for the limiting component:</b></p>
<table class="detail-table"><tr><th>PO</th><th>Qty</th><th>Expected</th></tr>{incoming_rows}</table>"""
    elif detail["buildable_from_components"] == 0:
        incoming_html = '<s-banner tone="warning"><s-paragraph>No open purchase order for the limiting component -- nothing incoming to restock this.</s-paragraph></s-banner>'

    return header + f"""<p class="muted" style="margin:0 0 4px">BOM components (the lowest buildable count below caps this product -- highlighted row):</p>
<table class="detail-table">
<tr><th>Component SKU</th><th>Name</th><th>On hand</th><th>Needed/unit</th><th>Buildable from this</th></tr>
{''.join(comp_rows)}
</table>
{incoming_html}"""


def sync_inventory_to_shopify(sku_filter=None, dry_run=False, odoo_call=odoo, on_progress=None):
    """Computes available-to-sell for every real (non-service) Shopify
    SKU and pushes it to Shopify's inventory level for that SKU's variant.
    sku_filter, if given, restricts both the Shopify fetch and the push to
    just those SKUs -- used for the initial supervised test batch before
    this runs unattended against the whole catalog. on_progress(done,
    total), if given, is called after each push -- the full catalog takes
    long enough that /admin/inventory-sync/status needs something to show
    besides "still running"."""
    token = shopify_access_token()
    shopify_products = fetch_all_shopify_products_slim(token)

    variants_by_sku = {}
    for p in shopify_products:
        for v in p.get("variants", []):
            sku = (v.get("sku") or "").strip()
            if not sku or (sku_filter and sku not in sku_filter):
                continue
            variants_by_sku[sku] = {
                "inventory_item_id": v.get("inventory_item_id"),
                "inventory_management": v.get("inventory_management"),
                "inventory_policy": v.get("inventory_policy"),
                "product_title": p.get("title"),
                "product_type": p.get("product_type") or "",
            }

    if not variants_by_sku:
        return []

    odoo_templates = odoo_call("product.template", "search_read",
        [[("default_code", "in", list(variants_by_sku.keys()))]], {"fields": ["id", "default_code"]})
    tmpl_id_by_sku = {t["default_code"]: t["id"] for t in odoo_templates}

    available = compute_available_to_sell(list(tmpl_id_by_sku.values()), odoo_call=odoo_call)
    location_id = shopify_location_id(token)

    results = []
    total = len(variants_by_sku)
    for done, (sku, variant) in enumerate(variants_by_sku.items(), start=1):
        if on_progress:
            on_progress(done, total)
        tmpl_id = tmpl_id_by_sku.get(sku)
        if tmpl_id is None:
            results.append({"sku": sku, "error": "no matching Odoo product by SKU"})
            continue
        entry = available.get(tmpl_id)
        if entry is None:
            results.append({"sku": sku, "error": "could not compute availability"})
            continue
        qty = entry["available"]
        row = {
            "sku": sku, "product_title": variant["product_title"], "available_to_sell": qty,
            "limiting_component": entry["limiting"],
            "inventory_management": variant["inventory_management"],
            "inventory_policy": variant["inventory_policy"],
            "product_type": variant["product_type"],
            "tracked": variant["inventory_management"] == "shopify",
        }
        if not row["tracked"]:
            row["skipped"] = "inventory tracking is off for this variant in Shopify -- turn on 'Track quantity' before this can control its availability"
            results.append(row)
            continue
        if dry_run:
            row["dry_run"] = True
            results.append(row)
            continue
        body = json.dumps({
            "location_id": location_id,
            "inventory_item_id": variant["inventory_item_id"],
            # Shopify rejects a JSON float here ("expected Float to be a
            # Integer" -- its own wording) -- found on the very first real
            # push, which otherwise failed 100% of the time on this alone.
            "available": int(qty),
        }).encode()
        req = urllib.request.Request(
            f"https://{SHOPIFY_STORE_DOMAIN}/admin/api/{SHOPIFY_API_VERSION}/inventory_levels/set.json",
            data=body, method="POST",
            headers={"X-Shopify-Access-Token": token, "Content-Type": "application/json"})
        # Shopify's REST API allows ~2 calls/second; firing this loop with
        # no throttle hit "Exceeded 2 calls per second" on nearly every
        # request in the first full-catalog run. One retry-after-backoff
        # on an actual 429, plus a baseline pause every call, keeps this
        # under the limit without needing a token-bucket library.
        for attempt in range(2):
            try:
                with urllib.request.urlopen(req, timeout=15) as resp:
                    json.loads(resp.read())
                row["pushed"] = True
                break
            except urllib.error.HTTPError as e:
                body_text = e.read().decode()[:300]
                if e.code == 429 and attempt == 0:
                    time.sleep(2.0)
                    continue
                row["error"] = f"Shopify API error: {e.code} {body_text}"
                break
        time.sleep(0.55)
        results.append(row)
    return results


def set_deny_inventory_policy(sku_filter=None, dry_run=False, odoo_call=odoo, on_progress=None):
    """Sets inventory_policy to 'deny' ('Continue selling when out of
    stock' OFF) on every tracked Shopify variant. Separate from the
    inventory-level sync: that pushes a 0 or 1568 or whatever the real
    available-to-sell number is, but with inventory_policy still
    'continue' a 0 doesn't actually stop checkout. This only needs to run
    once per variant (not on a schedule the way the quantity sync does) --
    it's a standing setting, not something that needs recomputing."""
    token = shopify_access_token()
    shopify_products = fetch_all_shopify_products_slim(token)

    variants = []
    for p in shopify_products:
        for v in p.get("variants", []):
            sku = (v.get("sku") or "").strip()
            if not sku or (sku_filter and sku not in sku_filter):
                continue
            if v.get("inventory_management") != "shopify":
                continue  # not tracked -- policy is moot either way
            if v.get("inventory_policy") == "deny":
                continue  # already correct, nothing to push
            variants.append({"id": v.get("id"), "sku": sku, "product_title": p.get("title")})

    results = []
    total = len(variants)
    for done, v in enumerate(variants, start=1):
        if on_progress:
            on_progress(done, total)
        row = {"sku": v["sku"], "product_title": v["product_title"]}
        if dry_run:
            row["dry_run"] = True
            results.append(row)
            continue
        body = json.dumps({"variant": {"id": v["id"], "inventory_policy": "deny"}}).encode()
        req = urllib.request.Request(
            f"https://{SHOPIFY_STORE_DOMAIN}/admin/api/{SHOPIFY_API_VERSION}/variants/{v['id']}.json",
            data=body, method="PUT",
            headers={"X-Shopify-Access-Token": token, "Content-Type": "application/json"})
        for attempt in range(2):
            try:
                with urllib.request.urlopen(req, timeout=15) as resp:
                    json.loads(resp.read())
                row["updated"] = True
                break
            except urllib.error.HTTPError as e:
                body_text = e.read().decode()[:300]
                if e.code == 429 and attempt == 0:
                    time.sleep(2.0)
                    continue
                row["error"] = f"Shopify API error: {e.code} {body_text}"
                break
        time.sleep(0.55)
        results.append(row)
    return results


def sync_barcodes_to_shopify(sku_filter=None, dry_run=False, odoo_call=odoo, on_progress=None):
    """One-off catch-up, same shape as set_deny_inventory_policy: pushes
    Odoo's product barcode onto the matching Shopify variant wherever
    Shopify's is blank or out of date. Matched by SKU, same as the
    inventory-quantity sync. Doesn't touch variants where Odoo has no
    barcode (nothing to push) or where Shopify already matches
    (nothing to change) -- this only needs to run on demand to catch up
    new/changed products, not on a schedule."""
    token = shopify_access_token()
    shopify_products = fetch_all_shopify_products_slim(token)

    variants_by_sku = {}
    for p in shopify_products:
        for v in p.get("variants", []):
            sku = (v.get("sku") or "").strip()
            if not sku or (sku_filter and sku not in sku_filter):
                continue
            variants_by_sku[sku] = {
                "id": v.get("id"),
                "barcode": (v.get("barcode") or "").strip(),
                "product_title": p.get("title"),
            }

    if not variants_by_sku:
        return []

    odoo_templates = odoo_call("product.template", "search_read",
        [[("default_code", "in", list(variants_by_sku.keys()))]], {"fields": ["id", "default_code", "barcode"]})
    odoo_barcode_by_sku = {t["default_code"]: (t["barcode"] or "").strip() for t in odoo_templates}

    results = []
    total = len(variants_by_sku)
    for done, (sku, variant) in enumerate(variants_by_sku.items(), start=1):
        if on_progress:
            on_progress(done, total)
        odoo_barcode = odoo_barcode_by_sku.get(sku)
        if odoo_barcode is None:
            results.append({"sku": sku, "error": "no matching Odoo product by SKU"})
            continue
        row = {"sku": sku, "product_title": variant["product_title"],
               "odoo_barcode": odoo_barcode, "shopify_barcode": variant["barcode"]}
        if not odoo_barcode:
            row["skipped"] = "no barcode set in Odoo for this product"
            results.append(row)
            continue
        if odoo_barcode == variant["barcode"]:
            row["skipped"] = "already matches"
            results.append(row)
            continue
        if dry_run:
            row["dry_run"] = True
            results.append(row)
            continue
        body = json.dumps({"variant": {"id": variant["id"], "barcode": odoo_barcode}}).encode()
        req = urllib.request.Request(
            f"https://{SHOPIFY_STORE_DOMAIN}/admin/api/{SHOPIFY_API_VERSION}/variants/{variant['id']}.json",
            data=body, method="PUT",
            headers={"X-Shopify-Access-Token": token, "Content-Type": "application/json"})
        for attempt in range(2):
            try:
                with urllib.request.urlopen(req, timeout=15) as resp:
                    json.loads(resp.read())
                row["pushed"] = True
                break
            except urllib.error.HTTPError as e:
                body_text = e.read().decode()[:300]
                if e.code == 429 and attempt == 0:
                    time.sleep(2.0)
                    continue
                row["error"] = f"Shopify API error: {e.code} {body_text}"
                break
        time.sleep(0.55)
        results.append(row)
    return results


@app.route("/admin/sync-barcodes", methods=["GET"])
def admin_sync_barcodes():
    """Pushes Odoo's barcode onto the matching Shopify variant for every
    SKU where they differ. ?skus=A,B,C restricts to just those SKUs;
    omit to run the whole catalog. &dry_run=1 reports without pushing."""
    if not check_dashboard_auth():
        return Response("Authentication required", 401, {"WWW-Authenticate": 'Basic realm="920D Sync Dashboard"'})
    if not (SHOPIFY_STORE_DOMAIN and SHOPIFY_CLIENT_ID and SHOPIFY_CLIENT_SECRET):
        return jsonify({"error": "Shopify API credentials not configured on this server"}), 500
    sku_filter = None
    if request.args.get("skus"):
        sku_filter = {s.strip() for s in request.args["skus"].split(",") if s.strip()}
    dry_run = request.args.get("dry_run") == "1"
    try:
        results = sync_barcodes_to_shopify(sku_filter, dry_run)
        return jsonify({"dry_run": dry_run, "count": len(results), "results": results})
    except urllib.error.HTTPError as e:
        return jsonify({"error": f"Shopify API error: {e.code} {e.read().decode()[:500]}"}), 502


@app.route("/admin/shopify-skus", methods=["GET"])
def admin_shopify_skus():
    """Plain JSON dump of every active Shopify SKU + title -- used for
    one-off cross-checks (e.g. against an Amazon listings export) that
    don't belong as a permanent dashboard feature."""
    if not check_dashboard_auth():
        return Response("Authentication required", 401, {"WWW-Authenticate": 'Basic realm="920D Sync Dashboard"'})
    token = shopify_access_token()
    # Own fetch (not fetch_all_shopify_products_slim) so this one-off can
    # ask for product_type too -- useful for filtering finished goods vs
    # raw components, without adding an extra field to the shared slim
    # fetch every other sync function also calls.
    url = (f"https://{SHOPIFY_STORE_DOMAIN}/admin/api/{SHOPIFY_API_VERSION}/products.json"
           f"?limit=250&fields=id,title,product_type,variants")
    shopify_products = []
    while url:
        req = urllib.request.Request(url, headers={"X-Shopify-Access-Token": token})
        with urllib.request.urlopen(req, timeout=30) as resp:
            link_header = resp.headers.get("Link", "") or ""
            data = json.loads(resp.read())
        shopify_products.extend(data.get("products", []))
        url = None
        for part in link_header.split(","):
            if 'rel="next"' in part:
                url = part.split(";")[0].strip().strip("<> ")

    rows = []
    for p in shopify_products:
        for v in p.get("variants", []):
            sku = (v.get("sku") or "").strip()
            if not sku:
                continue
            rows.append({"sku": sku, "title": p.get("title"), "product_type": p.get("product_type")})
    return jsonify({"count": len(rows), "skus": rows})


def shopify_order_url(shopify_id):
    handle = (SHOPIFY_STORE_DOMAIN or "").replace(".myshopify.com", "")
    return f"https://admin.shopify.com/store/{handle}/orders/{shopify_id}"


def odoo_order_url(odoo_id):
    return f"{ODOO_URL}/web#model=sale.order&view_type=form&id={odoo_id}"


def odoo_mo_list_url(order_name):
    """Links to the MO list filtered by this order's real backorder origin
    string, rather than a specific MO id -- works uniformly whether there
    are zero (shows empty, which is itself informative), one, or several
    MOs for the order (a line per product, or a batch split past
    BACKORDER_MO_CAP), without needing an extra Odoo query just to find
    out which case applies."""
    origin = f"Shopify backorder: {order_name}"
    domain = json.dumps([["origin", "=", origin]])
    return f"{ODOO_URL}/web#model=mrp.production&view_type=list&domain={urllib.parse.quote(domain)}"


def shopify_product_search_url(sku):
    """Links an unmatched SKU to Shopify's own product search -- there's
    nothing to link to in Odoo for these (the product doesn't exist there
    yet, that's the whole issue), but it does exist in Shopify since
    that's where the order line's SKU came from."""
    handle = (SHOPIFY_STORE_DOMAIN or "").replace(".myshopify.com", "")
    return f"https://admin.shopify.com/store/{handle}/products?query={urllib.parse.quote(sku)}"


def shopify_product_url(product_id):
    """Direct link to a specific product's real edit page -- used once we
    already know the exact Shopify product_id (the catalog audit), as
    opposed to shopify_product_search_url above which only has a SKU
    string to go on."""
    handle = (SHOPIFY_STORE_DOMAIN or "").replace(".myshopify.com", "")
    return f"https://admin.shopify.com/store/{handle}/products/{product_id}"


def odoo_product_url(odoo_id):
    return f"{ODOO_URL}/web#model=product.template&view_type=form&id={odoo_id}"


def odoo_variant_url(odoo_id):
    """BOM components are product.product (variant) ids, not product.
    template ids -- a different model in Odoo's URL, not interchangeable
    with odoo_product_url above even though both are "a product link"."""
    return f"{ODOO_URL}/web#model=product.product&view_type=form&id={odoo_id}"


def odoo_po_url(odoo_id):
    return f"{ODOO_URL}/web#model=purchase.order&view_type=form&id={odoo_id}"


def audit_sync(days):
    token = shopify_access_token()
    shopify_orders = [so for so in fetch_recent_shopify_orders(token, days)
                       if (so.get("source_name") or "").lower() != "pos"]
    names = [so["name"] for so in shopify_orders]

    # Not checking invoice status here -- most orders are never meant to
    # get a formal Odoo invoice (Shopify/its payment processor is already
    # the real financial record for them), so "not invoiced" on its own
    # isn't a sync problem worth flagging.
    odoo_orders = odoo("sale.order", "search_read", [[("name", "in", names)]], {"fields": [
        "id", "name", "state", "locked", "delivery_status",
        "x_refunded_amount", "x_delivery_review_needed", "x_has_open_return",
        "x_dashboard_dismissed_hash",
    ]}) if names else []
    odoo_by_name = {o["name"]: o for o in odoo_orders}
    odoo_ids = [o["id"] for o in odoo_orders]

    unmatched_lines = odoo("sale.order.line", "search_read",
        [[("order_id", "in", odoo_ids), ("display_type", "=", False), ("product_id", "=", False)]],
        {"fields": ["order_id", "name"]}) if odoo_ids else []
    unmatched_by_order = {}
    for l in unmatched_lines:
        unmatched_by_order.setdefault(l["order_id"][0], []).append(l["name"])

    rows = []
    for so in shopify_orders:
        name = so["name"]
        fin = so.get("financial_status")
        fulfillment = so.get("fulfillment_status")
        oo = odoo_by_name.get(name)
        issues = []

        unmatched_skus = []
        if not oo:
            issues.append("Missing from Odoo entirely")
        else:
            if fin in ("paid", "partially_paid") and oo["state"] == "draft":
                issues.append(f"Shopify is {fin} but Odoo order is still draft")
            if fin == "paid" and fulfillment == "fulfilled" and not oo["locked"]:
                issues.append("Fulfilled in Shopify but not marked shipped in Odoo")
            # x_delivery_review_needed is only ever CLEARED by the
            # dashboard's own "Fix" button (try_ship_delivery sets it when
            # stock is short, nothing automatically re-checks after that).
            # If the delivery got validated through some other path --
            # someone fixing it directly in Odoo, a manual stock
            # correction -- the flag just sits there forever even though
            # the real problem is gone. Found 2026-11-24 on 3 orders where
            # delivery_status was already "full" but the flag never
            # cleared. Treat the flag as a hint, not a fact: only actually
            # report it if the delivery still isn't really complete.
            if oo["x_delivery_review_needed"] and oo["delivery_status"] != "full":
                issues.append("Flagged in Odoo for delivery review")
            shopify_refunded = total_refunded(so)
            odoo_refunded = oo["x_refunded_amount"] or 0.0
            if abs(shopify_refunded - odoo_refunded) > 0.01:
                issues.append(f"Refund mismatch: Shopify ${shopify_refunded:.2f} vs Odoo ${odoo_refunded:.2f}")
            if oo["x_has_open_return"]:
                issues.append("Has an open Shopify return")
            unmatched_skus = unmatched_by_order.get(oo["id"], [])
            if unmatched_skus:
                issues.append(f"Unmatched SKU line(s): {', '.join(unmatched_skus)}")

        customer = so.get("customer") or {}
        customer_name = " ".join(filter(None, [customer.get("first_name"), customer.get("last_name")])).strip()
        email = so.get("email") or customer.get("email") or ""

        # Dismissing hashes the current issue set and stores it on the
        # order -- so a dismissed row stays quiet only as long as its
        # issues don't actually change. If something NEW goes wrong (or an
        # old issue clears and a different one appears), the hash no
        # longer matches and it re-flags automatically rather than
        # staying silenced forever.
        issue_hash = hashlib.sha256("||".join(sorted(issues)).encode()).hexdigest()[:16] if issues else None
        dismissed = bool(issues) and bool(oo) and oo.get("x_dashboard_dismissed_hash") == issue_hash

        rows.append({
            "name": name,
            "shopify_id": so.get("id"),
            "odoo_id": oo["id"] if oo else None,
            "financial_status": fin,
            "fulfillment_status": fulfillment,
            "total": so.get("total_price"),
            "customer_name": customer_name,
            "email": email,
            "created_at": (so.get("created_at") or "")[:10],
            "in_odoo": bool(oo),
            "issues": issues,
            "issue_hash": issue_hash,
            "dismissed": dismissed,
            "unmatched_skus": unmatched_skus,
        })
    return rows


DASHBOARD_CSS = """
/* ---- Light theme, matched to Shopify Admin's actual look ----
   Polaris web components (s-table, s-section, s-badge, s-button, ...)
   are closed-shadow-DOM: this page's CSS cannot reach their internals
   at all, confirmed repeatedly (the row-tint and s-page-width attempts
   below). They always render as light/white cards no matter what this
   page's own CSS does -- a dark shell around them was tried and looked
   like two mismatched halves, so this matches them instead: the same
   soft-gray-canvas-plus-white-card structure Shopify Admin itself uses.
   Pure light theme throughout means body can safely set a real text
   color -- no more risk of it inheriting into those white cards as
   light-on-white, which is what happened during the dark attempt. */
:root {
  --bg: #f6f6f7; --surface: #ffffff; --surface-hover: #f1f1f1; --surface-active: #e4e5e7;
  --border: #e3e3e3; --border-strong: #c9cccf;
  --text: #1a1a1a; --text-muted: #6d7175; --text-faint: #8c9196;
  --accent: #2c6ecb; --success: #008060; --critical: #d72c0d; --warning: #b98900;
  --radius-sm: 6px; --radius-md: 10px; --radius-lg: 14px;
}
html, body { background: var(--bg); }
body {
  margin: 0; padding: 20px 28px 40px; box-sizing: border-box; color: var(--text);
  font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
  -webkit-font-smoothing: antialiased;
}
.muted { color: var(--text-muted); font-size: 12px; }
.page-wrap { width: 100%; max-width: 1240px; margin: 0 auto; }
.page-wrap h1 { font-size: 21px; font-weight: 600; margin: 0 0 20px; letter-spacing: -.015em; color: var(--text); }
.nowrap { white-space: nowrap; }
.links a { margin-right: 8px; font-size: 12px; }
a { color: var(--accent); text-decoration: none; }
a:hover { text-decoration: underline; }

.filter-toolbar { display: flex; gap: 10px; align-items: center; margin-bottom: 16px; flex-wrap: wrap; }
.filter-toolbar input[type=text], .filter-toolbar select, .filter-toolbar input[type=number] {
  padding: 8px 12px; border: 1px solid var(--border); border-radius: var(--radius-sm); font-size: 13px;
  background: var(--surface); color: var(--text); font-family: inherit;
}
.filter-toolbar input[type=text]::placeholder { color: var(--text-faint); }
.filter-toolbar input[type=text] { flex: 1; min-width: 180px; }
.filter-toolbar input:focus-visible, .filter-toolbar select:focus-visible {
  outline: none; border-color: var(--accent); box-shadow: 0 0 0 3px rgba(44,110,203,.2);
}

/* s-table-row renders through Shadow DOM, so page-level CSS can't reach
   into it to tint the row background -- the status color bar is
   rendered as real light-DOM content inside the Order cell instead,
   which works reliably regardless of the row's own internal styling. */
.order-cell { border-left: 4px solid #c9cccf; padding-left: 8px; }
.table-scroll { overflow-x: auto; width: 100%; }

/* Shopify's current nav style: a rounded "pill" behind the active tab
   rather than an underline -- matches the segmented-control look
   Shopify Admin moved to. s-button can't be restyled this way (locked
   internals), so these are plain buttons instead. */
.tabs { display: flex; gap: 4px; margin-bottom: 24px; background: var(--surface); border: 1px solid var(--border); border-radius: var(--radius-md); padding: 4px; width: fit-content; }
.tab-btn {
  background: none; border: none; padding: 8px 16px; cursor: pointer; border-radius: var(--radius-sm);
  font-family: inherit; font-size: 13px; font-weight: 500; color: var(--text-muted);
  transition: background .12s, color .12s;
}
.tab-btn.active { color: var(--text); font-weight: 600; background: var(--surface-active); }
.tab-btn:not(.active):hover { color: var(--text); background: var(--surface-hover); }

.subview-toggle { display: flex; gap: 4px; margin-bottom: 14px; background: var(--surface); border: 1px solid var(--border); border-radius: var(--radius-sm); padding: 3px; width: fit-content; }
.subview-btn {
  background: none; border: none; padding: 6px 14px; cursor: pointer; border-radius: 5px;
  font-family: inherit; font-size: 12px; font-weight: 500; color: var(--text-muted);
  transition: background .12s, color .12s;
}
.subview-btn.active { color: var(--text); font-weight: 600; background: var(--surface-active); }
.subview-btn:not(.active):hover { color: var(--text); background: var(--surface-hover); }

.back-btn {
  display: inline-flex; align-items: center; gap: 6px; background: none; border: none; cursor: pointer;
  font-family: inherit; font-size: 13px; font-weight: 500; color: var(--text-muted);
  padding: 6px 10px 6px 8px; margin: 0 0 16px -8px; border-radius: var(--radius-sm); transition: background .12s, color .12s;
}
.back-btn:hover { color: var(--text); background: var(--surface); }

/* Consolidates each row's buttons behind a single "..." trigger instead
   of stacking them inline -- the single biggest thing making the table
   feel like a raw spreadsheet rather than a real Shopify list. */
.action-menu { position: relative; }
.action-menu summary { list-style: none; cursor: pointer; width: 28px; height: 28px; border-radius: var(--radius-sm);
  border: 1px solid #c9cccf; display: flex; align-items: center; justify-content: center; font-size: 16px; color: #4a4a4a; }
.action-menu summary::-webkit-details-marker { display: none; }
.action-menu summary:hover { background: #f1f1f1; }
.action-menu[open] summary { background: #e4e5e7; }
.action-menu-content {
  position: absolute; right: 0; top: 32px; z-index: 20; background: #fff; border: 1px solid #e3e3e3;
  border-radius: var(--radius-sm); box-shadow: 0 4px 12px rgba(0,0,0,.12); padding: 8px; display: flex;
  flex-direction: column; gap: 6px; min-width: 160px;
}

/* s-page defaults to a constrained, form-like reading width -- this is a
   data table, not a form, so it should use the full available width. */
/* s-page's internal padding/max-width can't be overridden (Shopify locks
   it down by design, confirmed -- the !important override that used to
   be here never actually took effect visually despite being present in
   the markup) -- dropped it for a plain full-width wrapper + real <h1>
   instead, keeping only the inner components (table/badges/buttons) as
   Polaris elements. */

.clickable-row { cursor: pointer; }

.detail-modal-overlay {
  position: fixed; inset: 0; background: rgba(0,0,0,.6); z-index: 100;
  display: flex; align-items: center; justify-content: center;
}
.detail-modal {
  background: var(--surface); border: 1px solid var(--border-strong); border-radius: var(--radius-lg);
  padding: 28px; max-width: 640px; width: 90%; max-height: 85vh; overflow-y: auto; position: relative;
  box-shadow: 0 12px 32px rgba(0,0,0,.18); color: var(--text);
}
.detail-modal h2 { color: var(--text); }
.detail-modal-close {
  position: absolute; top: 14px; right: 16px; border: none; background: none; width: 28px; height: 28px;
  border-radius: var(--radius-sm); font-size: 20px; cursor: pointer; color: var(--text-muted); line-height: 1;
}
.detail-modal-close:hover { color: var(--text); background: var(--surface-hover); }
.detail-table { width: 100%; border-collapse: collapse; font-size: 13px; margin: 10px 0; }
.detail-table th, .detail-table td { text-align: left; padding: 8px; border-bottom: 1px solid var(--border); }
.detail-table th { color: var(--text-muted); font-weight: 600; font-size: 12px; text-transform: uppercase; letter-spacing: .03em; }
.detail-table .limiting td:first-child { border-left: 3px solid var(--warning); }
.detail-table .limiting { background: #fff4e4; font-weight: 600; }

.inv-group-list { display: flex; flex-direction: column; }
.inv-group { border-bottom: 1px solid var(--border); }
.inv-group:last-child { border-bottom: none; }
.inv-group summary {
  cursor: pointer; list-style: none; font-size: 14px; font-weight: 600; color: var(--text);
  padding: 12px 4px; margin: 0 -4px; display: flex; align-items: center; justify-content: space-between;
  gap: 12px; flex-wrap: wrap; border-radius: var(--radius-sm); transition: background .1s;
}
.inv-group summary:hover { background: var(--surface-hover); }
.inv-group summary:focus-visible { outline: none; box-shadow: 0 0 0 3px rgba(44,110,203,.2); }
.inv-group summary::-webkit-details-marker { display: none; }
.inv-group-title { display: flex; align-items: center; gap: 8px; }
.inv-group-title .chevron { font-size: 10px; color: var(--text-muted); transition: transform .12s; display: inline-block; }
.inv-group:not([open]) .inv-group-title .chevron { transform: rotate(-90deg); }
.inv-group-stats { display: flex; gap: 6px; flex-wrap: wrap; }
.inv-group > div.table-scroll { padding: 0 4px 14px; }

.count-pill { font-size: 11px; font-weight: 600; padding: 3px 9px; border-radius: 999px; white-space: nowrap; }
.count-pill.neutral { background: #f1f1f1; color: #6d7175; }
.count-pill.success { background: #e3f6ed; color: #007a4d; }
.count-pill.critical { background: #fbe9e7; color: #b8260a; }
.count-pill.warning { background: #fdf2da; color: #8a6116; }

.overview-tiles { display: flex; gap: 14px; flex-wrap: wrap; margin-bottom: 24px; }
.overview-tile {
  flex: 1; min-width: 190px; background: var(--surface); border: 1px solid var(--border);
  border-radius: var(--radius-md); padding: 16px 18px; cursor: pointer; transition: border-color .12s, background .12s;
}
.overview-tile:hover { border-color: var(--border-strong); background: var(--surface-hover); }
.tile-label { display: flex; align-items: center; gap: 7px; color: var(--text-muted); font-size: 12px; font-weight: 500; margin-bottom: 8px; }
.tile-dot { width: 8px; height: 8px; border-radius: 50%; flex-shrink: 0; }
.tile-value { font-size: 28px; font-weight: 650; color: var(--text); letter-spacing: -.01em; }
"""

FINANCIAL_BADGE = {
    "paid": "success", "partially_paid": "warning", "pending": "info", "authorized": "info",
    "refunded": "neutral", "partially_refunded": "warning", "voided": "critical",
}
FULFILLMENT_BADGE = {"fulfilled": "success", "partial": "warning"}


def badge(text, color_map):
    tone = color_map.get(text, "neutral")
    label = (text or "unfulfilled").replace("_", " ")
    return f'<s-badge tone="{tone}">{label}</s-badge>'


def render_table_section(rows, days):
    """Just the summary cards + toolbar + table -- shared by the standalone
    /dashboard page and the embedded /app page (which fetches this
    fragment client-side and injects it, since the embedded shell itself
    has to load before App Bridge can even produce a session token to
    authenticate the data request with). Filtering itself is wired up by
    a small script living in each OUTER page template, not here --
    <script> tags inside HTML set via innerHTML never execute, so the
    filter logic has to live outside this fragment."""
    effectively_flagged = [r for r in rows if r["issues"] and not r["dismissed"]]
    flagged = len(effectively_flagged)
    dismissed_count = sum(1 for r in rows if r["dismissed"])
    clean = len(rows) - flagged - dismissed_count
    body_rows = []
    def sort_key(r):
        # Three tiers: flagged-but-not-dismissed first, clean in the
        # middle, dismissed at the very bottom (out of the way once
        # reviewed) -- newest-first within each tier. Mixed tier/date
        # directions can't be expressed with a single reverse=True on a
        # tuple, hence the explicit date inversion.
        if r["issues"] and not r["dismissed"]:
            tier = 0
        elif r["dismissed"]:
            tier = 2
        else:
            tier = 1
        date_num = int(r["created_at"].replace("-", "")) if r["created_at"] else 0
        return (tier, -date_num)

    for r in sorted(rows, key=sort_key):
        display_issues = []
        for issue in r["issues"]:
            if issue.startswith("Unmatched SKU line(s): ") and r["unmatched_skus"]:
                sku_bits = ", ".join(
                    f'<a href="{shopify_product_search_url(sku)}" target="_blank" rel="noopener">{sku}</a> '
                    f'<span class="action-cell" data-sku="{sku}">'
                    f'<s-button type="button" variant="primary" data-action="fix-sku" data-sku="{sku}" data-order="{r["name"]}">Create SKU</s-button></span>'
                    for sku in r["unmatched_skus"]
                )
                display_issues.append(f"Unmatched SKU line(s): {sku_bits}")
            else:
                display_issues.append(issue)
        issues_html = "<br>".join(display_issues) if display_issues else "OK"
        if r["dismissed"]:
            issues_html += ' <s-badge tone="neutral">Dismissed</s-badge>'
        is_flagged = bool(r["issues"]) and not r["dismissed"]
        links = [f'<a href="{shopify_order_url(r["shopify_id"])}" target="_blank" rel="noopener">Shopify</a>']
        if r["odoo_id"]:
            links.append(f'<a href="{odoo_order_url(r["odoo_id"])}" target="_blank" rel="noopener">Odoo</a>')
            links.append(f'<a href="{odoo_mo_list_url(r["name"])}" target="_blank" rel="noopener">MO</a>')
        hash_val = r["issue_hash"] or ""
        action_html = "-"
        if r["issues"]:
            if r["dismissed"]:
                buttons = [f'<s-button type="button" variant="secondary" data-action="restore" data-order="{r["name"]}">Restore</s-button>']
            else:
                buttons = []
                if "Missing from Odoo entirely" in r["issues"]:
                    buttons.append(f'<s-button type="button" variant="primary" data-action="fix" data-fix-issue="missing_from_odoo" '
                                    f'data-order="{r["name"]}">Create in Odoo</s-button>')
                if any(i.startswith("Flagged in Odoo for delivery review") or
                       i.startswith("Fulfilled in Shopify but not marked shipped") for i in r["issues"]):
                    buttons.append(f'<s-button type="button" variant="primary" data-action="fix" data-fix-issue="delivery" '
                                    f'data-order="{r["name"]}">Update Delivery</s-button>')
                buttons.append(f'<s-button type="button" variant="secondary" tone="critical" data-action="dismiss" '
                                f'data-order="{r["name"]}" data-hash="{hash_val}">Dismiss</s-button>')
            action_html = ('<details class="action-menu"><summary>&ctdot;</summary>'
                            '<div class="action-menu-content">' + "".join(buttons) + '</div></details>')
        search_blob = " ".join([r["name"], r["customer_name"] or "", r["email"] or ""]).lower()
        if r["dismissed"]:
            bar_color = "#8c9196"
        elif is_flagged:
            bar_color = "#d72c0d"
        else:
            bar_color = "#008060"
        body_rows.append(
            f'<s-table-row '
            f'data-order="{r["name"]}" '
            f'data-hash="{hash_val}" '
            f'data-flagged="{1 if is_flagged else 0}" '
            f'data-dismissed="{1 if r["dismissed"] else 0}" '
            f'data-financial="{r["financial_status"] or ""}" '
            f'data-fulfillment="{r["fulfillment_status"] or "unfulfilled"}" '
            f'data-search="{search_blob}">'
            f'<s-table-cell><div class="order-cell" style="border-left-color:{bar_color}">'
            f'<b class="nowrap">{r["name"]}</b><div class="muted">{r["created_at"]}</div></div></s-table-cell>'
            f'<s-table-cell>{r["customer_name"] or "-"}<div class="muted">{r["email"] or ""}</div></s-table-cell>'
            f'<s-table-cell>{badge(r["financial_status"], FINANCIAL_BADGE)}</s-table-cell>'
            f'<s-table-cell>{badge(r["fulfillment_status"], FULFILLMENT_BADGE)}</s-table-cell>'
            f'<s-table-cell>${r["total"]}</s-table-cell>'
            f'<s-table-cell class="links">{"".join(links)}</s-table-cell>'
            f'<s-table-cell class="issue-cell">{issues_html}</s-table-cell>'
            f'<s-table-cell><span class="action-cell" data-order="{r["name"]}" data-hash="{hash_val}">{action_html}</span></s-table-cell>'
            f'</s-table-row>'
        )
    return f"""<s-stack gap="base">
<div style="display:flex; gap:12px; width:100%;">
<s-section heading="Orders checked" style="flex:1"><s-paragraph><span data-stat="checked">{len(rows)}</span></s-paragraph></s-section>
<s-section heading="Flagged" style="flex:1"><s-paragraph><span data-stat="flagged">{flagged}</span></s-paragraph></s-section>
<s-section heading="Clean" style="flex:1"><s-paragraph><span data-stat="clean">{clean}</span></s-paragraph></s-section>
<s-section heading="Dismissed" style="flex:1"><s-paragraph><span data-stat="dismissed">{dismissed_count}</span></s-paragraph></s-section>
</div>
<div class="filter-toolbar">
  <span class="muted">Days back</span>
  <input type="number" id="f-days" value="{days}" style="width:70px">
  <s-button type="button" variant="primary" id="refresh-btn">Refresh</s-button>
  <input type="text" id="f-search" placeholder="Search order #, customer, email...">
  <select id="f-flag"><option value="">All rows</option><option value="1">Flagged only</option><option value="0">Clean only</option></select>
  <select id="f-financial"><option value="">Any payment status</option><option value="paid">Paid</option><option value="partially_paid">Partially paid</option><option value="pending">Pending</option><option value="refunded">Refunded</option><option value="partially_refunded">Partially refunded</option><option value="voided">Voided</option></select>
  <select id="f-fulfillment"><option value="">Any fulfillment</option><option value="fulfilled">Fulfilled</option><option value="partial">Partial</option><option value="unfulfilled">Unfulfilled</option></select>
</div>
<div class="table-scroll">
<s-table>
<s-table-header-row>
<s-table-header>Order</s-table-header><s-table-header>Customer</s-table-header><s-table-header>Payment</s-table-header>
<s-table-header>Fulfillment</s-table-header><s-table-header>Total</s-table-header><s-table-header>Links</s-table-header>
<s-table-header>Issues</s-table-header><s-table-header>Action</s-table-header>
</s-table-header-row>
<s-table-body id="sync-table-body">
{''.join(body_rows)}
</s-table-body>
</s-table>
</div>
</s-stack>"""


def render_products_section(rows):
    unmatched = sum(1 for r in rows if not r["odoo_id"])
    missing_bom = sum(1 for r in rows if r["missing_bom"])
    matched_ok = len(rows) - unmatched - missing_bom
    body_rows = []
    for r in sorted(rows, key=lambda r: (bool(r["odoo_id"]) and not r["missing_bom"], r["title"], r["sku"])):
        title = r["title"]
        if r["variant_title"]:
            title += f' <span class="muted">({r["variant_title"]})</span>'
        shopify_link = f'<a href="{shopify_product_url(r["shopify_product_id"])}" target="_blank" rel="noopener">Shopify</a>'
        if not r["odoo_id"]:
            bar_color = "#d72c0d"
            status = "unmatched"
            odoo_cell = "-"
            status_badge = '<s-badge tone="critical">Missing from Odoo</s-badge>'
            action_html = (f'<span class="action-cell" data-sku="{r["sku"]}">'
                            f'<s-button type="button" variant="primary" data-action="fix-product" data-sku="{r["sku"]}">Create in Odoo</s-button></span>')
        elif r["missing_bom"]:
            bar_color = "#b98900"
            status = "missing_bom"
            odoo_cell = f'<a href="{odoo_product_url(r["odoo_id"])}" target="_blank" rel="noopener">Odoo</a>'
            status_badge = '<s-badge tone="warning">Missing BOM</s-badge>'
            action_html = "-"
        else:
            bar_color = "#008060"
            status = "ok"
            odoo_cell = f'<a href="{odoo_product_url(r["odoo_id"])}" target="_blank" rel="noopener">Odoo</a>'
            status_badge = '<s-badge tone="success">Matched</s-badge>'
            action_html = "-"
        body_rows.append(
            f'<s-table-row data-sku="{r["sku"]}" data-status="{status}" '
            f'data-search="{(r["sku"] + " " + r["title"]).lower()}">'
            f'<s-table-cell><div class="order-cell" style="border-left-color:{bar_color}">'
            f'<b class="nowrap">{r["sku"]}</b></div></s-table-cell>'
            f'<s-table-cell>{title}</s-table-cell>'
            f'<s-table-cell>{status_badge}</s-table-cell>'
            f'<s-table-cell class="links">{shopify_link} {odoo_cell}</s-table-cell>'
            f'<s-table-cell>{action_html}</s-table-cell>'
            f'</s-table-row>'
        )
    return f"""<s-stack gap="base">
<div style="display:flex; gap:12px; width:100%;">
<s-section heading="SKUs checked" style="flex:1"><s-paragraph>{len(rows)}</s-paragraph></s-section>
<s-section heading="Fully set up" style="flex:1"><s-paragraph>{matched_ok}</s-paragraph></s-section>
<s-section heading="Missing BOM" style="flex:1"><s-paragraph>{missing_bom}</s-paragraph></s-section>
<s-section heading="Missing from Odoo" style="flex:1"><s-paragraph>{unmatched}</s-paragraph></s-section>
</div>
<div class="filter-toolbar">
  <input type="text" id="p-search" placeholder="Search SKU or product title...">
  <select id="p-status"><option value="">All products</option><option value="unmatched">Missing from Odoo</option><option value="missing_bom">Missing BOM</option><option value="ok">Fully set up</option></select>
</div>
<div class="table-scroll">
<s-table>
<s-table-header-row>
<s-table-header>SKU</s-table-header><s-table-header>Product</s-table-header><s-table-header>Status</s-table-header><s-table-header>Links</s-table-header><s-table-header>Action</s-table-header>
</s-table-header-row>
<s-table-body id="products-table-body">
{''.join(body_rows)}
</s-table-body>
</s-table>
</div>
</s-stack>"""


def render_inventory_section(snapshot):
    results = snapshot["results"]
    updated_at = snapshot["updated_at"]
    age = f"{int((time.time() - updated_at) / 60)} min ago" if updated_at else "never run yet"

    out_of_stock = sum(1 for r in results if r.get("available_to_sell") == 0)
    in_stock = sum(1 for r in results if r.get("available_to_sell", 0) > 0)
    errored = sum(1 for r in results if "error" in r)

    def sort_key(r):
        # Out-of-stock first (the actionable part), then lowest-stock-first
        # within "in stock", errors/unknowns at the very bottom.
        qty = r.get("available_to_sell")
        if qty is None:
            return (2, 0, r.get("sku", ""))
        return (0 if qty == 0 else 1, qty, r.get("sku", ""))

    def row_html(r):
        sku = r.get("sku", "")
        title = r.get("product_title") or sku
        qty = r.get("available_to_sell")
        if "error" in r:
            status, bar_color, qty_cell = "error", "#d72c0d", "-"
            badge_html = '<s-badge tone="critical">Error</s-badge>'
        elif "skipped" in r:
            status, bar_color = "untracked", "#8a8a8a"
            qty_cell = "-"
            badge_html = '<s-badge tone="neutral">Not tracked</s-badge>'
        elif qty == 0:
            status, bar_color = "out", "#d72c0d"
            qty_cell = "0"
            badge_html = '<s-badge tone="critical">Out of stock</s-badge>'
        else:
            status, bar_color = "in", "#008060"
            qty_cell = str(int(qty))
            badge_html = '<s-badge tone="success">In stock</s-badge>'
        return (
            f'<s-table-row class="clickable-row" data-sku="{sku}" data-status="{status}" data-search="{(sku + " " + title).lower()}">'
            f'<s-table-cell><div class="order-cell" style="border-left-color:{bar_color}">'
            f'<b class="nowrap">{sku}</b></div></s-table-cell>'
            f'<s-table-cell>{title}</s-table-cell>'
            f'<s-table-cell>{badge_html}</s-table-cell>'
            f'<s-table-cell class="nowrap">{qty_cell}</s-table-cell>'
            f'</s-table-row>'
        )

    # Group by Shopify's own product_type (Loaded Pickguards, Wiring
    # Harnesses, Parts, ...) rather than one giant flat list -- blank/
    # uncategorized sorts last since it's the exception, not the norm.
    groups = {}
    for r in results:
        groups.setdefault(r.get("product_type") or "Uncategorized", []).append(r)
    group_names = sorted(groups, key=lambda g: (g == "Uncategorized", g))

    def pill(label, tone):
        return f'<span class="count-pill {tone}">{label}</span>'

    sections = []
    for group_name in group_names:
        group_rows = sorted(groups[group_name], key=sort_key)
        group_out = sum(1 for r in group_rows if r.get("available_to_sell") == 0 and "error" not in r)
        group_issues = sum(1 for r in group_rows if "error" in r or "skipped" in r)
        group_in = len(group_rows) - group_out - group_issues
        pills = [pill(f"{len(group_rows)} total", "neutral")]
        if group_in:
            pills.append(pill(f"{group_in} in stock", "success"))
        if group_out:
            pills.append(pill(f"{group_out} out of stock", "critical"))
        if group_issues:
            pills.append(pill(f"{group_issues} issue(s)", "warning"))
        sections.append(f"""<details class="inv-group">
<summary>
  <span class="inv-group-title"><span class="chevron">&#9662;</span>{group_name}</span>
  <span class="inv-group-stats">{''.join(pills)}</span>
</summary>
<div class="table-scroll">
<s-table>
<s-table-header-row>
<s-table-header>SKU</s-table-header><s-table-header>Product</s-table-header><s-table-header>Status</s-table-header><s-table-header>Available</s-table-header>
</s-table-header-row>
<s-table-body>
{''.join(row_html(r) for r in group_rows)}
</s-table-body>
</s-table>
</div>
</details>""")

    # "Needs ordering" = the actual raw components blocking production,
    # not the finished pickguards/harnesses that show as out of stock
    # because of them. Rolled up from each blocked SKU's limiting
    # component (same bottleneck compute_available_to_sell already found
    # for the sync push), deduplicated -- one missing pot/switch/pickup
    # is usually blocking several finished SKUs at once.
    to_order = {}
    for r in results:
        if r.get("available_to_sell") != 0 or "error" in r:
            continue
        comp = r.get("limiting_component")
        if not comp or not comp.get("sku"):
            continue
        entry = to_order.setdefault(comp["sku"], {
            "sku": comp["sku"], "name": comp["name"], "on_hand": comp["on_hand"],
            "needed_per_unit": comp["needed_per_unit"], "odoo_id": comp.get("odoo_id"),
            "incoming_qty": comp.get("incoming_qty", 0), "blocks": [],
        })
        entry["blocks"].append(r.get("sku", ""))
    # No open PO yet is the actionable case -- surface those first, then
    # by how many finished SKUs each one is blocking.
    to_order_rows = sorted(to_order.values(), key=lambda e: (e["incoming_qty"] > 0, -len(e["blocks"]), e["sku"]))

    def order_row_html(e):
        blocks = e["blocks"]
        blocks_cell = ", ".join(blocks[:4]) + (f" +{len(blocks) - 4} more" if len(blocks) > 4 else "")
        odoo_cell = (f'<a href="{odoo_variant_url(e["odoo_id"])}" target="_blank" rel="noopener" '
                     f'onclick="event.stopPropagation()">Odoo &#8599;</a>' if e.get("odoo_id") else "-")
        if e["incoming_qty"] > 0:
            po_cell = f'<s-badge tone="success">{e["incoming_qty"]:g} incoming</s-badge>'
        else:
            po_cell = '<s-badge tone="critical">No open PO</s-badge>'
        return (
            f'<s-table-row class="clickable-row" data-sku="{e["sku"]}" data-status="blocking" '
            f'data-search="{(e["sku"] + " " + (e["name"] or "")).lower()}">'
            f'<s-table-cell><div class="order-cell" style="border-left-color:#d72c0d"><b class="nowrap">{e["sku"]}</b></div></s-table-cell>'
            f'<s-table-cell>{e["name"] or ""}</s-table-cell>'
            f'<s-table-cell class="nowrap">{e["on_hand"]} on hand &divide; {e["needed_per_unit"]} per unit</s-table-cell>'
            f'<s-table-cell>{po_cell}</s-table-cell>'
            f'<s-table-cell>{len(blocks)} SKU(s): {blocks_cell}</s-table-cell>'
            f'<s-table-cell class="nowrap">{odoo_cell}</s-table-cell>'
            f'</s-table-row>'
        )

    to_order_html = f"""<s-section heading="Needs ordering ({len(to_order_rows)})">
<p class="muted" style="margin:0 0 10px">Components currently blocking finished SKUs from being built -- not what you have, but what you're out of.</p>
<div class="table-scroll">
<s-table>
<s-table-header-row>
<s-table-header>Component SKU</s-table-header><s-table-header>Name</s-table-header><s-table-header>Stock</s-table-header><s-table-header>On order</s-table-header><s-table-header>Blocking</s-table-header><s-table-header>Odoo</s-table-header>
</s-table-header-row>
<s-table-body>
{''.join(order_row_html(e) for e in to_order_rows) if to_order_rows else ''}
</s-table-body>
</s-table>
</div>
{'<s-paragraph>Nothing blocking production right now.</s-paragraph>' if not to_order_rows else ''}
</s-section>""" if results else '<s-section><s-paragraph>No sync has run yet -- check back in a few minutes.</s-paragraph></s-section>'

    return f"""<s-stack gap="base">
<div style="display:flex; gap:12px; width:100%;">
<s-section heading="Last synced" style="flex:1"><s-paragraph>{age}</s-paragraph></s-section>
<s-section heading="In stock" style="flex:1"><s-paragraph>{in_stock}</s-paragraph></s-section>
<s-section heading="Out of stock" style="flex:1"><s-paragraph>{out_of_stock}</s-paragraph></s-section>
<s-section heading="Errors" style="flex:1"><s-paragraph>{errored}</s-paragraph></s-section>
</div>
<div class="subview-toggle">
  <button type="button" class="subview-btn active" data-view="all" onclick="switchInventoryView('all')">All items</button>
  <button type="button" class="subview-btn" data-view="order" onclick="switchInventoryView('order')">Needs ordering</button>
</div>
<div class="filter-toolbar">
  <input type="text" id="i-search" placeholder="Search SKU or product title...">
  <select id="i-status"><option value="">All products</option><option value="out">Out of stock</option><option value="in">In stock</option><option value="error">Error</option><option value="untracked">Not tracked</option></select>
</div>
<div id="inv-view-all">
<s-section>
<div class="inv-group-list">
{''.join(sections) if sections else '<s-paragraph>No sync has run yet -- check back in a few minutes.</s-paragraph>'}
</div>
</s-section>
</div>
<div id="inv-view-order" style="display:none">
{to_order_html}
</div>
</s-stack>"""


# Shared across tabs (Inventory and Overview both open SKU detail), so
# this lives once in the page shell rather than inside a lazily-loaded
# tab's content -- otherwise clicking an Overview row before the
# Inventory tab has ever loaded would find no modal in the DOM yet.
INVENTORY_DETAIL_MODAL_HTML = """<div id="inventory-detail-modal" class="detail-modal-overlay" style="display:none">
  <div class="detail-modal">
    <button type="button" class="detail-modal-close" id="inventory-detail-close">&times;</button>
    <div id="inventory-detail-body">Loading...</div>
  </div>
</div>
<script>
(function() {
  var closeBtn = document.getElementById('inventory-detail-close');
  var overlay = document.getElementById('inventory-detail-modal');
  closeBtn.addEventListener('click', function() { overlay.style.display = 'none'; });
  overlay.addEventListener('click', function(e) { if (e.target === overlay) overlay.style.display = 'none'; });
})();
</script>"""


def render_history_section():
    runs = _read_jsonl_tail(RUNS_LOG_PATH, 50)
    changes = _read_jsonl_tail(SKU_HISTORY_PATH, 200)

    def fmt_ts(ts):
        return time.strftime("%Y-%m-%d %H:%M", time.localtime(ts)) if ts else "-"

    run_rows = []
    for r in runs:
        status = r.get("status")
        if status == "done":
            badge = '<s-badge tone="success">Done</s-badge>' if not r.get("error") else '<s-badge tone="warning">Done (with errors)</s-badge>'
        else:
            badge = '<s-badge tone="critical">Error</s-badge>'
        done, total = r.get("done"), r.get("total")
        progress_cell = f"{done}/{total}" if total else "-"
        run_rows.append(
            f'<s-table-row><s-table-cell class="nowrap">{fmt_ts(r.get("ts"))}</s-table-cell>'
            f'<s-table-cell>{badge}</s-table-cell>'
            f'<s-table-cell>{progress_cell}</s-table-cell>'
            f'<s-table-cell>{r.get("error") or "-"}</s-table-cell></s-table-row>'
        )

    change_rows = []
    for c in changes:
        sku = c.get("sku", "")
        title = c.get("title") or sku
        change_rows.append(
            f'<s-table-row data-search="{(sku + " " + title).lower()}">'
            f'<s-table-cell class="nowrap">{fmt_ts(c.get("ts"))}</s-table-cell>'
            f'<s-table-cell><b class="nowrap">{sku}</b></s-table-cell>'
            f'<s-table-cell>{title}</s-table-cell>'
            f'<s-table-cell class="nowrap">{c.get("qty")}</s-table-cell></s-table-row>'
        )

    disk_note = "" if os.path.isdir(HISTORY_DIR) else (
        '<s-banner tone="warning"><s-paragraph>No persistent disk found at '
        f'{HISTORY_DIR} -- history will not survive a restart until one is attached.</s-paragraph></s-banner>'
    )

    return f"""<s-stack gap="base">
{disk_note}
<s-section heading="Recent sync runs (last {len(runs)})">
<div class="table-scroll">
<s-table>
<s-table-header-row>
<s-table-header>When</s-table-header><s-table-header>Result</s-table-header><s-table-header>SKUs processed</s-table-header><s-table-header>Error</s-table-header>
</s-table-header-row>
<s-table-body>
{''.join(run_rows) if run_rows else '<s-table-row><s-table-cell colspan="4">No runs logged yet.</s-table-cell></s-table-row>'}
</s-table-body>
</s-table>
</div>
</s-section>
<s-section heading="Recent stock changes (last {len(changes)})">
<div class="filter-toolbar">
  <input type="text" id="h-search" placeholder="Search SKU or product title...">
</div>
<div class="table-scroll">
<s-table>
<s-table-header-row>
<s-table-header>When</s-table-header><s-table-header>SKU</s-table-header><s-table-header>Product</s-table-header><s-table-header>New qty</s-table-header>
</s-table-header-row>
<s-table-body id="history-table-body">
{''.join(change_rows) if change_rows else '<s-table-row><s-table-cell colspan="4">No quantity changes logged yet.</s-table-cell></s-table-row>'}
</s-table-body>
</s-table>
</div>
</s-section>
</s-stack>"""


def render_overview_section(days=30):
    """Landing tab: one scannable page pulling the headline number from
    each other tab, plus a concrete, clickable list of what actually
    needs attention right now (out-of-stock SKUs reuse the same detail
    modal the Inventory tab uses) -- rather than making someone click
    through four tabs just to see if anything's wrong."""
    order_rows = audit_sync(days)
    flagged = sum(1 for r in order_rows if r["issues"] and not r["dismissed"])
    dismissed = sum(1 for r in order_rows if r["dismissed"])
    clean = len(order_rows) - flagged - dismissed

    inv_results = _latest_inventory_snapshot["results"]
    inv_updated_at = _latest_inventory_snapshot["updated_at"]
    out_of_stock_rows = sorted(
        (r for r in inv_results if r.get("available_to_sell") == 0 and "error" not in r and "skipped" not in r),
        key=lambda r: r.get("sku", "")
    )
    in_stock = sum(1 for r in inv_results if (r.get("available_to_sell") or 0) > 0)
    inv_errors = sum(1 for r in inv_results if "error" in r)
    inv_age = f"{int((time.time() - inv_updated_at) / 60)} min ago" if inv_updated_at else "never run yet"

    last_runs = _read_jsonl_tail(RUNS_LOG_PATH, 1)
    last_run = last_runs[0] if last_runs else None

    product_rows = audit_products()
    missing_from_odoo = sum(1 for r in product_rows if r["odoo_id"] is None)
    missing_bom = sum(1 for r in product_rows if r["missing_bom"])
    catalog_issues = missing_from_odoo + missing_bom

    def tile(label, value, tone, tab):
        color = {"critical": "var(--critical)", "warning": "var(--warning)",
                 "success": "var(--success)", "neutral": "var(--text-faint)"}[tone]
        return (f'<div class="overview-tile" data-jump-tab="{tab}">'
                f'<div class="tile-label"><span class="tile-dot" style="background:{color}"></span>{label}</div>'
                f'<div class="tile-value">{value}</div></div>')

    tiles = (
        tile("Orders need attention", flagged, "critical" if flagged else "success", "orders")
        + (tile("Out of stock", "no data", "neutral", "inventory") if not inv_updated_at else
           tile("Out of stock", len(out_of_stock_rows), "critical" if out_of_stock_rows else "success", "inventory"))
        + tile("Catalog issues", catalog_issues, "warning" if catalog_issues else "success", "products")
        + tile("Last sync run", (last_run["status"] if last_run else "never run"),
               "critical" if (last_run and last_run["status"] == "error") else "success", "history")
    )

    attention_rows = []
    for r in out_of_stock_rows[:15]:
        sku = r.get("sku", "")
        title = r.get("product_title") or sku
        attention_rows.append(
            f'<s-table-row class="clickable-row" data-sku="{sku}">'
            f'<s-table-cell><b class="nowrap">{sku}</b></s-table-cell>'
            f'<s-table-cell>{title}</s-table-cell>'
            f'<s-table-cell><s-badge tone="critical">Out of stock</s-badge></s-table-cell>'
            f'</s-table-row>'
        )
    more_note = (f'<p class="muted">+{len(out_of_stock_rows) - 15} more -- see the Inventory tab for the full list.</p>'
                 if len(out_of_stock_rows) > 15 else "")

    last_run_detail = ""
    if last_run:
        last_run_detail = f" ({last_run['error']})" if last_run.get("error") else ""

    return f"""<s-stack gap="base">
<div class="overview-tiles">{tiles}</div>
<s-section heading="Needs attention: out of stock ({len(out_of_stock_rows)})">
<div class="table-scroll">
<s-table>
<s-table-header-row><s-table-header>SKU</s-table-header><s-table-header>Product</s-table-header><s-table-header>Status</s-table-header></s-table-header-row>
<s-table-body>
{''.join(attention_rows) if attention_rows else '<s-table-row><s-table-cell colspan="3">Nothing out of stock right now.</s-table-cell></s-table-row>'}
</s-table-body>
</s-table>
</div>
{more_note}
</s-section>
<s-section heading="At a glance">
<s-paragraph>Orders (last {days}d): {flagged} flagged, {dismissed} dismissed, {clean} clean.</s-paragraph>
<s-paragraph>Inventory: {in_stock} in stock, {len(out_of_stock_rows)} out of stock, {inv_errors} errors. Last synced {inv_age}.</s-paragraph>
<s-paragraph>Catalog: {missing_from_odoo} Shopify SKU(s) missing from Odoo, {missing_bom} manufactured item(s) with no BOM.</s-paragraph>
<s-paragraph>Last inventory sync run: {last_run['status'] if last_run else 'never run'}{last_run_detail}.</s-paragraph>
</s-section>
</s-stack>"""


FILTER_JS = """
function backButtonHtml() {
  return '<button type="button" class="back-btn" onclick="switchTab(\\'overview\\')">&larr; Back to Overview</button>';
}
function switchInventoryView(view) {
  const all = document.getElementById('inv-view-all');
  const order = document.getElementById('inv-view-order');
  if (!all || !order) return;
  all.style.display = view === 'all' ? '' : 'none';
  order.style.display = view === 'order' ? '' : 'none';
  document.querySelectorAll('.subview-btn').forEach(function(btn) {
    btn.classList.toggle('active', btn.dataset.view === view);
  });
}
function wireFilters() {
  const search = document.getElementById('f-search');
  const flag = document.getElementById('f-flag');
  const financial = document.getElementById('f-financial');
  const fulfillment = document.getElementById('f-fulfillment');
  if (!search) return;
  function apply() {
    const q = search.value.toLowerCase();
    const rows = document.querySelectorAll('#sync-table-body s-table-row');
    rows.forEach(function(row) {
      const matchesSearch = !q || row.dataset.search.includes(q);
      const matchesFlag = !flag.value || row.dataset.flagged === flag.value;
      const matchesFinancial = !financial.value || row.dataset.financial === financial.value;
      const matchesFulfillment = !fulfillment.value || row.dataset.fulfillment === fulfillment.value;
      row.style.display = (matchesSearch && matchesFlag && matchesFinancial && matchesFulfillment) ? '' : 'none';
    });
  }
  [search, flag, financial, fulfillment].forEach(function(el) { el.addEventListener('input', apply); });
}

function setStat(key, value) {
  const el = document.querySelector('[data-stat="' + key + '"]');
  if (el) el.textContent = value;
}

function recomputeSummary() {
  const rows = document.querySelectorAll('#sync-table-body s-table-row');
  let flagged = 0, dismissed = 0;
  rows.forEach(function(r) {
    if (r.dataset.dismissed === '1') dismissed++;
    else if (r.dataset.flagged === '1') flagged++;
  });
  setStat('flagged', flagged);
  setStat('dismissed', dismissed);
  setStat('clean', rows.length - flagged - dismissed);
}

function showActionError(order, message) {
  console.error('Dismiss/restore failed for', order, message);
  const container = document.querySelector('.action-cell[data-order="' + order + '"]');
  if (!container) return;
  let banner = container.querySelector('s-banner');
  if (!banner) {
    banner = document.createElement('s-banner');
    banner.setAttribute('tone', 'critical');
    container.appendChild(banner);
  }
  banner.innerHTML = '<s-paragraph>' + message + '</s-paragraph>';
}

function patchRowAfterToggle(order, wasDismiss) {
  const row = document.querySelector('s-table-row[data-order="' + order + '"]');
  if (!row) return;
  row.dataset.dismissed = wasDismiss ? '1' : '0';
  const actionCell = document.querySelector('.action-cell[data-order="' + order + '"]');
  if (actionCell) {
    const hash = actionCell.dataset.hash || '';
    const issueText = (row.querySelector('.issue-cell') || {}).textContent || '';
    let fixHtml = '';
    if (!wasDismiss) {
      if (issueText.indexOf('Missing from Odoo entirely') !== -1) {
        fixHtml += '<s-button type="button" variant="primary" data-action="fix" data-fix-issue="missing_from_odoo" data-order="' + order + '">Create in Odoo</s-button>';
      }
      if (issueText.indexOf('Flagged in Odoo for delivery review') !== -1 || issueText.indexOf('Fulfilled in Shopify but not marked shipped') !== -1) {
        fixHtml += '<s-button type="button" variant="primary" data-action="fix" data-fix-issue="delivery" data-order="' + order + '">Update Delivery</s-button>';
      }
    }
    const menuButtons = wasDismiss
      ? '<s-button type="button" variant="secondary" data-action="restore" data-order="' + order + '">Restore</s-button>'
      : fixHtml + '<s-button type="button" variant="secondary" tone="critical" data-action="dismiss" data-order="' + order + '" data-hash="' + hash + '">Dismiss</s-button>';
    actionCell.innerHTML = '<details class="action-menu"><summary>&ctdot;</summary>' +
      '<div class="action-menu-content">' + menuButtons + '</div></details>';
    actionCell.querySelectorAll('s-button[data-action="dismiss"], s-button[data-action="restore"]').forEach(wireActionButton);
    actionCell.querySelectorAll('s-button[data-action="fix"]').forEach(wireFixButton);
  }
  const orderCell = row.querySelector('.order-cell');
  if (orderCell) {
    orderCell.style.borderLeftColor = wasDismiss ? '#8c9196' : '#d72c0d';
  }
  const issueCell = row.querySelector('.issue-cell');
  if (issueCell) {
    const hasBadge = issueCell.querySelector('s-badge');
    if (wasDismiss && !hasBadge) {
      issueCell.insertAdjacentHTML('beforeend', ' <s-badge tone="neutral">Dismissed</s-badge>');
    } else if (!wasDismiss && hasBadge) {
      hasBadge.remove();
    }
  }
  recomputeSummary();
}

async function dismissAction(btn) {
  const order = btn.dataset.order;
  const isDismiss = btn.dataset.action === 'dismiss';
  btn.disabled = true;
  try {
    const headers = Object.assign({'Content-Type': 'application/json'}, await window.__dashAuthHeaders());
    const resp = await fetch('/dismiss', {
      method: 'POST',
      headers: headers,
      body: JSON.stringify({order: order, hash: isDismiss ? btn.dataset.hash : ''}),
    });
    if (!resp.ok) {
      const text = await resp.text();
      showActionError(order, 'Request failed (' + resp.status + '): ' + text);
      btn.disabled = false;
      return;
    }
    patchRowAfterToggle(order, isDismiss);
  } catch (err) {
    showActionError(order, 'Error: ' + err.message);
    btn.disabled = false;
  }
}

function wireActionButton(btn) {
  if (!btn) return;
  btn.addEventListener('click', function() { dismissAction(btn); });
}

async function fixAction(btn) {
  const order = btn.dataset.order;
  const issue = btn.dataset.fixIssue;
  btn.disabled = true;
  const originalText = btn.textContent;
  btn.textContent = 'Working...';
  try {
    const headers = Object.assign({'Content-Type': 'application/json'}, await window.__dashAuthHeaders());
    const resp = await fetch('/fix', {
      method: 'POST',
      headers: headers,
      body: JSON.stringify({order: order, issue: issue}),
    });
    if (!resp.ok) {
      const text = await resp.text();
      showActionError(order, 'Fix failed (' + resp.status + '): ' + text);
      btn.disabled = false;
      btn.textContent = originalText;
      return;
    }
    // Unlike dismiss/restore, a real fix can change many things about this
    // row (it now exists in Odoo, may be confirmed/invoiced/locked too) --
    // a full refetch is the only way to reflect that accurately.
    if (window.__dashRefresh) window.__dashRefresh();
  } catch (err) {
    showActionError(order, 'Error: ' + err.message);
    btn.disabled = false;
    btn.textContent = originalText;
  }
}

function wireFixButton(btn) {
  if (!btn) return;
  btn.addEventListener('click', function() { fixAction(btn); });
}

async function fixSkuAction(btn) {
  const sku = btn.dataset.sku;
  const order = btn.dataset.order;
  btn.disabled = true;
  const originalText = btn.textContent;
  btn.textContent = 'Working...';
  try {
    const headers = Object.assign({'Content-Type': 'application/json'}, await window.__dashAuthHeaders());
    const resp = await fetch('/fix-product', {
      method: 'POST',
      headers: headers,
      body: JSON.stringify({sku: sku, order: order}),
    });
    const result = await resp.json().catch(function() { return {}; });
    if (!resp.ok) {
      showProductActionError(sku, 'Fix failed (' + resp.status + '): ' + (result.error || resp.statusText));
      btn.disabled = false;
      btn.textContent = originalText;
      return;
    }
    if (result.odoo_id) {
      const odooUrl = ODOO_BASE_URL + '/web#model=product.template&view_type=form&id=' + result.odoo_id;
      const link = document.createElement('a');
      link.href = odooUrl;
      link.target = '_blank';
      link.rel = 'noopener';
      document.body.appendChild(link);
      link.click();
      link.remove();
    }
    // The order's row can change in several ways (line attached or not,
    // issue list shrinking) -- same reasoning as fixAction above, a full
    // refetch is the only way to reflect that accurately.
    if (window.__dashRefresh) window.__dashRefresh();
  } catch (err) {
    showProductActionError(sku, 'Error: ' + err.message);
    btn.disabled = false;
    btn.textContent = originalText;
  }
}

function wireSkuFixButton(btn) {
  if (!btn) return;
  btn.addEventListener('click', function() { fixSkuAction(btn); });
}

function wireActions(getAuthHeaders) {
  window.__dashAuthHeaders = getAuthHeaders;
  document.querySelectorAll('[data-action="dismiss"], [data-action="restore"]').forEach(wireActionButton);
  document.querySelectorAll('[data-action="fix"]').forEach(wireFixButton);
  document.querySelectorAll('[data-action="fix-sku"]').forEach(wireSkuFixButton);
}

function wireActionMenuAutoClose() {
  if (window.__actionMenuCloseWired) return;
  window.__actionMenuCloseWired = true;
  document.addEventListener('click', function(e) {
    document.querySelectorAll('.action-menu[open]').forEach(function(menu) {
      if (!menu.contains(e.target)) menu.removeAttribute('open');
    });
  });
}

function wireAll(getAuthHeaders, refreshFn) {
  window.__dashRefresh = function() { refreshFn(); };
  wireFilters();
  wireActions(getAuthHeaders);
  wireActionMenuAutoClose();
  const refreshBtn = document.getElementById('refresh-btn');
  if (refreshBtn) {
    refreshBtn.addEventListener('click', function() {
      const daysInput = document.getElementById('f-days');
      refreshFn(daysInput ? daysInput.value : undefined);
    });
  }
}

function wireProductFilters() {
  const search = document.getElementById('p-search');
  const status = document.getElementById('p-status');
  if (!search) return;
  function apply() {
    const q = search.value.toLowerCase();
    const rows = document.querySelectorAll('#products-table-body s-table-row');
    rows.forEach(function(row) {
      const matchesSearch = !q || row.dataset.search.includes(q);
      const matchesFilter = !status.value || row.dataset.status === status.value;
      row.style.display = (matchesSearch && matchesFilter) ? '' : 'none';
    });
  }
  [search, status].forEach(function(el) { el.addEventListener('input', apply); });
  wireProductFixButtons();
}

function wireInventoryFilters() {
  const search = document.getElementById('i-search');
  const status = document.getElementById('i-status');
  if (search) {
    function apply() {
      const q = search.value.toLowerCase();
      const rows = document.querySelectorAll('#inventory-content s-table-row[data-sku]');
      rows.forEach(function(row) {
        const matchesSearch = !q || row.dataset.search.includes(q);
        const matchesFilter = !status.value || row.dataset.status === status.value;
        const show = matchesSearch && matchesFilter;
        row.style.display = show ? '' : 'none';
        // A matching row inside a collapsed category would otherwise stay
        // hidden by its own <details> even though the filter "found" it.
        if (show && q) {
          const details = row.closest('details.inv-group');
          if (details) details.open = true;
        }
      });
    }
    [search, status].forEach(function(el) { el.addEventListener('input', apply); });
  }
  wireInventoryRowClicks();
}

async function showInventoryDetail(sku) {
  const modal = document.getElementById('inventory-detail-modal');
  const body = document.getElementById('inventory-detail-body');
  if (!modal || !body) return;
  modal.style.display = 'flex';
  body.innerHTML = 'Loading...';
  try {
    const headers = await window.__dashAuthHeaders();
    const resp = await fetch('/' + window.__dashBase + '/inventory-detail?sku=' + encodeURIComponent(sku), { headers: headers });
    if (!resp.ok) {
      body.innerHTML = '<s-banner tone="critical"><s-paragraph>Failed to load (' + resp.status + '): ' + await resp.text() + '</s-paragraph></s-banner>';
      return;
    }
    body.innerHTML = await resp.text();
  } catch (err) {
    body.innerHTML = '<s-banner tone="critical"><s-paragraph>Error: ' + err.message + '</s-paragraph></s-banner>';
  }
}

function wireSkuRowClicks(containerId) {
  document.querySelectorAll('#' + containerId + ' s-table-row[data-sku]').forEach(function(row) {
    row.addEventListener('click', function() { showInventoryDetail(row.dataset.sku); });
  });
}
function wireInventoryRowClicks() { wireSkuRowClicks('inventory-content'); }

function wireOverviewTiles() {
  wireSkuRowClicks('overview-content');
  document.querySelectorAll('#overview-content .overview-tile[data-jump-tab]').forEach(function(tile) {
    tile.addEventListener('click', function() { switchTab(tile.dataset.jumpTab); });
  });
}

function wireHistoryFilters() {
  const search = document.getElementById('h-search');
  if (!search) return;
  search.addEventListener('input', function() {
    const q = search.value.toLowerCase();
    document.querySelectorAll('#history-table-body s-table-row').forEach(function(row) {
      row.style.display = (!q || row.dataset.search.includes(q)) ? '' : 'none';
    });
  });
}

function showProductActionError(sku, message) {
  console.error('Fix failed for', sku, message);
  const container = document.querySelector('.action-cell[data-sku="' + sku + '"]');
  if (!container) return;
  let banner = container.querySelector('s-banner');
  if (!banner) {
    banner = document.createElement('s-banner');
    banner.setAttribute('tone', 'critical');
    container.appendChild(banner);
  }
  banner.innerHTML = '<s-paragraph>' + message + '</s-paragraph>';
}

async function fixProductAction(btn) {
  const sku = btn.dataset.sku;
  btn.disabled = true;
  const originalText = btn.textContent;
  btn.textContent = 'Working...';
  try {
    const headers = Object.assign({'Content-Type': 'application/json'}, await window.__dashAuthHeaders());
    const resp = await fetch('/fix-product', {
      method: 'POST',
      headers: headers,
      body: JSON.stringify({sku: sku}),
    });
    const result = await resp.json().catch(function() { return {}; });
    if (!resp.ok) {
      showProductActionError(sku, 'Fix failed (' + resp.status + '): ' + (result.error || resp.statusText));
      btn.disabled = false;
      btn.textContent = originalText;
      return;
    }
    const odooUrl = ODOO_BASE_URL + '/web#model=product.template&view_type=form&id=' + result.odoo_id;
    // window.open()-then-redirect doesn't survive Shopify's embedded
    // iframe (silently inert there) -- a real anchor click does, since
    // the table's own target="_blank" links already work fine in this
    // same context, so this reuses that exact mechanism instead.
    const link = document.createElement('a');
    link.href = odooUrl;
    link.target = '_blank';
    link.rel = 'noopener';
    document.body.appendChild(link);
    link.click();
    link.remove();
    const row = document.querySelector('#products-table-body s-table-row[data-sku="' + sku + '"]');
    if (row) {
      // A freshly created product has no BOM yet -- "missing_bom", not
      // fully "ok", until one gets added in the tab that just opened.
      row.dataset.status = 'missing_bom';
      const orderCell = row.querySelector('.order-cell');
      if (orderCell) orderCell.style.borderLeftColor = '#b98900';
      const cells = row.querySelectorAll('s-table-cell');
      if (cells[2]) cells[2].innerHTML = '<s-badge tone="warning">Missing BOM</s-badge>';
      if (cells[3]) {
        const shopifyLink = cells[3].querySelector('a');
        cells[3].innerHTML = (shopifyLink ? shopifyLink.outerHTML : '') +
          ' <a href="' + odooUrl + '" target="_blank" rel="noopener">Odoo</a>';
      }
      if (cells[4]) cells[4].innerHTML = '-';
    }
  } catch (err) {
    showProductActionError(sku, 'Error: ' + err.message);
    btn.disabled = false;
    btn.textContent = originalText;
  }
}

function wireProductFixButtons() {
  document.querySelectorAll('[data-action="fix-product"]').forEach(function(btn) {
    btn.addEventListener('click', function() { fixProductAction(btn); });
  });
}
"""


def render_dashboard(rows, days):
    # Phase B (deferred): Refresh still does a full page reload here rather
    # than the AJAX fetch+replace used by the embedded /app -- only Dismiss/
    # Restore get the no-reload treatment for now, via the shared FILTER_JS.
    # Products tab mirrors the embedded app's, fetched lazily on first click.
    return f"""<!doctype html><html><head><meta charset="utf-8">
<title>920D Shopify/Odoo Sync Status</title>
<script src="https://cdn.shopify.com/shopifycloud/polaris.js"></script>
<style>{DASHBOARD_CSS}</style></head><body>
<div class="page-wrap">
<h1>920D Shopify &harr; Odoo Sync Status</h1>
<div class="tabs">
  <button class="tab-btn active" id="tab-overview-btn">Overview</button>
  <button class="tab-btn" id="tab-orders-btn">Orders</button>
  <button class="tab-btn" id="tab-products-btn">Products</button>
  <button class="tab-btn" id="tab-inventory-btn">Inventory</button>
  <button class="tab-btn" id="tab-history-btn">History</button>
</div>
<div id="overview-content">Loading...</div>
<div id="orders-content" style="display:none">
<button type="button" class="back-btn" onclick="switchTab('overview')">&larr; Back to Overview</button>
{render_table_section(rows, days)}
</div>
<div id="products-content" style="display:none">Loading...</div>
<div id="inventory-content" style="display:none">Loading...</div>
<div id="history-content" style="display:none">Loading...</div>
{INVENTORY_DETAIL_MODAL_HTML}
</div>
<script>{FILTER_JS}
window.__dashBase = 'dashboard';
const ODOO_BASE_URL = {json.dumps(ODOO_URL)};
let currentDays = {days};
async function getAuthHeaders() {{ return {{}}; }}
async function loadOrders(days) {{
  currentDays = days || currentDays;
  const el = document.getElementById('orders-content');
  el.innerHTML = 'Loading...';
  const resp = await fetch('/dashboard/data?days=' + currentDays, {{ headers: await getAuthHeaders() }});
  if (!resp.ok) {{
    el.innerHTML = '<s-banner tone="critical"><s-paragraph>Failed to load (' + resp.status + '): ' + await resp.text() + '</s-paragraph></s-banner>';
    return;
  }}
  el.innerHTML = backButtonHtml() + await resp.text();
  wireAll(getAuthHeaders, loadOrders);
}}
let productsLoaded = false;
async function loadProducts() {{
  const el = document.getElementById('products-content');
  el.innerHTML = 'Loading...';
  const resp = await fetch('/dashboard/products-data', {{ headers: await getAuthHeaders() }});
  if (!resp.ok) {{
    el.innerHTML = '<s-banner tone="critical"><s-paragraph>Failed to load (' + resp.status + '): ' + await resp.text() + '</s-paragraph></s-banner>';
    return;
  }}
  el.innerHTML = backButtonHtml() + await resp.text();
  wireProductFilters();
  productsLoaded = true;
}}
let inventoryLoaded = false;
async function loadInventory() {{
  const el = document.getElementById('inventory-content');
  el.innerHTML = 'Loading...';
  const resp = await fetch('/dashboard/inventory-data', {{ headers: await getAuthHeaders() }});
  if (!resp.ok) {{
    el.innerHTML = '<s-banner tone="critical"><s-paragraph>Failed to load (' + resp.status + '): ' + await resp.text() + '</s-paragraph></s-banner>';
    return;
  }}
  el.innerHTML = backButtonHtml() + await resp.text();
  wireInventoryFilters();
  inventoryLoaded = true;
}}
let historyLoaded = false;
async function loadHistory() {{
  const el = document.getElementById('history-content');
  el.innerHTML = 'Loading...';
  const resp = await fetch('/dashboard/history-data', {{ headers: await getAuthHeaders() }});
  if (!resp.ok) {{
    el.innerHTML = '<s-banner tone="critical"><s-paragraph>Failed to load (' + resp.status + '): ' + await resp.text() + '</s-paragraph></s-banner>';
    return;
  }}
  el.innerHTML = backButtonHtml() + await resp.text();
  wireHistoryFilters();
  historyLoaded = true;
}}
let overviewLoaded = false;
async function loadOverview() {{
  const el = document.getElementById('overview-content');
  el.innerHTML = 'Loading...';
  const resp = await fetch('/dashboard/overview-data', {{ headers: await getAuthHeaders() }});
  if (!resp.ok) {{
    el.innerHTML = '<s-banner tone="critical"><s-paragraph>Failed to load (' + resp.status + '): ' + await resp.text() + '</s-paragraph></s-banner>';
    return;
  }}
  el.innerHTML = await resp.text();
  wireOverviewTiles();
  overviewLoaded = true;
}}
function switchTab(tab) {{
  document.getElementById('overview-content').style.display = (tab === 'overview') ? '' : 'none';
  document.getElementById('orders-content').style.display = (tab === 'orders') ? '' : 'none';
  document.getElementById('products-content').style.display = (tab === 'products') ? '' : 'none';
  document.getElementById('inventory-content').style.display = (tab === 'inventory') ? '' : 'none';
  document.getElementById('history-content').style.display = (tab === 'history') ? '' : 'none';
  document.getElementById('tab-overview-btn').classList.toggle('active', tab === 'overview');
  document.getElementById('tab-orders-btn').classList.toggle('active', tab === 'orders');
  document.getElementById('tab-products-btn').classList.toggle('active', tab === 'products');
  document.getElementById('tab-inventory-btn').classList.toggle('active', tab === 'inventory');
  document.getElementById('tab-history-btn').classList.toggle('active', tab === 'history');
  if (tab === 'overview' && !overviewLoaded) loadOverview();
  if (tab === 'products' && !productsLoaded) loadProducts();
  if (tab === 'inventory' && !inventoryLoaded) loadInventory();
  if (tab === 'history' && !historyLoaded) loadHistory();
}}
document.getElementById('tab-overview-btn').addEventListener('click', function() {{ switchTab('overview'); }});
document.getElementById('tab-orders-btn').addEventListener('click', function() {{ switchTab('orders'); }});
document.getElementById('tab-products-btn').addEventListener('click', function() {{ switchTab('products'); }});
document.getElementById('tab-inventory-btn').addEventListener('click', function() {{ switchTab('inventory'); }});
document.getElementById('tab-history-btn').addEventListener('click', function() {{ switchTab('history'); }});
loadOverview();
wireAll(getAuthHeaders, loadOrders);
</script>
</body></html>"""


def check_dashboard_auth():
    if not DASHBOARD_PASSWORD:
        return True
    auth = request.authorization
    # auth.password is None for non-Basic schemes (e.g. the embedded app's
    # "Authorization: Bearer <token>") -- hmac.compare_digest throws on
    # None instead of just failing the comparison, so that has to be
    # checked explicitly before it ever reaches compare_digest.
    if not auth or not auth.password:
        return False
    return hmac.compare_digest(auth.password, DASHBOARD_PASSWORD)


def check_any_dashboard_auth():
    """Accepts either the standalone /dashboard's Basic Auth or the
    embedded /app's App Bridge session token -- the dismiss action is
    reachable from both pages, so it has to recognize whichever one the
    request actually came from."""
    if check_dashboard_auth():
        return True
    auth_header = request.headers.get("Authorization", "")
    token = auth_header[7:] if auth_header.startswith("Bearer ") else ""
    return bool(token and verify_shopify_id_token(token))


@app.route("/dismiss", methods=["POST"])
def dismiss_issue():
    if not check_any_dashboard_auth():
        return jsonify({"error": "unauthorized"}), 401
    data = request.get_json(force=True, silent=True) or {}
    order_name = data.get("order")
    issue_hash = data.get("hash") or False
    if not order_name:
        return jsonify({"error": "missing order"}), 400
    order_id = find_existing_order(order_name)
    if not order_id:
        return jsonify({"error": "order not found"}), 404
    odoo("sale.order", "write", [[order_id], {"x_dashboard_dismissed_hash": issue_hash}])
    return jsonify({"status": "ok"})


def update_delivery_for_order(order_name):
    """Validates the order's real delivery in Odoo -- the exact same
    write-quantity-then-button_validate pattern used throughout this
    session's manual cleanups (920-36376 and the 78 orders fixed after
    it), now available as a one-click action instead of a script.

    Deliberately refuses to touch anything if the linked Manufacturing
    Order isn't done yet, rather than force-completing it -- that's a real
    claim about physical production having happened, not something a
    button should assert on its own. The earlier bulk cleanups that DID
    force-complete MOs were explicit, supervised, one-time decisions, not
    a behavior this always-available button should repeat silently."""
    order_id = find_existing_order(order_name)
    if not order_id:
        raise ValueError("order not found in Odoo")

    mos = odoo("mrp.production", "search_read",
               [[("origin", "=", f"Shopify backorder: {order_name}")]], {"fields": ["state"]})
    if mos and not all(m["state"] == "done" for m in mos):
        raise ValueError("Linked Manufacturing Order isn't marked Done yet -- build it first")

    pickings = odoo("stock.picking", "search_read",
                     [[("sale_id", "=", order_id), ("state", "not in", ("done", "cancel"))]],
                     {"fields": ["id", "move_ids"]})
    for p in pickings:
        moves = odoo("stock.move", "read", [p["move_ids"]], {"fields": ["id", "product_uom_qty"]})
        for m in moves:
            odoo("stock.move", "write", [[m["id"]], {"quantity": m["product_uom_qty"]}])
        odoo("stock.picking", "button_validate", [[p["id"]]])

    odoo("sale.order", "write", [[order_id], {"x_delivery_review_needed": False, "locked": True}])


@app.route("/fix", methods=["POST"])
def fix_issue():
    """Applies a real fix for one specific issue type, reusing the exact
    same logic the live webhook uses rather than a simplified duplicate.
    Handles "missing_from_odoo" (create the order from Shopify's real
    current data) and "delivery" (validate the real delivery) -- other
    issue types don't have a safe one-click fix (e.g. a refund mismatch
    needs a human to look at WHY before any action is taken)."""
    if not check_any_dashboard_auth():
        return jsonify({"error": "unauthorized"}), 401
    data = request.get_json(force=True, silent=True) or {}
    order_name = data.get("order")
    issue_type = data.get("issue")
    if not order_name:
        return jsonify({"error": "missing order"}), 400

    try:
        if issue_type == "missing_from_odoo":
            token = shopify_access_token()
            payload = fetch_shopify_order_by_name(token, order_name)
            if not payload:
                return jsonify({"error": "order not found in Shopify"}), 404
            new_id = sync_order_from_payload(payload)
            return jsonify({"status": "ok", "odoo_id": new_id})
        elif issue_type == "delivery":
            update_delivery_for_order(order_name)
            return jsonify({"status": "ok"})
        else:
            return jsonify({"error": f"no automatic fix available for issue type: {issue_type}"}), 400
    except Exception as e:
        return jsonify({"error": str(e)}), 500


def try_attach_sku_to_order_line(order_name, sku, template_id):
    """Best-effort: if the order that flagged this SKU as unmatched still
    has an editable (not-yet-invoiced) line for it, attach the real
    product now that it exists. Silently does nothing if the order is
    already invoiced/locked -- Odoo blocks changing the product on an
    already-invoiced line by design (confirmed earlier this session), and
    that's correct behavior to respect here, not something to force past."""
    if not order_name:
        return False
    order_id = find_existing_order(order_name)
    if not order_id:
        return False
    line = odoo("sale.order.line", "search",
                [[("order_id", "=", order_id), ("name", "=", sku), ("product_id", "=", False)]], {"limit": 1})
    if not line:
        return False
    variant = odoo("product.product", "search", [[("product_tmpl_id", "=", template_id)]], {"limit": 1})
    if not variant:
        return False
    try:
        odoo("sale.order.line", "write", [line, {"product_id": variant[0]}])
        return True
    except Exception:
        return False


@app.route("/fix-product", methods=["POST"])
def fix_product():
    """Creates one missing product in Odoo from its real current Shopify
    data (see create_odoo_product_from_shopify). Shopify's REST API has no
    way to look up a single product by variant SKU directly, so this pulls
    the full catalog again and finds the match -- the same cost as loading
    the Products tab itself, acceptable for a one-off manual click.

    Optional "order" param: also tries to attach the product to that
    order's matching unmatched-SKU line, since this same action is called
    from both the Products tab (no order context) and the Orders tab's
    "Create SKU" button (has one)."""
    if not check_any_dashboard_auth():
        return jsonify({"error": "unauthorized"}), 401
    data = request.get_json(force=True, silent=True) or {}
    sku = data.get("sku")
    order_name = data.get("order")
    if not sku:
        return jsonify({"error": "missing sku"}), 400

    try:
        existing = odoo("product.template", "search", [[("default_code", "=", sku)]], {"limit": 1})
        if existing:
            line_attached = try_attach_sku_to_order_line(order_name, sku, existing[0])
            return jsonify({"status": "ok", "odoo_id": existing[0], "note": "already existed", "line_attached": line_attached})

        token = shopify_access_token()
        products = fetch_all_shopify_products(token)
        match = None
        for p in products:
            for v in p.get("variants", []):
                if (v.get("sku") or "").strip() == sku:
                    match = (p, v)
                    break
            if match:
                break
        if not match:
            return jsonify({"error": "SKU not found in Shopify"}), 404

        new_id = create_odoo_product_from_shopify(*match)
        line_attached = try_attach_sku_to_order_line(order_name, sku, new_id)
        return jsonify({"status": "ok", "odoo_id": new_id, "line_attached": line_attached})
    except Exception as e:
        return jsonify({"error": str(e)}), 500


@app.route("/dashboard", methods=["GET"])
def dashboard():
    if not check_dashboard_auth():
        return Response("Authentication required", 401, {"WWW-Authenticate": 'Basic realm="920D Sync Dashboard"'})
    if not (SHOPIFY_STORE_DOMAIN and SHOPIFY_CLIENT_ID and SHOPIFY_CLIENT_SECRET):
        return jsonify({"error": "Shopify API credentials not configured on this server"}), 500
    days = min(int(request.args.get("days", 60)), 365)
    try:
        rows = audit_sync(days)
    except urllib.error.HTTPError as e:
        return jsonify({"error": f"Shopify API error: {e.code} {e.read().decode()[:500]}"}), 502
    return Response(render_dashboard(rows, days), mimetype="text/html")


@app.route("/admin/fulfillment-check", methods=["GET"])
def admin_fulfillment_check():
    """One-off tool: given a comma-separated list of Shopify order names,
    reports each one's real fulfillment_status/financial_status straight
    from Shopify. Built 2026-11-19 to figure out which of the orders
    affected by the missing-delivery bug (skip_procurement blocked
    delivery creation 11/9-11/19) actually physically shipped already vs.
    are still sitting, since Odoo has no record either way for them."""
    if not check_dashboard_auth():
        return Response("Authentication required", 401, {"WWW-Authenticate": 'Basic realm="920D Sync Dashboard"'})
    if not (SHOPIFY_STORE_DOMAIN and SHOPIFY_CLIENT_ID and SHOPIFY_CLIENT_SECRET):
        return jsonify({"error": "Shopify API credentials not configured on this server"}), 500
    names = [n.strip() for n in (request.args.get("names") or "").split(",") if n.strip()]
    if not names:
        return jsonify({"error": "names query param is required, comma-separated"}), 400
    try:
        token = shopify_access_token()
        results = []
        for name in names:
            order = fetch_shopify_order_by_name(token, name)
            if not order:
                results.append({"name": name, "error": "not found in Shopify"})
                continue
            results.append({
                "name": name,
                "financial_status": order.get("financial_status"),
                "fulfillment_status": order.get("fulfillment_status"),
                "fulfillments": [{"status": f.get("status"), "created_at": f.get("created_at"),
                                   "tracking_number": f.get("tracking_number")} for f in order.get("fulfillments", [])],
            })
        return jsonify(results)
    except urllib.error.HTTPError as e:
        return jsonify({"error": f"Shopify API error: {e.code} {e.read().decode()[:500]}"}), 502


def _run_inventory_sync_job(job_id, sku_filter, dry_run):
    job = _inventory_sync_jobs[job_id]
    job["progress"] = {"done": 0, "total": 0}

    def on_progress(done, total):
        job["progress"] = {"done": done, "total": total}

    try:
        results = sync_inventory_to_shopify(sku_filter, dry_run, odoo_call=odoo_bg, on_progress=on_progress)
        job["status"] = "done"
        job["results"] = results
        if sku_filter is None and not dry_run:
            _record_inventory_snapshot(results)
            _record_sku_quantity_changes(results)
            errored = sum(1 for r in results if "error" in r)
            _record_run_log("done", job["progress"], error=f"{errored} SKU errors" if errored else None)
    except Exception as e:
        job["status"] = "error"
        job["error"] = str(e)[:1000]
        if sku_filter is None and not dry_run:
            _record_run_log("error", job["progress"], error=str(e)[:500])
    job["finished_at"] = time.time()


@app.route("/admin/inventory-sync", methods=["GET"])
def admin_inventory_sync():
    """Push Odoo's computed available-to-sell quantity to Shopify.
    ?skus=A,B,C restricts to just those SKUs (the supervised test batch,
    runs synchronously and returns the result directly); omit to run the
    full catalog, which takes minutes -- runs as a background job instead,
    returning a job_id to poll via /admin/inventory-sync/status. &dry_run=1
    computes and reports without actually pushing to Shopify."""
    if not check_dashboard_auth():
        return Response("Authentication required", 401, {"WWW-Authenticate": 'Basic realm="920D Sync Dashboard"'})
    if not (SHOPIFY_STORE_DOMAIN and SHOPIFY_CLIENT_ID and SHOPIFY_CLIENT_SECRET):
        return jsonify({"error": "Shopify API credentials not configured on this server"}), 500
    sku_filter = None
    if request.args.get("skus"):
        sku_filter = {s.strip() for s in request.args["skus"].split(",") if s.strip()}
    dry_run = request.args.get("dry_run") == "1"

    if sku_filter is not None:
        try:
            results = sync_inventory_to_shopify(sku_filter, dry_run)
            return jsonify({"dry_run": dry_run, "count": len(results), "results": results})
        except urllib.error.HTTPError as e:
            return jsonify({"error": f"Shopify API error: {e.code} {e.read().decode()[:500]}"}), 502

    job_id = str(uuid.uuid4())
    _inventory_sync_jobs[job_id] = {"status": "running", "started_at": time.time(), "dry_run": dry_run}
    threading.Thread(target=_run_inventory_sync_job, args=(job_id, None, dry_run), daemon=True).start()
    return jsonify({"job_id": job_id, "status": "running",
                     "poll": f"/admin/inventory-sync/status?job_id={job_id}"})


@app.route("/admin/inventory-sync/status", methods=["GET"])
def admin_inventory_sync_status():
    if not check_dashboard_auth():
        return Response("Authentication required", 401, {"WWW-Authenticate": 'Basic realm="920D Sync Dashboard"'})
    job_id = request.args.get("job_id")
    job = _inventory_sync_jobs.get(job_id)
    if not job:
        return jsonify({"error": "unknown job_id"}), 404
    return jsonify(job)


def _run_deny_policy_job(job_id, sku_filter, dry_run):
    job = _inventory_sync_jobs[job_id]
    job["progress"] = {"done": 0, "total": 0}

    def on_progress(done, total):
        job["progress"] = {"done": done, "total": total}

    try:
        results = set_deny_inventory_policy(sku_filter, dry_run, odoo_call=odoo_bg, on_progress=on_progress)
        job["status"] = "done"
        job["results"] = results
    except Exception as e:
        job["status"] = "error"
        job["error"] = str(e)[:1000]
    job["finished_at"] = time.time()


@app.route("/admin/inventory-sync/deny-policy", methods=["GET"])
def admin_deny_policy():
    """One-time setting, not a recurring sync: turns OFF 'Continue selling
    when out of stock' (sets inventory_policy='deny') on every tracked
    Shopify variant that doesn't already have it set. Without this, the
    quantity sync can correctly push 0 and Shopify will still let people
    check out anyway. Same ?skus=/&dry_run=1/job-polling pattern as
    /admin/inventory-sync."""
    if not check_dashboard_auth():
        return Response("Authentication required", 401, {"WWW-Authenticate": 'Basic realm="920D Sync Dashboard"'})
    if not (SHOPIFY_STORE_DOMAIN and SHOPIFY_CLIENT_ID and SHOPIFY_CLIENT_SECRET):
        return jsonify({"error": "Shopify API credentials not configured on this server"}), 500
    sku_filter = None
    if request.args.get("skus"):
        sku_filter = {s.strip() for s in request.args["skus"].split(",") if s.strip()}
    dry_run = request.args.get("dry_run") == "1"

    if sku_filter is not None:
        try:
            results = set_deny_inventory_policy(sku_filter, dry_run)
            return jsonify({"dry_run": dry_run, "count": len(results), "results": results})
        except urllib.error.HTTPError as e:
            return jsonify({"error": f"Shopify API error: {e.code} {e.read().decode()[:500]}"}), 502

    job_id = str(uuid.uuid4())
    _inventory_sync_jobs[job_id] = {"status": "running", "started_at": time.time(), "dry_run": dry_run}
    threading.Thread(target=_run_deny_policy_job, args=(job_id, None, dry_run), daemon=True).start()
    return jsonify({"job_id": job_id, "status": "running",
                     "poll": f"/admin/inventory-sync/status?job_id={job_id}"})


@app.route("/dashboard/products-data", methods=["GET"])
def dashboard_products_data():
    if not check_dashboard_auth():
        return Response("Authentication required", 401, {"WWW-Authenticate": 'Basic realm="920D Sync Dashboard"'})
    if not (SHOPIFY_STORE_DOMAIN and SHOPIFY_CLIENT_ID and SHOPIFY_CLIENT_SECRET):
        return jsonify({"error": "Shopify API credentials not configured on this server"}), 500
    try:
        rows = audit_products()
    except urllib.error.HTTPError as e:
        return jsonify({"error": f"Shopify API error: {e.code} {e.read().decode()[:500]}"}), 502
    return Response(render_products_section(rows), mimetype="text/html")


@app.route("/dashboard/inventory-data", methods=["GET"])
def dashboard_inventory_data():
    """Renders whatever the most recent full-catalog sync produced --
    either the automatic 15-minute run or a manually-triggered full run,
    whichever happened last. Doesn't trigger a new sync itself (that would
    make loading this tab slow and would duplicate the rate-limited push
    the scheduler already does)."""
    if not check_dashboard_auth():
        return Response("Authentication required", 401, {"WWW-Authenticate": 'Basic realm="920D Sync Dashboard"'})
    return Response(render_inventory_section(_latest_inventory_snapshot), mimetype="text/html")


@app.route("/dashboard/history-data", methods=["GET"])
def dashboard_history_data():
    if not check_dashboard_auth():
        return Response("Authentication required", 401, {"WWW-Authenticate": 'Basic realm="920D Sync Dashboard"'})
    return Response(render_history_section(), mimetype="text/html")


@app.route("/dashboard/inventory-detail", methods=["GET"])
def dashboard_inventory_detail():
    if not check_dashboard_auth():
        return Response("Authentication required", 401, {"WWW-Authenticate": 'Basic realm="920D Sync Dashboard"'})
    sku = (request.args.get("sku") or "").strip()
    if not sku:
        return Response("sku is required", 400)
    detail = product_availability_detail(sku)
    return Response(render_inventory_detail(detail), mimetype="text/html")


@app.route("/dashboard/overview-data", methods=["GET"])
def dashboard_overview_data():
    if not check_dashboard_auth():
        return Response("Authentication required", 401, {"WWW-Authenticate": 'Basic realm="920D Sync Dashboard"'})
    try:
        html = render_overview_section()
    except urllib.error.HTTPError as e:
        return jsonify({"error": f"Shopify API error: {e.code} {e.read().decode()[:500]}"}), 502
    return Response(html, mimetype="text/html")


def _b64url_decode(s):
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))


def verify_shopify_id_token(token):
    """Manual HS256 JWT verification (no PyJWT dependency, consistent with
    the rest of this project's minimal-dependency style) of the App
    Bridge session token Shopify signs with our own Client Secret.
    Mirrors Shopify's documented embedded-app verification: signature,
    audience, expiry/not-before, and iss/dest hostname match (proves the
    token was actually issued for a page embedded in OUR shop's admin,
    not replayed from somewhere else)."""
    try:
        header_b64, payload_b64, sig_b64 = token.split(".")
    except ValueError:
        return None
    signing_input = f"{header_b64}.{payload_b64}".encode()
    expected_sig = hmac.new(SHOPIFY_CLIENT_SECRET.encode(), signing_input, hashlib.sha256).digest()
    try:
        actual_sig = _b64url_decode(sig_b64)
        payload = json.loads(_b64url_decode(payload_b64))
    except Exception:
        return None
    if not hmac.compare_digest(expected_sig, actual_sig):
        return None
    now = time.time()
    if payload.get("aud") != SHOPIFY_CLIENT_ID:
        return None
    if payload.get("exp", 0) < now or payload.get("nbf", now) > now:
        return None
    iss_host = urllib.parse.urlparse(payload.get("iss") or "").hostname
    dest_host = urllib.parse.urlparse(payload.get("dest") or "").hostname
    if not iss_host or iss_host != dest_host:
        return None
    return payload


@app.route("/app", methods=["GET"])
def embedded_app():
    """The page Shopify Admin iframes in when you click the app in your
    sidebar. Can't do the usual server-side auth check here -- App Bridge
    itself has to load first before it can mint a session token -- so
    this just serves a thin shell that calls shopify.idToken() client-side
    and fetches the real content from /app/data once it has one."""
    if not SHOPIFY_CLIENT_ID:
        return jsonify({"error": "SHOPIFY_CLIENT_ID not configured on this server"}), 500
    html = f"""<!doctype html><html><head><meta charset="utf-8">
<meta name="shopify-api-key" content="{SHOPIFY_CLIENT_ID}">
<title>920D Sync Status</title>
<script src="https://cdn.shopify.com/shopifycloud/app-bridge.js"></script>
<script src="https://cdn.shopify.com/shopifycloud/polaris.js"></script>
<style>{DASHBOARD_CSS}</style></head><body>
<div class="page-wrap">
<h1>920D Shopify &harr; Odoo Sync Status</h1>
<div class="tabs">
  <button class="tab-btn active" id="tab-overview-btn">Overview</button>
  <button class="tab-btn" id="tab-orders-btn">Orders</button>
  <button class="tab-btn" id="tab-products-btn">Products</button>
  <button class="tab-btn" id="tab-inventory-btn">Inventory</button>
  <button class="tab-btn" id="tab-history-btn">History</button>
</div>
<div id="overview-content">Loading...</div>
<div id="orders-content" style="display:none">Loading...</div>
<div id="products-content" style="display:none">Loading...</div>
<div id="inventory-content" style="display:none">Loading...</div>
<div id="history-content" style="display:none">Loading...</div>
{INVENTORY_DETAIL_MODAL_HTML}
</div>
<script>{FILTER_JS}
window.__dashBase = 'app';
const ODOO_BASE_URL = {json.dumps(ODOO_URL)};
let currentDays = 60;
let productsLoaded = false;
let inventoryLoaded = false;
let historyLoaded = false;
let overviewLoaded = false;
async function getAuthHeaders() {{
  const token = await shopify.idToken();
  return {{ 'Authorization': 'Bearer ' + token }};
}}
async function loadOrders(days) {{
  currentDays = days || currentDays;
  const el = document.getElementById('orders-content');
  el.innerHTML = 'Loading...';
  const resp = await fetch('/app/data?days=' + currentDays, {{ headers: await getAuthHeaders() }});
  if (!resp.ok) {{
    el.innerHTML = '<s-banner tone="critical"><s-paragraph>Failed to load (' + resp.status + '): ' + await resp.text() + '</s-paragraph></s-banner>';
    return;
  }}
  el.innerHTML = backButtonHtml() + await resp.text();
  wireAll(getAuthHeaders, loadOrders);
}}
async function loadProducts() {{
  const el = document.getElementById('products-content');
  el.innerHTML = 'Loading...';
  const resp = await fetch('/app/products-data', {{ headers: await getAuthHeaders() }});
  if (!resp.ok) {{
    el.innerHTML = '<s-banner tone="critical"><s-paragraph>Failed to load (' + resp.status + '): ' + await resp.text() + '</s-paragraph></s-banner>';
    return;
  }}
  el.innerHTML = backButtonHtml() + await resp.text();
  wireProductFilters();
  productsLoaded = true;
}}
async function loadInventory() {{
  const el = document.getElementById('inventory-content');
  el.innerHTML = 'Loading...';
  const resp = await fetch('/app/inventory-data', {{ headers: await getAuthHeaders() }});
  if (!resp.ok) {{
    el.innerHTML = '<s-banner tone="critical"><s-paragraph>Failed to load (' + resp.status + '): ' + await resp.text() + '</s-paragraph></s-banner>';
    return;
  }}
  el.innerHTML = backButtonHtml() + await resp.text();
  wireInventoryFilters();
  inventoryLoaded = true;
}}
async function loadHistory() {{
  const el = document.getElementById('history-content');
  el.innerHTML = 'Loading...';
  const resp = await fetch('/app/history-data', {{ headers: await getAuthHeaders() }});
  if (!resp.ok) {{
    el.innerHTML = '<s-banner tone="critical"><s-paragraph>Failed to load (' + resp.status + '): ' + await resp.text() + '</s-paragraph></s-banner>';
    return;
  }}
  el.innerHTML = backButtonHtml() + await resp.text();
  wireHistoryFilters();
  historyLoaded = true;
}}
async function loadOverview() {{
  const el = document.getElementById('overview-content');
  el.innerHTML = 'Loading...';
  const resp = await fetch('/app/overview-data', {{ headers: await getAuthHeaders() }});
  if (!resp.ok) {{
    el.innerHTML = '<s-banner tone="critical"><s-paragraph>Failed to load (' + resp.status + '): ' + await resp.text() + '</s-paragraph></s-banner>';
    return;
  }}
  el.innerHTML = await resp.text();
  wireOverviewTiles();
  overviewLoaded = true;
}}
function switchTab(tab) {{
  const overviewBtn = document.getElementById('tab-overview-btn');
  const ordersBtn = document.getElementById('tab-orders-btn');
  const productsBtn = document.getElementById('tab-products-btn');
  const inventoryBtn = document.getElementById('tab-inventory-btn');
  const historyBtn = document.getElementById('tab-history-btn');
  document.getElementById('overview-content').style.display = (tab === 'overview') ? '' : 'none';
  document.getElementById('orders-content').style.display = (tab === 'orders') ? '' : 'none';
  document.getElementById('products-content').style.display = (tab === 'products') ? '' : 'none';
  document.getElementById('inventory-content').style.display = (tab === 'inventory') ? '' : 'none';
  document.getElementById('history-content').style.display = (tab === 'history') ? '' : 'none';
  overviewBtn.classList.toggle('active', tab === 'overview');
  ordersBtn.classList.toggle('active', tab === 'orders');
  productsBtn.classList.toggle('active', tab === 'products');
  inventoryBtn.classList.toggle('active', tab === 'inventory');
  historyBtn.classList.toggle('active', tab === 'history');
  if (tab === 'orders') loadOrders();
  if (tab === 'products' && !productsLoaded) loadProducts();
  if (tab === 'inventory' && !inventoryLoaded) loadInventory();
  if (tab === 'history' && !historyLoaded) loadHistory();
}}
document.getElementById('tab-overview-btn').addEventListener('click', function() {{ switchTab('overview'); }});
document.getElementById('tab-orders-btn').addEventListener('click', function() {{ switchTab('orders'); }});
document.getElementById('tab-products-btn').addEventListener('click', function() {{ switchTab('products'); }});
document.getElementById('tab-inventory-btn').addEventListener('click', function() {{ switchTab('inventory'); }});
document.getElementById('tab-history-btn').addEventListener('click', function() {{ switchTab('history'); }});
loadOverview();
</script>
</body></html>"""
    resp = Response(html, mimetype="text/html")
    resp.headers["Content-Security-Policy"] = (
        f"frame-ancestors https://{SHOPIFY_STORE_DOMAIN} https://admin.shopify.com;"
    )
    return resp


def check_session_token_auth():
    auth_header = request.headers.get("Authorization", "")
    token = auth_header[7:] if auth_header.startswith("Bearer ") else ""
    return bool(token and verify_shopify_id_token(token))


@app.route("/app/data", methods=["GET"])
def app_data():
    if not check_session_token_auth():
        return Response("Invalid session token", 401, {"X-Shopify-Retry-Invalid-Session-Request": "1"})
    if not (SHOPIFY_STORE_DOMAIN and SHOPIFY_CLIENT_ID and SHOPIFY_CLIENT_SECRET):
        return jsonify({"error": "Shopify API credentials not configured on this server"}), 500
    days = min(int(request.args.get("days", 60)), 365)
    try:
        rows = audit_sync(days)
    except urllib.error.HTTPError as e:
        return jsonify({"error": f"Shopify API error: {e.code} {e.read().decode()[:500]}"}), 502
    return Response(render_table_section(rows, days), mimetype="text/html")


@app.route("/app/products-data", methods=["GET"])
def app_products_data():
    if not check_session_token_auth():
        return Response("Invalid session token", 401, {"X-Shopify-Retry-Invalid-Session-Request": "1"})
    if not (SHOPIFY_STORE_DOMAIN and SHOPIFY_CLIENT_ID and SHOPIFY_CLIENT_SECRET):
        return jsonify({"error": "Shopify API credentials not configured on this server"}), 500
    try:
        rows = audit_products()
    except urllib.error.HTTPError as e:
        return jsonify({"error": f"Shopify API error: {e.code} {e.read().decode()[:500]}"}), 502
    return Response(render_products_section(rows), mimetype="text/html")


@app.route("/app/inventory-data", methods=["GET"])
def app_inventory_data():
    """Embedded-app equivalent of /dashboard/inventory-data -- same shared
    snapshot, just session-token auth instead of Basic Auth since this is
    what Shopify Admin's iframe can actually send."""
    if not check_session_token_auth():
        return Response("Invalid session token", 401, {"X-Shopify-Retry-Invalid-Session-Request": "1"})
    return Response(render_inventory_section(_latest_inventory_snapshot), mimetype="text/html")


@app.route("/app/history-data", methods=["GET"])
def app_history_data():
    """Embedded-app equivalent of /dashboard/history-data."""
    if not check_session_token_auth():
        return Response("Invalid session token", 401, {"X-Shopify-Retry-Invalid-Session-Request": "1"})
    return Response(render_history_section(), mimetype="text/html")


@app.route("/app/inventory-detail", methods=["GET"])
def app_inventory_detail():
    """Embedded-app equivalent of /dashboard/inventory-detail."""
    if not check_session_token_auth():
        return Response("Invalid session token", 401, {"X-Shopify-Retry-Invalid-Session-Request": "1"})
    sku = (request.args.get("sku") or "").strip()
    if not sku:
        return Response("sku is required", 400)
    detail = product_availability_detail(sku)
    return Response(render_inventory_detail(detail), mimetype="text/html")


@app.route("/app/overview-data", methods=["GET"])
def app_overview_data():
    """Embedded-app equivalent of /dashboard/overview-data."""
    if not check_session_token_auth():
        return Response("Invalid session token", 401, {"X-Shopify-Retry-Invalid-Session-Request": "1"})
    try:
        html = render_overview_section()
    except urllib.error.HTTPError as e:
        return jsonify({"error": f"Shopify API error: {e.code} {e.read().decode()[:500]}"}), 502
    return Response(html, mimetype="text/html")


@app.route("/healthz", methods=["GET"])
def healthz():
    return jsonify({"status": "ok"}), 200


# NOTE: the automatic 15-minute sync does NOT run as an in-process
# background thread -- this service is on Render's free tier, which sleeps
# the whole process after a period of no incoming requests. A thread
# sleeping for 15 minutes never survives long enough to fire; it just
# restarts from zero every time Render spins the dyno back down and up.
# Confirmed on 2026-11-24: schedule-status sat at "never run" indefinitely.
# The actual schedule lives OUTSIDE this process instead: a GitHub Actions
# cron workflow in this repo (.github/workflows/inventory-sync.yml) pings
# /admin/inventory-sync every 15 minutes over HTTP, which has the added
# benefit of keeping the service awake. That request runs through the
# exact same code path as a manual sync (_run_inventory_sync_job), so it
# populates the dashboard's Inventory tab the same way either one does --
# no separate scheduler state to track here.


if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.environ.get("PORT", 5000)))
