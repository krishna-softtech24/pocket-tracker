import os, re, threading, hmac, hashlib, time, csv, io
from datetime import datetime, date, timedelta
from calendar import monthrange
from typing import Literal, Optional
from zoneinfo import ZoneInfo
from fastapi import FastAPI, HTTPException, Request
from fastapi.responses import FileResponse, JSONResponse, Response
from starlette.concurrency import run_in_threadpool
from pydantic import BaseModel
from sqlalchemy import (create_engine, MetaData, Table, Column, Integer, String,
                        Float, DateTime, select, insert, delete, func, text, update)

IST = ZoneInfo(os.getenv("TZ_NAME", "Asia/Kolkata"))
URL = os.getenv("DATABASE_URL", "sqlite:///data.db").replace("postgres://", "postgresql://", 1)
eng = create_engine(URL, pool_pre_ping=True)
lock = threading.Lock()
ALL_SAVINGS = os.getenv("INFLOW_ALL_TO_SAVINGS", "1") == "1"  # 1: all inflow -> Savings; 0: old >80 50% split
md = MetaData()
tx = Table("tx", md,
    Column("id", Integer, primary_key=True), Column("ts", DateTime),
    Column("date", String(10), index=True), Column("time", String(8)),
    Column("type", String(20)), Column("amount", Float),
    Column("category", String(60)), Column("remarks", String(200)),
    Column("eligible", Integer))
kv = Table("kv", md, Column("k", String(30), primary_key=True), Column("v", String(30)))
mon = Table("mon", md, Column("month", String(7), primary_key=True),
    Column("inflow", Float), Column("expense", Float), Column("locked", Float))
chg = Table("chg", md, Column("date", String(10), primary_key=True), Column("amt", Float))  # overspend charged to buffer per settled day
ocn = Table("ocn", md, Column("id", Integer, primary_key=True), Column("parent", Integer),
    Column("name", String(60)), Column("active", Integer))  # parent 0 = category, else subcategory
oci = Table("oci", md, Column("id", Integer, primary_key=True), Column("sub", Integer), Column("name", String(80)),
    Column("amount", Float), Column("status", String(10)), Column("active", Integer), Column("mode", String(8)),
    Column("day", Integer), Column("days", Integer), Column("due", String(10)), Column("last_auto", String(7)),
    Column("r_at", DateTime), Column("p_at", DateTime), Column("tx_id", Integer),
    Column("deleted", Integer), Column("del_at", String(10)))
usr = Table("usr", md, Column("id", Integer, primary_key=True), Column("name", String(30), unique=True),
    Column("pw", String(200)), Column("status", String(10)), Column("role", String(8)),
    Column("created", DateTime), Column("last_login", DateTime), Column("last_seen", DateTime))
acl = Table("acl", md, Column("id", Integer, primary_key=True), Column("ts", DateTime), Column("uname", String(40)),
    Column("event", String(20)), Column("ip", String(45)), Column("ua", String(150)), Column("note", String(100)))
md.create_all(eng)
if eng.dialect.name == "postgresql":  # widen old VARCHAR(8) type column (idempotent)
    with eng.begin() as _c: _c.execute(text("ALTER TABLE tx ALTER COLUMN type TYPE VARCHAR(20)"))

DEF = dict(target=100, buffer_start=20, buffer_cap=40, enforce_lock=0,
           spendable=0, savings=0, fd=0, locked_out=0, total_in=0, total_out=0, buffer=20, carry=0, topup_armed=1, oc=0, auto_viewer=0)
DATES = ("last_day", "week_start")

def today(): return datetime.now(IST).date()

def load(c):
    s = dict(DEF); s.update({r.k: r.v for r in c.execute(select(kv))})
    for k in s:
        if k not in DATES: s[k] = float(s[k])
    return s

def save(c, s):
    c.execute(delete(kv))
    c.execute(insert(kv), [{"k": k, "v": str(v)} for k, v in s.items()])

def spent(c, d):
    return c.execute(select(func.coalesce(func.sum(tx.c.amount), 0)).where(
        tx.c.date == d.isoformat(), tx.c.type == "expense")).scalar()

def win(c, d, typ):
    """Sum of tx type in the rolling 7 days ending on d (today + 6 earlier days; the 8th day drops out)."""
    return c.execute(select(func.coalesce(func.sum(tx.c.amount), 0)).where(
        tx.c.type == typ, tx.c.date >= (d - timedelta(6)).isoformat(), tx.c.date <= d.isoformat())).scalar()

def unabsorbed(c, t, in7, ex7):
    """7-day deficit not yet paid by buffer charges of past days (those are already deducted from the buffer)."""
    paid = c.execute(select(func.coalesce(func.sum(chg.c.amt), 0)).where(
        chg.c.date >= (t - timedelta(6)).isoformat(), chg.c.date < t.isoformat())).scalar()
    return max(0, ex7 - in7 - paid)

def limit_on(c, d, s):
    """Daily limit = (7-day balance left before that day's spending) / 7 - carry; 0 when balance is negative."""
    i7, e7, sp = win(c, d, "inflow"), win(c, d, "expense"), spent(c, d)
    return max(0, i7 - (e7 - sp)) / 7 - s["carry"]

def topup(c, s):
    """Rs20 buffer add-on once per dip: fires when 7-day balance left < 20; re-arms at >= 20 or new week."""
    t = today()
    if win(c, t, "inflow") - win(c, t, "expense") < 20:
        if s["topup_armed"]: s["buffer"] += 20; s["topup_armed"] = 0
    else: s["topup_armed"] = 1

def sync(c):
    """Roll over days/weeks, then auto-purge >40 days. Totals live in kv so purge never changes balances."""
    s, t = load(c), today()
    if "last_day" not in s: s["last_day"] = s["week_start"] = t.isoformat()
    d, ws = date.fromisoformat(s["last_day"]), date.fromisoformat(s["week_start"])
    while d <= t:
        if (d - ws).days >= 7:                       # new week: leftover carries; >cap goes to savings
            nb = s["buffer_start"] + s["buffer"]
            if nb > s["buffer_cap"]: s["savings"] += nb - s["buffer_cap"]; nb = s["buffer_cap"]
            s["buffer"], ws, s["topup_armed"] = nb, ws + timedelta(7), 1
        if d < t:                                    # settle finished day
            diff = limit_on(c, d, s) - spent(c, d)
            if diff >= 0: s["buffer"] += diff; s["carry"] = 0
            else:
                cov = min(s["buffer"], -diff)
                s["buffer"] -= cov; s["carry"] = -diff - cov
                c.execute(delete(chg).where(chg.c.date == d.isoformat())); c.execute(insert(chg).values(date=d.isoformat(), amt=cov))
        d += timedelta(1)
    topup(c, s)
    oc_auto(c, s, t, nnow())
    s["last_day"], s["week_start"] = t.isoformat(), ws.isoformat()
    c.execute(delete(tx).where(tx.c.date < (t - timedelta(60)).isoformat()))
    c.execute(delete(oci).where(oci.c.deleted == 1, oci.c.del_at < (t - timedelta(60)).isoformat()))
    c.execute(delete(acl).where(acl.c.ts < nnow() - timedelta(60)))
    save(c, s); return s

COLS = dict(inflow="inflow", expense="expense", locked_expense="locked")

def bump(c, month, col, amt):
    """Calendar-month totals live in their own table, so the 60-day purge never changes them."""
    row = c.execute(select(mon).where(mon.c.month == month)).mappings().first()
    if row: c.execute(update(mon).where(mon.c.month == month).values({col: (row[col] or 0) + amt}))
    else:
        v = dict(month=month, inflow=0, expense=0, locked=0); v[col] = amt
        c.execute(insert(mon).values(**v))

def backfill(c):  # one-time: fill monthly totals from history still stored
    if c.execute(select(func.count()).select_from(mon)).scalar(): return
    for x in c.execute(select(tx.c.date, tx.c.type, tx.c.amount)):
        if x.type in COLS: bump(c, x.date[:7], COLS[x.type], x.amount)

def dash(c, s):
    t = today(); in7, ex7 = win(c, t, "inflow"), win(c, t, "expense")
    sp = spent(c, t); eff = limit_on(c, t, s); rem = eff - sp
    over = max(0, -rem); un = unabsorbed(c, t, in7, ex7); cov = min(s["buffer"], max(over, un)); need = 1.5 * s["target"]
    r = lambda x: round(x, 2)
    rows = c.execute(select(tx).order_by(tx.c.ts.desc(), tx.c.id.desc())).mappings().all()
    return dict(
        spendable=r(s["spendable"]), savings=r(s["savings"]), total_in=r(s["total_in"]),
        total_out=r(s["total_out"]), daily_limit=r(eff), spent_today=r(sp), remaining=r(rem),
        overspent=over > 0, buffer=r(s["buffer"] - cov), uncovered=r(max(0, over - cov)), absorbed=r(min(s["buffer"], un)),
        target=s["target"], savings_needed=r(need), eligible=s["savings"] + s["fd"] >= need, fd=r(s["fd"]), locked_out=r(s["locked_out"]), savings_total=r(s["savings"] + s["fd"]),
        inflow7=r(in7), left7=r(in7 - ex7 if in7 >= ex7 else -max(0, un - s["buffer"])), win_from=(t - timedelta(6)).isoformat(), enforce_lock=bool(s["enforce_lock"]),
        months=[{"month": x["month"], "inflow": r(x["inflow"] or 0), "expense": r(x["expense"] or 0), "locked": r(x["locked"] or 0)}
                for x in c.execute(select(mon).order_by(mon.c.month.desc())).mappings().all()],
        tx=[{k: r_[k] for k in ("id", "date", "time", "type", "amount", "category", "remarks", "eligible")} for r_ in rows])

class Tx(BaseModel):
    type: Literal["inflow", "expense", "locked_expense", "opening"]
    pot: Literal["savings", "spendable", "fd"] = "savings"  # used only by opening
    amount: float
    category: str = ""
    remarks: str = ""

class Settings(BaseModel):
    target: Optional[float] = None
    enforce_lock: Optional[bool] = None

app = FastAPI()

PIN = os.getenv("APP_PIN", "")
ADMIN = (os.getenv("ADMIN_USER") or "admin").strip().lower()
ADMIN_PW = os.getenv("ADMIN_PASSWORD") or PIN  # empty = accounts off (open app)
KEY = hashlib.sha256((os.getenv("SECRET_KEY") or URL).encode()).digest()
fails, signups = {}, {}

def hpw(pw, salt=None):
    salt = salt or os.urandom(16).hex()
    return salt + "$" + hashlib.pbkdf2_hmac("sha256", pw.encode(), bytes.fromhex(salt), 200_000).hex()

def vpw(pw, stored):
    salt, _, h = stored.partition("$")
    try: calc = hashlib.pbkdf2_hmac("sha256", pw.encode(), bytes.fromhex(salt), 200_000).hex()
    except ValueError: return False
    return hmac.compare_digest(calc.encode(), h.encode())

DUMMY = hpw("x")  # keeps login timing similar for unknown usernames

def sig(uid, exp, pw): return hmac.new(KEY, f'{uid}.{exp}.{pw[:16]}'.encode(), hashlib.sha256).hexdigest()

def mk_token(u): exp = int(time.time()) + 30 * 86400; return f'{u["id"]}.{exp}.{sig(u["id"], exp, u["pw"])}'

def read_user(tok):  # valid signature + account still approved (so Revoke is instant)
    try:
        uid, exp, sg = tok.split("."); uid, exp = int(uid), int(exp)
    except ValueError: return None
    if exp < time.time(): return None
    with eng.begin() as c:
        u = c.execute(select(usr).where(usr.c.id == uid)).mappings().first()
        if not u or u["status"] != "approved": return None
        if not hmac.compare_digest(sg.encode(), sig(uid, exp, u["pw"]).encode()): return None
        now = nnow()
        if not u["last_seen"] or now - u["last_seen"] > timedelta(seconds=60):
            c.execute(update(usr).where(usr.c.id == uid).values(last_seen=now))
        return dict(id=u["id"], name=u["name"], role=u["role"])

def ensure_admin():
    if not ADMIN_PW: return
    with eng.begin() as c:
        u = c.execute(select(usr).where(usr.c.name == ADMIN)).mappings().first()
        if not u: c.execute(insert(usr).values(name=ADMIN, pw=hpw(ADMIN_PW), status="approved", role="admin", created=nnow()))
        elif not vpw(ADMIN_PW, u["pw"]) or u["role"] != "admin" or u["status"] != "approved":
            c.execute(update(usr).where(usr.c.id == u["id"]).values(pw=hpw(ADMIN_PW), status="approved", role="admin"))

def ip_of(req): return (req.headers.get("x-forwarded-for") or (req.client.host if req.client else "")).split(",")[0].strip()[:45]

def alog(c, who, ev, req, note=""):
    c.execute(insert(acl).values(ts=nnow(), uname=who[:40], event=ev, ip=ip_of(req),
        ua=(req.headers.get("user-agent") or "")[:150], note=note[:100]))

WRITE_OK = ("admin", "editor")  # anything else (viewer, old "member") is read-only
ADMIN_ONLY = ("/api/settings", "/api/reset", "/api/reset_buffer")

def admin_ok(u, tok):  # admin re-entered the password within the last 10 minutes
    try:
        uid, exp, sg = tok.split("."); uid, exp = int(uid), int(exp)
    except ValueError: return False
    if u["role"] != "admin" or uid != u["id"] or exp < time.time(): return False
    with eng.begin() as c: row = c.execute(select(usr.c.pw).where(usr.c.id == uid)).first()
    return bool(row) and hmac.compare_digest(sg.encode(), sig(uid, exp, "A" + row[0]).encode())

@app.middleware("http")
async def gate(req: Request, call_next):
    p = req.url.path
    if ADMIN_PW and p.startswith("/api/") and p not in ("/api/login", "/api/signup"):
        u = await run_in_threadpool(read_user, req.cookies.get("pt", ""))  # role comes from the database, never from the browser
        if not u: return JSONResponse({"detail": "Login required"}, 401)
        if req.method != "GET" and p != "/api/logout" and u["role"] not in WRITE_OK:
            return JSONResponse({"detail": "Viewer access is read-only"}, 403)
        if p in ADMIN_ONLY or (p.startswith("/api/admin/") and p != "/api/admin/unlock"):
            if u["role"] != "admin": return JSONResponse({"detail": "Admin only"}, 403)
            if not await run_in_threadpool(admin_ok, u, req.cookies.get("pa", "")):
                return JSONResponse({"detail": "Admin unlock required"}, 403)
        req.state.user = u
    return await call_next(req)

class Cred(BaseModel):
    name: str
    password: str

@app.post("/api/signup")
def signup(p: Cred, req: Request):
    if not ADMIN_PW: raise HTTPException(400, "Accounts are not enabled")
    name = p.name.strip().lower()
    if not re.fullmatch(r"[a-z0-9_.]{3,30}", name): raise HTTPException(400, "Username: 3-30 letters, numbers, _ or .")
    if len(p.password) < 6: raise HTTPException(400, "Password must be at least 6 characters")
    ip = ip_of(req); n, t0 = signups.get(ip, (0, time.time()))
    if time.time() - t0 > 3600: n, t0 = 0, time.time()
    if n >= 5: raise HTTPException(429, "Too many requests. Try later")
    signups[ip] = (n + 1, t0)
    with eng.begin() as c:
        if c.execute(select(usr.c.id).where(usr.c.name == name)).first(): raise HTTPException(400, "Username taken")
        auto = load(c)["auto_viewer"] > 0  # admin switch: new sign-ups get view-only access straight away
        c.execute(insert(usr).values(name=name, pw=hpw(p.password), status="approved" if auto else "pending", role="viewer", created=nnow()))
        alog(c, name, "signup", req, "auto viewer" if auto else "")
    return {"ok": True, "detail": "Account created. You can log in now (view only)." if auto else "Request sent. Wait for the admin to approve it."}

@app.post("/api/login")
def login(p: Cred, req: Request):
    ip = ip_of(req); n, t0 = fails.get(ip, (0, time.time()))
    if time.time() - t0 > 900: n, t0 = 0, time.time()
    if n >= 5: raise HTTPException(429, "Too many attempts. Try again in 15 minutes")
    name, err, tok = p.name.strip().lower(), None, None
    with eng.begin() as c:
        u = c.execute(select(usr).where(usr.c.name == name)).mappings().first()
        ok = vpw(p.password, u["pw"] if u else DUMMY) and u is not None
        if not ok: err = (401, "Wrong username or password"); alog(c, name, "login_fail", req)
        elif u["status"] != "approved":
            err = (403, "Waiting for admin approval" if u["status"] == "pending" else "Access revoked by admin"); alog(c, name, "login_blocked", req, u["status"])
        else:
            c.execute(update(usr).where(usr.c.id == u["id"]).values(last_login=nnow(), last_seen=nnow()))
            alog(c, name, "login", req); tok = mk_token(u)
    if err:
        if err[0] == 401: fails[ip] = (n + 1, t0)
        raise HTTPException(*err)
    fails.pop(ip, None)
    r = JSONResponse({"ok": True})
    r.set_cookie("pt", tok, max_age=30 * 86400, httponly=True, samesite="lax", secure=req.headers.get("x-forwarded-proto") == "https")
    return r

@app.post("/api/logout")
def logout(req: Request):
    u = getattr(req.state, "user", None)
    if u:
        with eng.begin() as c: alog(c, u["name"], "logout", req)
    r = JSONResponse({"ok": True}); r.delete_cookie("pt"); r.delete_cookie("pa"); return r

@app.get("/api/me")
def me(req: Request):
    u = getattr(req.state, "user", None)
    return dict(name=u["name"], role=u["role"]) if u else dict(name="", role="none")

def need_admin(req):
    u = getattr(req.state, "user", None)
    if not u or u["role"] != "admin": raise HTTPException(403, "Admin only")
    return u

class Pw(BaseModel):
    password: str

@app.post("/api/admin/unlock")
def adm_unlock(p: Pw, req: Request):
    u = need_admin(req); ip = "adm" + ip_of(req); n, t0 = fails.get(ip, (0, time.time()))
    if time.time() - t0 > 900: n, t0 = 0, time.time()
    if n >= 5: raise HTTPException(429, "Too many attempts. Try again in 15 minutes")
    with eng.begin() as c:
        row = c.execute(select(usr.c.pw).where(usr.c.id == u["id"])).first()
        ok = bool(row) and vpw(p.password, row[0])
        alog(c, u["name"], "admin_unlock" if ok else "admin_unlock_fail", req)
    if not ok: fails[ip] = (n + 1, t0); raise HTTPException(403, "Wrong admin password")
    fails.pop(ip, None); exp = int(time.time()) + 600
    r = JSONResponse({"ok": True})
    r.set_cookie("pa", f'{u["id"]}.{exp}.{sig(u["id"], exp, "A" + row[0])}', max_age=600, httponly=True,
                 samesite="lax", secure=req.headers.get("x-forwarded-proto") == "https")
    return r

class Flag(BaseModel):
    on: bool

@app.get("/api/admin/auto_viewer")
def adm_auto_get(req: Request):
    need_admin(req)
    with eng.begin() as c: return {"on": load(c)["auto_viewer"] > 0}

@app.post("/api/admin/auto_viewer")
def adm_auto_set(p: Flag, req: Request):
    me_ = need_admin(req)
    with lock, eng.begin() as c:
        s = sync(c); s["auto_viewer"] = 1.0 if p.on else 0.0; save(c, s)
        alog(c, me_["name"], "auto_viewer", req, "on" if p.on else "off")
    return {"on": p.on}

@app.get("/api/admin/users")
def adm_users(req: Request):
    need_admin(req); f = lambda v: str(v)[:16] if v else ""
    with eng.begin() as c:
        return [dict(id=u["id"], name=u["name"], status=u["status"], role=u["role"], created=f(u["created"]),
                     last_login=f(u["last_login"]), last_seen=f(u["last_seen"]))
                for u in c.execute(select(usr).order_by(usr.c.id)).mappings().all()]

@app.get("/api/admin/log")
def adm_log(req: Request):
    need_admin(req)
    with eng.begin() as c:
        return [dict(ts=str(x["ts"])[:16], uname=x["uname"], event=x["event"], ip=x["ip"], ua=x["ua"], note=x["note"])
                for x in c.execute(select(acl).order_by(acl.c.id.desc()).limit(100)).mappings().all()]

class RoleBody(BaseModel):
    role: Literal["viewer", "editor"] = "viewer"

@app.post("/api/admin/users/{uid}/{act}")
def adm_act(uid: int, act: str, req: Request, p: Optional[RoleBody] = None):
    me_ = need_admin(req); role = p.role if p else "viewer"
    if act not in ("approve", "revoke", "role"): raise HTTPException(404, "Unknown action")
    with eng.begin() as c:
        u = c.execute(select(usr).where(usr.c.id == uid)).mappings().first()
        if not u: raise HTTPException(404, "User not found")
        if u["role"] == "admin": raise HTTPException(400, "Admin account can't be changed here")
        v = dict(status="revoked") if act == "revoke" else dict(role=role) if act == "role" else dict(status="approved", role=role)
        c.execute(update(usr).where(usr.c.id == uid).values(**v))
        alog(c, me_["name"], act, req, u["name"] + (" -> " + role if act != "revoke" else ""))
    return adm_users(req)

def safe(v):  # stop spreadsheet formula injection
    v = "" if v is None else str(v)
    return "'" + v if v and v[0] in "=+-@" else v

@app.get("/api/export.csv")
def export(kind: str = "tx"):
    out = io.StringIO(); w = csv.writer(out)
    with eng.begin() as c:
        if kind == "monthly":
            w.writerow(["month", "inflow", "expenses", "locked_expenses"])
            for x in c.execute(select(mon).order_by(mon.c.month)): w.writerow([x.month, x.inflow, x.expense, x.locked])
        else:
            w.writerow(["date", "time", "type", "amount", "category", "remarks"])
            for x in c.execute(select(tx).order_by(tx.c.ts, tx.c.id)):
                w.writerow([x.date, x.time, x.type, x.amount, safe(x.category), safe(x.remarks)])
    return Response("\ufeff" + out.getvalue(), media_type="text/csv; charset=utf-8",
                    headers={"Content-Disposition": f'attachment; filename="pocket-{kind}.csv"'})

@app.on_event("startup")
def boot():
    ensure_admin()
    with lock, eng.begin() as c: backfill(c); sync(c)

@app.get("/api/state")
def state():
    with lock, eng.begin() as c: return dash(c, sync(c))

@app.post("/api/tx")
def add(t: Tx):
    if t.amount <= 0: raise HTTPException(400, "Amount must be > 0")
    with lock, eng.begin() as c:
        s = sync(c); now = datetime.now(IST); elig = int(s["savings"] + s["fd"] >= 1.5 * s["target"])
        if t.type == "inflow":
            sv = t.amount if ALL_SAVINGS else (t.amount / 2 if t.amount > 80 else 0)
            s["savings"] += sv; s["spendable"] += t.amount - sv; s["total_in"] += t.amount
        elif t.type == "opening":  # starting balance: not inflow, not in totals/7-day/monthly figures
            s[t.pot] += t.amount
        elif t.type == "locked_expense":  # big/long-term spend: not in daily/weekly/Total Outflow
            if t.amount > s["fd"]: raise HTTPException(400, "Insufficient Locked Savings")
            s["fd"] -= t.amount; s["locked_out"] += t.amount
        else:
            if s["enforce_lock"] and not elig: raise HTTPException(403, "Expenses locked: savings below 1.5 x target")
            if t.amount > s["spendable"]: raise HTTPException(400, "Insufficient spendable balance")
            s["spendable"] -= t.amount; s["total_out"] += t.amount
        ts, dt, tm = now.replace(tzinfo=None), now.date().isoformat(), now.strftime("%H:%M:%S")
        cat = t.category[:60]
        if t.type == "opening":  # place the starting balance at the very beginning of history
            dt = c.execute(select(func.min(tx.c.date))).scalar() or dt
            ts, tm, cat = datetime.fromisoformat(dt), "00:00:00", "Opening: " + t.pot
        c.execute(insert(tx).values(ts=ts, date=dt, time=tm, type=t.type, amount=t.amount,
            category=cat, remarks=t.remarks[:200], eligible=elig))
        if t.type in COLS: bump(c, now.strftime("%Y-%m"), COLS[t.type], t.amount)
        topup(c, s)
        save(c, s); return dash(c, s)

POTS = Literal["savings", "fd", "spendable", "buffer"]
NAMES = dict(savings="Savings", fd="Locked Savings", spendable="Expenses", buffer="Weekly Buffer")

class Mv(BaseModel):
    src: POTS
    dst: POTS
    amount: float
    remarks: str = ""

@app.post("/api/move")
def move(p: Mv):
    """Internal transfer (Savings is the hub): not an expense, no split, no total change."""
    if p.amount <= 0: raise HTTPException(400, "Amount must be > 0")
    if p.src == p.dst or "savings" not in (p.src, p.dst): raise HTTPException(400, "One side must be Savings")
    with lock, eng.begin() as c:
        s = sync(c); now = datetime.now(IST)
        have = dash(c, s)["buffer"] if p.src == "buffer" else s[p.src]
        if p.amount > have + 1e-9: raise HTTPException(400, f"Insufficient {NAMES[p.src]}")
        s[p.src] -= p.amount; s[p.dst] += p.amount
        c.execute(insert(tx).values(ts=now.replace(tzinfo=None), date=now.date().isoformat(),
            time=now.strftime("%H:%M:%S"), type="transfer", amount=p.amount,
            category=f"{NAMES[p.src]} -> {NAMES[p.dst]}", remarks=p.remarks[:200],
            eligible=int(s["savings"] + s["fd"] >= 1.5 * s["target"])))
        save(c, s); return dash(c, s)

@app.delete("/api/tx/{tid}")
def delete_tx(tid: int):
    """Delete one entry and undo its effect on balances/totals (buffer settlement of past days is not recomputed)."""
    with lock, eng.begin() as c:
        s = sync(c)
        x = c.execute(select(tx).where(tx.c.id == tid)).mappings().first()
        if not x: raise HTTPException(404, "Entry not found")
        a, ty = x["amount"], x["type"]
        if ty == "inflow":
            sv = a if ALL_SAVINGS else (a / 2 if a > 80 else 0)
            s["savings"] -= sv; s["spendable"] -= a - sv; s["total_in"] -= a
        elif ty == "expense": s["spendable"] += a; s["total_out"] -= a
        elif ty == "locked_expense": s["fd"] += a; s["locked_out"] -= a
        elif ty == "opening":
            pot = (x["category"] or "").replace("Opening: ", "")
            s[pot if pot in ("savings", "spendable", "fd") else "savings"] -= a
        elif ty == "transfer":
            names = {v: k for k, v in NAMES.items()}
            src, _, dst = (x["category"] or "").partition(" -> ")
            if src not in names or dst not in names: raise HTTPException(400, "Cannot undo this transfer")
            s[names[dst]] -= a; s[names[src]] += a
        else: raise HTTPException(400, "Managed entry: use Move money or Objective Expense to correct it")
        if ty in COLS: bump(c, x["date"][:7], COLS[ty], -a)
        c.execute(delete(tx).where(tx.c.id == tid))
        topup(c, s); save(c, s); return dash(c, s)

@app.post("/api/reset_buffer")
def reset_buffer():
    """Buffer back to its starting amount (extra -> Savings), clear carry-over, restart week today. History kept."""
    with lock, eng.begin() as c:
        s = sync(c); now = datetime.now(IST); extra = max(0, s["buffer"] - s["buffer_start"])
        s["buffer"], s["carry"], s["topup_armed"] = s["buffer_start"], 0, 0
        s["savings"] += extra; s["week_start"] = today().isoformat()
        if extra: c.execute(insert(tx).values(ts=now.replace(tzinfo=None), date=now.date().isoformat(),
            time=now.strftime("%H:%M:%S"), type="transfer", amount=extra, category="Weekly Buffer -> Savings",
            remarks="Buffer reset", eligible=int(s["savings"] + s["fd"] >= 1.5 * s["target"])))
        save(c, s); return dash(c, s)

class Reset(BaseModel):
    confirm: str

@app.post("/api/reset")
def reset(p: Reset):
    """Wipe history + balances, start fresh today (keeps Target and lock setting)."""
    if p.confirm != "RESET": raise HTTPException(400, "Type RESET to confirm")
    with lock, eng.begin() as c:
        old = load(c)
        c.execute(delete(tx)); c.execute(delete(mon)); c.execute(delete(chg)); c.execute(delete(kv))
        c.execute(update(oci).values(status="pending", r_at=None, p_at=None, tx_id=None, last_auto=""))
        s = dict(DEF); s["target"], s["enforce_lock"], s["topup_armed"] = old["target"], old["enforce_lock"], 0
        s["last_day"] = s["week_start"] = today().isoformat()
        save(c, s); return dash(c, s)

# ---------------- Objective Expense ----------------
STAT = dict(pending="❗", reserved="🔵", paid="🟢")
H24 = timedelta(hours=24)

def nnow(): return datetime.now(IST).replace(tzinfo=None)
def nodes(c): return {n["id"]: n for n in c.execute(select(ocn).order_by(ocn.c.id)).mappings().all()}
def upd(c, iid, **v): c.execute(update(oci).where(oci.c.id == iid).values(**v))

def chain(nm, nid):  # node -> its ancestors up to the top category
    out = []
    while nid and nid in nm and len(out) < 50:
        out.append(nm[nid]); nid = nm[nid]["parent"]
    return out

def eff(nm, it):  # usable only if the item and every node above it are active
    ch = chain(nm, it["sub"])
    return bool(it["active"] and ch and all(n["active"] for n in ch))

def node_path(nm, sid): return " > ".join(n["name"] for n in reversed(chain(nm, sid))) or "?"

def armed_ym(t, day):  # this month's key once the monthly date has arrived, else ""
    return t.strftime("%Y-%m") if t.day >= min(day, monthrange(t.year, t.month)[1]) else ""

def nxt_monthly(day, t):
    d = date(t.year, t.month, min(day, monthrange(t.year, t.month)[1]))
    if d < t:
        y, mo = t.year + (t.month == 12), t.month % 12 + 1
        d = date(y, mo, min(day, monthrange(y, mo)[1]))
    return d

def oc_log(c, ty, amt, path, name, now):
    r = c.execute(insert(tx).values(ts=now, date=now.date().isoformat(), time=now.strftime("%H:%M:%S"),
        type=ty, amount=amt, category=path[:60], remarks=name[:200], eligible=1))
    return r.inserted_primary_key[0]

def reserve(c, s, nm, it, now, auto=False):  # Locked Savings -> Objective pool
    if s["fd"] + 1e-9 < it["amount"]: return False
    s["fd"] -= it["amount"]; s["oc"] += it["amount"]
    upd(c, it["id"], status="reserved", r_at=now)
    oc_log(c, "obj_reserve", it["amount"], node_path(nm, it["sub"]), it["name"] + (" (auto)" if auto else ""), now)
    return True

def unreserve(c, s, nm, it, now):  # Objective pool -> Locked Savings
    s["oc"] -= it["amount"]; s["fd"] += it["amount"]
    upd(c, it["id"], status="pending", r_at=None)
    oc_log(c, "obj_unreserve", it["amount"], node_path(nm, it["sub"]), it["name"], now)

def pay(c, s, nm, it, now):  # pays from the pool; statement entry; not in daily/7-day figures
    s["oc"] -= it["amount"]; s["locked_out"] += it["amount"]
    tid = oc_log(c, "obj_paid", it["amount"], node_path(nm, it["sub"]), it["name"], now)
    upd(c, it["id"], status="paid", p_at=now, tx_id=tid)
    bump(c, now.strftime("%Y-%m"), "locked", it["amount"])

def unpay(c, s, it):
    s["oc"] += it["amount"]; s["locked_out"] -= it["amount"]
    if it["tx_id"]: c.execute(update(tx).where(tx.c.id == it["tx_id"]).values(type="obj_undone"))
    bump(c, it["p_at"].strftime("%Y-%m"), "locked", -it["amount"])
    upd(c, it["id"], status="reserved", p_at=None, tx_id=None)

def oc_auto(c, s, t, now):  # monthly items: auto-Reserve on/after the date if Locked Savings is enough
    nm = nodes(c)
    for it in c.execute(select(oci).where(oci.c.deleted == 0, oci.c.mode == "monthly",
                        oci.c.status == "pending", oci.c.active == 1)).mappings().all():
        ym = armed_ym(t, it["day"])
        if not ym or it["last_auto"] == ym or not eff(nm, it): continue
        reserve(c, s, nm, it, now, True)  # insufficient -> stays pending for a manual R
        upd(c, it["id"], last_auto=ym)

def item_view(it, nm, now, t):
    st, e = it["status"], eff(nm, it)
    done = st == "paid" and now - it["p_at"] >= H24
    r_undo = st == "reserved" and now - it["r_at"] < H24
    d = nxt_monthly(it["day"], t) if it["mode"] == "monthly" else (date.fromisoformat(it["due"]) if it["due"] else None)
    return dict(id=it["id"], sub=it["sub"], name=it["name"], amount=it["amount"], st=st,
        icon="✅" if done else STAT[st],
        r="hide" if st == "paid" or (st == "reserved" and not r_undo) else ("on" if e else "off"),
        p="hide" if done else ("off" if st == "pending" or not e else "on"),
        active=bool(it["active"]), eff=e, mode=it["mode"], day=it["day"], days=it["days"],
        due=d.isoformat() if d else "", left=(d - t).days if d else None)

def oc_tree(c, s):
    t, now, nm = today(), nnow(), nodes(c)
    items = c.execute(select(oci).where(oci.c.deleted == 0).order_by(oci.c.id)).mappings().all()
    views = [item_view(i, nm, now, t) for i in items]
    active = sum(v["amount"] for v in views if v["st"] == "reserved" and v["eff"])
    def build(pid):
        return [dict(id=i, name=n["name"], active=bool(n["active"]), items=[v for v in views if v["sub"] == i], kids=build(i))
                for i, n in nm.items() if n["parent"] == pid]
    return dict(pool=round(s["oc"], 2), active=round(active, 2), tree=build(0))

def pack(c, s):
    save(c, s); return {"oc": oc_tree(c, s), "state": dash(c, s)}

@app.get("/api/oc")
def oc_get():
    with lock, eng.begin() as c: return pack(c, sync(c))

class Node(BaseModel):
    parent: int = 0
    name: str

@app.post("/api/oc/node")
def oc_node(p: Node):
    name = p.name.strip()[:60]
    if not name: raise HTTPException(400, "Name required")
    with lock, eng.begin() as c:
        s = sync(c); nm = nodes(c)
        if p.parent and p.parent not in nm: raise HTTPException(400, "Pick a parent")
        c.execute(insert(ocn).values(parent=p.parent, name=name, active=1))
        return pack(c, s)

@app.post("/api/oc/node/{nid}/toggle")
def oc_node_toggle(nid: int):
    with lock, eng.begin() as c:
        s = sync(c); n = nodes(c).get(nid)
        if not n: raise HTTPException(404, "Not found")
        c.execute(update(ocn).where(ocn.c.id == nid).values(active=0 if n["active"] else 1))
        return pack(c, s)

@app.delete("/api/oc/node/{nid}")
def oc_node_del(nid: int):
    with lock, eng.begin() as c:
        s = sync(c); nm = nodes(c); now, t = nnow(), today()
        if nid not in nm: raise HTTPException(404, "Not found")
        ids = [nid]
        for i in ids: ids += [k for k, n in nm.items() if n["parent"] == i and k not in ids]  # all descendants
        for it in c.execute(select(oci).where(oci.c.sub.in_(ids), oci.c.deleted == 0)).mappings().all():
            if it["status"] == "reserved": unreserve(c, s, nm, it, now)
            upd(c, it["id"], deleted=1, del_at=t.isoformat())
        c.execute(delete(ocn).where(ocn.c.id.in_(ids)))
        return pack(c, s)

class NewItem(BaseModel):
    sub: int
    name: str
    amount: float
    mode: Literal["date", "monthly", "days"] = "date"
    day: int = 1
    days: int = 0
    due: str = ""

@app.post("/api/oc/item")
def oc_item(p: NewItem):
    name = p.name.strip()[:80]
    if not name or p.amount <= 0: raise HTTPException(400, "Name and amount > 0 required")
    with lock, eng.begin() as c:
        s = sync(c); nm = nodes(c); t = today(); due, last = "", ""
        if p.sub not in nm: raise HTTPException(400, "Pick a category")
        if p.mode == "date":
            try: due = date.fromisoformat(p.due).isoformat()
            except ValueError: raise HTTPException(400, "Pick a due date")
        elif p.mode == "days":
            if p.days < 1: raise HTTPException(400, "Days must be 1 or more")
            due = (t + timedelta(p.days)).isoformat()
        else:
            if not 1 <= p.day <= 31: raise HTTPException(400, "Day must be 1-31")
            last = armed_ym(t, p.day)  # date already passed this month -> first auto-reserve is next month
        c.execute(insert(oci).values(sub=p.sub, name=name, amount=p.amount, status="pending", active=1, mode=p.mode,
            day=p.day, days=p.days, due=due, last_auto=last, deleted=0))
        return pack(c, s)

class Act(BaseModel):
    sub: int = 0

@app.post("/api/oc/item/{iid}/{act}")
def oc_act(iid: int, act: str, p: Optional[Act] = None):
    with lock, eng.begin() as c:
        s = sync(c); nm = nodes(c); now, t = nnow(), today()
        it = c.execute(select(oci).where(oci.c.id == iid, oci.c.deleted == 0)).mappings().first()
        if not it: raise HTTPException(404, "Item not found")
        st, e = it["status"], eff(nm, it)
        done = st == "paid" and now - it["p_at"] >= H24
        if act == "r":
            if not e: raise HTTPException(400, "Item is inactive")
            if st == "pending":
                if not reserve(c, s, nm, it, now): raise HTTPException(400, "Not enough Locked Savings")
            elif st == "reserved" and now - it["r_at"] < H24: unreserve(c, s, nm, it, now)
            else: raise HTTPException(400, "Reservation is locked")
        elif act == "p":
            if not e: raise HTTPException(400, "Item is inactive")
            if st == "reserved":
                if s["oc"] + 1e-9 < it["amount"]: raise HTTPException(400, "Objective pool too low")
                pay(c, s, nm, it, now)
            elif st == "paid" and not done: unpay(c, s, it)
            elif st == "pending": raise HTTPException(400, "Reserve first (R)")
            else: raise HTTPException(400, "Payment is locked")
        elif act == "reset":
            if not done:  # before ✅: undo payment/reservation back to their pools
                if st == "paid": unpay(c, s, it)
                if st in ("paid", "reserved"): unreserve(c, s, nm, it, now)
            v = dict(status="pending", r_at=None, p_at=None, tx_id=None)  # after ✅: past entries stay untouched
            if it["mode"] == "days": v["due"] = (t + timedelta(it["days"])).isoformat()
            if it["mode"] == "monthly": v["last_auto"] = armed_ym(t, it["day"])
            upd(c, iid, **v)
        elif act == "delete":
            if st == "reserved": unreserve(c, s, nm, it, now)  # return unspent reserved funds
            upd(c, iid, deleted=1, del_at=t.isoformat())
        elif act == "toggle": upd(c, iid, active=0 if it["active"] else 1)
        elif act == "move":
            tgt = nm.get(p.sub if p else 0)
            if not tgt: raise HTTPException(400, "Pick a category")
            upd(c, iid, sub=tgt["id"])
        else: raise HTTPException(404, "Unknown action")
        return pack(c, s)

@app.post("/api/settings")
def settings(p: Settings):
    with lock, eng.begin() as c:
        s = sync(c)
        if p.target is not None: s["target"] = max(0, p.target)
        if p.enforce_lock is not None: s["enforce_lock"] = float(p.enforce_lock)
        save(c, s); return dash(c, s)

@app.post("/api/purge")
def purge():
    with lock, eng.begin() as c: return dash(c, sync(c))

@app.get("/")
def index(): return FileResponse(os.path.join(os.path.dirname(__file__), "static", "index.html"))
