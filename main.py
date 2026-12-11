import os, threading, hmac, hashlib, time, csv, io
from datetime import datetime, date, timedelta
from typing import Literal, Optional
from zoneinfo import ZoneInfo
from fastapi import FastAPI, HTTPException, Request
from fastapi.responses import FileResponse, JSONResponse, Response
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
md.create_all(eng)
if eng.dialect.name == "postgresql":  # widen old VARCHAR(8) type column (idempotent)
    with eng.begin() as _c: _c.execute(text("ALTER TABLE tx ALTER COLUMN type TYPE VARCHAR(20)"))

DEF = dict(target=100, buffer_start=20, buffer_cap=40, enforce_lock=0,
           spendable=0, savings=0, fd=0, locked_out=0, total_in=0, total_out=0, buffer=20, carry=0, topup_armed=1)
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
    """Dynamic daily limit = 7-day inflow / 7 - carry, capped by the 7-day balance left before that day's spending."""
    i7, e7, sp = win(c, d, "inflow"), win(c, d, "expense"), spent(c, d)
    return min(i7 / 7 - s["carry"], max(0, i7 - (e7 - sp)))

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
    s["last_day"], s["week_start"] = t.isoformat(), ws.isoformat()
    c.execute(delete(tx).where(tx.c.date < (t - timedelta(60)).isoformat()))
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
        inflow7=r(in7), left7=r(in7 - ex7 if in7 >= ex7 else -max(0, un - s["buffer"])),  # negative shown only after buffer is used up win_from=(t - timedelta(6)).isoformat(), enforce_lock=bool(s["enforce_lock"]),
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

PIN = os.getenv("APP_PIN", "")  # set in Render env; empty = no login
def token(): return hmac.new((os.getenv("SECRET_KEY") or "pt").encode(), ("ok" + PIN).encode(), hashlib.sha256).hexdigest()
fails = {}

@app.middleware("http")
async def gate(req: Request, call_next):
    p = req.url.path
    if PIN and p.startswith("/api/") and p != "/api/login":
        if not hmac.compare_digest(req.cookies.get("pt", "").encode(), token().encode()):
            return JSONResponse({"detail": "Login required"}, 401)
    return await call_next(req)

class Login(BaseModel):
    pin: str

@app.post("/api/login")
def login(p: Login, req: Request):
    ip = (req.headers.get("x-forwarded-for") or req.client.host).split(",")[0].strip()
    n, t0 = fails.get(ip, (0, time.time()))
    if time.time() - t0 > 900: n, t0 = 0, time.time()
    if n >= 5: raise HTTPException(429, "Too many attempts. Try again in 15 minutes")
    if PIN and not hmac.compare_digest(p.pin.encode(), PIN.encode()):
        fails[ip] = (n + 1, t0); raise HTTPException(401, "Wrong PIN")
    fails.pop(ip, None)
    r = JSONResponse({"ok": True})
    r.set_cookie("pt", token(), max_age=30 * 86400, httponly=True, samesite="lax",
                 secure=req.headers.get("x-forwarded-proto") == "https")
    return r

@app.post("/api/logout")
def logout():
    r = JSONResponse({"ok": True}); r.delete_cookie("pt"); return r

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
        else: raise HTTPException(400, "Old entry type: correct it with Move money instead")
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
        s = dict(DEF); s["target"], s["enforce_lock"], s["topup_armed"] = old["target"], old["enforce_lock"], 0
        s["last_day"] = s["week_start"] = today().isoformat()
        save(c, s); return dash(c, s)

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
