import os, threading
from datetime import datetime, date, timedelta
from typing import Literal, Optional
from zoneinfo import ZoneInfo
from fastapi import FastAPI, HTTPException
from fastapi.responses import FileResponse
from pydantic import BaseModel
from sqlalchemy import (create_engine, MetaData, Table, Column, Integer, String,
                        Float, DateTime, select, insert, delete, func, text)

IST = ZoneInfo(os.getenv("TZ_NAME", "Asia/Kolkata"))
URL = os.getenv("DATABASE_URL", "sqlite:///data.db").replace("postgres://", "postgresql://", 1)
eng = create_engine(URL, pool_pre_ping=True)
lock = threading.Lock()
md = MetaData()
tx = Table("tx", md,
    Column("id", Integer, primary_key=True), Column("ts", DateTime),
    Column("date", String(10), index=True), Column("time", String(8)),
    Column("type", String(20)), Column("amount", Float),
    Column("category", String(60)), Column("remarks", String(200)),
    Column("eligible", Integer))
kv = Table("kv", md, Column("k", String(30), primary_key=True), Column("v", String(30)))
md.create_all(eng)
if eng.dialect.name == "postgresql":  # widen old VARCHAR(8) type column (idempotent)
    with eng.begin() as _c: _c.execute(text("ALTER TABLE tx ALTER COLUMN type TYPE VARCHAR(20)"))

DEF = dict(target=100, base_limit=30, buffer_start=20, buffer_cap=40, enforce_lock=0,
           spendable=0, savings=0, fd=0, total_in=0, total_out=0, buffer=20, carry=0)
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

def sync(c):
    """Roll over days/weeks, then auto-purge >40 days. Totals live in kv so purge never changes balances."""
    s, t = load(c), today()
    if "last_day" not in s: s["last_day"] = s["week_start"] = t.isoformat()
    d, ws = date.fromisoformat(s["last_day"]), date.fromisoformat(s["week_start"])
    while d <= t:
        if (d - ws).days >= 7:                       # new week: leftover carries; >cap goes to savings
            nb = s["buffer_start"] + s["buffer"]
            if nb > s["buffer_cap"]: s["savings"] += nb - s["buffer_cap"]; nb = s["buffer_cap"]
            s["buffer"], ws = nb, ws + timedelta(7)
        if d < t:                                    # settle finished day
            diff = (s["base_limit"] - s["carry"]) - spent(c, d)
            if diff >= 0: s["buffer"] += diff; s["carry"] = 0
            else:
                cov = min(s["buffer"], -diff)
                s["buffer"] -= cov; s["carry"] = -diff - cov
        d += timedelta(1)
    s["last_day"], s["week_start"] = t.isoformat(), ws.isoformat()
    c.execute(delete(tx).where(tx.c.date < (t - timedelta(60)).isoformat()))
    save(c, s); return s

def dash(c, s):
    sp = spent(c, today()); eff = s["base_limit"] - s["carry"]; rem = eff - sp
    over = max(0, -rem); cov = min(s["buffer"], over); need = 1.5 * s["target"]
    r = lambda x: round(x, 2)
    rows = c.execute(select(tx).order_by(tx.c.ts.desc(), tx.c.id.desc())).mappings().all()
    return dict(
        spendable=r(s["spendable"]), savings=r(s["savings"]), total_in=r(s["total_in"]),
        total_out=r(s["total_out"]), daily_limit=r(eff), spent_today=r(sp), remaining=r(rem),
        overspent=over > 0, buffer=r(s["buffer"] - cov), uncovered=r(over - cov),
        target=s["target"], savings_needed=r(need), eligible=s["savings"] + s["fd"] >= need, fd=r(s["fd"]), savings_total=r(s["savings"] + s["fd"]),
        base_limit=s["base_limit"], enforce_lock=bool(s["enforce_lock"]),
        tx=[{k: r_[k] for k in ("id", "date", "time", "type", "amount", "category", "remarks", "eligible")} for r_ in rows])

class Tx(BaseModel):
    type: Literal["inflow", "expense"]
    amount: float
    category: str = ""
    remarks: str = ""

class Settings(BaseModel):
    target: Optional[float] = None
    base_limit: Optional[float] = None
    enforce_lock: Optional[bool] = None

app = FastAPI()

@app.on_event("startup")
def boot():
    with lock, eng.begin() as c: sync(c)

@app.get("/api/state")
def state():
    with lock, eng.begin() as c: return dash(c, sync(c))

@app.post("/api/tx")
def add(t: Tx):
    if t.amount <= 0: raise HTTPException(400, "Amount must be > 0")
    with lock, eng.begin() as c:
        s = sync(c); now = datetime.now(IST); elig = int(s["savings"] + s["fd"] >= 1.5 * s["target"])
        if t.type == "inflow":
            sv = t.amount / 2 if t.amount > 80 else 0
            s["savings"] += sv; s["spendable"] += t.amount - sv; s["total_in"] += t.amount
        else:
            if s["enforce_lock"] and not elig: raise HTTPException(403, "Expenses locked: savings below 1.5 x target")
            if t.amount > s["spendable"]: raise HTTPException(400, "Insufficient spendable balance")
            s["spendable"] -= t.amount; s["total_out"] += t.amount
        c.execute(insert(tx).values(ts=now.replace(tzinfo=None), date=now.date().isoformat(),
            time=now.strftime("%H:%M:%S"), type=t.type, amount=t.amount,
            category=t.category[:60], remarks=t.remarks[:200], eligible=elig))
        save(c, s); return dash(c, s)

class Fd(BaseModel):
    direction: Literal["deposit", "withdraw"]
    amount: float
    source: Literal["savings", "spendable"] = "savings"
    remarks: str = ""

@app.post("/api/fd")
def fd(p: Fd):
    """Internal transfer: no daily-limit impact, no >80 split, no change to totals."""
    if p.amount <= 0: raise HTTPException(400, "Amount must be > 0")
    with lock, eng.begin() as c:
        s = sync(c); now = datetime.now(IST)
        if p.direction == "deposit":
            if p.amount > s[p.source]: raise HTTPException(400, f"Insufficient {p.source} balance")
            s[p.source] -= p.amount; s["fd"] += p.amount
        else:
            if p.amount > s["fd"]: raise HTTPException(400, "Insufficient FD balance")
            s["fd"] -= p.amount; s["spendable"] += p.amount
        c.execute(insert(tx).values(ts=now.replace(tzinfo=None), date=now.date().isoformat(),
            time=now.strftime("%H:%M:%S"), type=p.direction + "_fd", amount=p.amount,
            category="FD transfer", remarks=p.remarks[:200],
            eligible=int(s["savings"] + s["fd"] >= 1.5 * s["target"])))
        save(c, s); return dash(c, s)

@app.post("/api/settings")
def settings(p: Settings):
    with lock, eng.begin() as c:
        s = sync(c)
        if p.target is not None: s["target"] = max(0, p.target)
        if p.base_limit is not None: s["base_limit"] = max(0, p.base_limit)
        if p.enforce_lock is not None: s["enforce_lock"] = float(p.enforce_lock)
        save(c, s); return dash(c, s)

@app.post("/api/purge")
def purge():
    with lock, eng.begin() as c: return dash(c, sync(c))

@app.get("/")
def index(): return FileResponse(os.path.join(os.path.dirname(__file__), "static", "index.html"))
