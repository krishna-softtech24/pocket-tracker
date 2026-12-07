import os, threading
from datetime import datetime, date, timedelta
from typing import Literal, Optional
from zoneinfo import ZoneInfo
from fastapi import FastAPI, HTTPException
from fastapi.responses import FileResponse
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
md.create_all(eng)
if eng.dialect.name == "postgresql":  # widen old VARCHAR(8) type column (idempotent)
    with eng.begin() as _c: _c.execute(text("ALTER TABLE tx ALTER COLUMN type TYPE VARCHAR(20)"))

DEF = dict(target=100, base_limit=30, buffer_start=20, buffer_cap=40, enforce_lock=0,
           spendable=0, savings=0, fd=0, locked_out=0, total_in=0, total_out=0, buffer=20, carry=0)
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
    sp = spent(c, today()); eff = s["base_limit"] - s["carry"]; rem = eff - sp
    over = max(0, -rem); cov = min(s["buffer"], over); need = 1.5 * s["target"]
    r = lambda x: round(x, 2)
    rows = c.execute(select(tx).order_by(tx.c.ts.desc(), tx.c.id.desc())).mappings().all()
    return dict(
        spendable=r(s["spendable"]), savings=r(s["savings"]), total_in=r(s["total_in"]),
        total_out=r(s["total_out"]), daily_limit=r(eff), spent_today=r(sp), remaining=r(rem),
        overspent=over > 0, buffer=r(s["buffer"] - cov), uncovered=r(over - cov),
        target=s["target"], savings_needed=r(need), eligible=s["savings"] + s["fd"] >= need, fd=r(s["fd"]), locked_out=r(s["locked_out"]), savings_total=r(s["savings"] + s["fd"]),
        base_limit=s["base_limit"], enforce_lock=bool(s["enforce_lock"]),
        months=[{"month": x["month"], "inflow": r(x["inflow"] or 0), "expense": r(x["expense"] or 0), "locked": r(x["locked"] or 0)}
                for x in c.execute(select(mon).order_by(mon.c.month.desc())).mappings().all()],
        tx=[{k: r_[k] for k in ("id", "date", "time", "type", "amount", "category", "remarks", "eligible")} for r_ in rows])

class Tx(BaseModel):
    type: Literal["inflow", "expense", "locked_expense"]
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
        elif t.type == "locked_expense":  # big/long-term spend: not in daily/weekly/Total Outflow
            if t.amount > s["fd"]: raise HTTPException(400, "Insufficient Locked Savings")
            s["fd"] -= t.amount; s["locked_out"] += t.amount
        else:
            if s["enforce_lock"] and not elig: raise HTTPException(403, "Expenses locked: savings below 1.5 x target")
            if t.amount > s["spendable"]: raise HTTPException(400, "Insufficient spendable balance")
            s["spendable"] -= t.amount; s["total_out"] += t.amount
        c.execute(insert(tx).values(ts=now.replace(tzinfo=None), date=now.date().isoformat(),
            time=now.strftime("%H:%M:%S"), type=t.type, amount=t.amount,
            category=t.category[:60], remarks=t.remarks[:200], eligible=elig))
        bump(c, now.strftime("%Y-%m"), COLS[t.type], t.amount)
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
