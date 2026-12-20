#!/usr/bin/env python3
"""S04 tile plan: the exact token-conserving choreography.

Derived from ``research/beautiful/explainer/data_n11.json`` so the scene, the
static plan audit and the QA gate all agree on which exponent token is drawn
from the pool for which base.

The 22 tokens start on the board.  Every exponent assignment is a physical
move of the SAME token:

    L6a:  all 11 exponents (every short-column tile) leave the board for the
          pool -> pool = {7, 9, 11, 13, 14, 15, 17, 18, 19, 21, 22}
    L6c:  7 -> pool -> badge:3 (L)
    L7e:  18->6 (R), 11->12 (L)  then  9->5 (R), 22->10 (L), 13->20 (R)
    end:  pool = {14, 15, 17, 19, 21}

Run ``python video/s04/tile_plan.py`` to audit the plan.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "video"))

from tile_invariants import TileConservationError, TileLedger  # noqa: E402

DATA_PATH = ROOT / "research/beautiful/explainer/data_n11.json"
DATA = json.loads(DATA_PATH.read_text())
N = int(DATA["n"])
N_NUMBERS = int(DATA["N"])
if N != 11 or N_NUMBERS != 22:
    raise SystemExit("tile_plan expects the verified n = 11 data file")
ALL_PAIRS = sorted(
    (int(b), int(e)) for b, e in DATA["lhs"] + DATA["rhs"]
)
BASES_SOL = sorted(b for b, _ in ALL_PAIRS)
EXPS_SOL = sorted(e for _, e in ALL_PAIRS)


def _odd_level(m: int):
    j = 0
    while m % 2 == 0:
        m //= 2
        j += 1
    return m, j


ODD_COLUMNS: dict[int, list[int]] = {}
for _m in range(1, N_NUMBERS + 1):
    _k, _ = _odd_level(_m)
    ODD_COLUMNS.setdefault(_k, []).append(_m)
ODD_COLUMNS = {k: sorted(v, key=lambda m: _odd_level(m)[1])
               for k, v in sorted(ODD_COLUMNS.items())}
BASE_COLUMNS = [k for k, v in ODD_COLUMNS.items() if len(v) >= 3]
if BASE_COLUMNS != [1, 3, 5]:
    raise SystemExit(f"tile_plan expected base columns 1,3,5; got {BASE_COLUMNS}")
if sorted(m for k in BASE_COLUMNS for m in ODD_COLUMNS[k]) != BASES_SOL:
    raise SystemExit("tile_plan base columns disagree with the solution bases")
if sorted(m for k in ODD_COLUMNS if k not in BASE_COLUMNS
          for m in ODD_COLUMNS[k]) != EXPS_SOL:
    raise SystemExit("tile_plan short columns disagree with the solution exponents")

# (base, exponent, side); sides read from data_n11 columns.
ASSIGN_L6 = (3, 7, "L")
ASSIGN_L7 = [(6, 18, "R"), (12, 11, "L"), (5, 9, "R"), (10, 22, "L"), (20, 13, "R")]
ALL_ASSIGNMENTS = [ASSIGN_L6] + ASSIGN_L7

for base, exp, side in ALL_ASSIGNMENTS:
    if (base, exp) not in ALL_PAIRS:
        raise SystemExit(f"assignment {base}^{exp} is not in data_n11")
for col, expected in (
    (5, {5: (9, "R"), 10: (22, "L"), 20: (13, "R")}),
    (3, {3: (7, "L"), 6: (18, "R"), 12: (11, "L")}),
):
    got = {int(c["cell"]): (int(c["exp"]), c["side"])
           for c in DATA["columns"][str(col)]["cells"]}
    if got != expected:
        raise SystemExit(f"tile_plan sides disagree with column {col}: {got}")

# At L6a every short-column tile (all 11 solution exponents) leaves the board
# for the pool.
POOL_INITIAL = sorted(EXPS_SOL)
if POOL_INITIAL != [7, 9, 11, 13, 14, 15, 17, 18, 19, 21, 22]:
    raise SystemExit(f"unexpected initial pool: {POOL_INITIAL}")
ASSIGNED_EXPS = {exp for _, exp, _ in ALL_ASSIGNMENTS}
POOL_FINAL = sorted(m for m in POOL_INITIAL if m not in ASSIGNED_EXPS)
EXPECTED_POOL_FINAL = [14, 15, 17, 19, 21]
if POOL_FINAL != EXPECTED_POOL_FINAL:
    raise SystemExit(f"pool final is {POOL_FINAL}, expected {EXPECTED_POOL_FINAL}")

EVENTS = (
    [("pool", m) for m in POOL_INITIAL]
    + [("badge", exp, base) for base, exp, _ in ALL_ASSIGNMENTS]
)


def audit_tile_plan() -> TileLedger:
    """Replay the choreography on a TileLedger and assert the end state."""
    ledger = TileLedger(range(1, N_NUMBERS + 1))
    assign_lookup = {(exp, base): side for base, exp, side in ALL_ASSIGNMENTS}
    for event in EVENTS:
        if event[0] == "pool":
            m = event[1]
            if ledger.location_of(m) != "board":
                raise TileConservationError(
                    f"{m} should leave the board for the pool, "
                    f"found {ledger.location_of(m)}"
                )
            ledger.move(m, "pool")
        else:
            _, exp, base = event
            if (exp, base) not in assign_lookup:
                raise TileConservationError(
                    f"assignment {base}^{exp} missing from ALL_ASSIGNMENTS"
                )
            if ledger.location_of(exp) != "pool":
                raise TileConservationError(
                    f"exponent {exp} must be in the pool when assigned to {base}; "
                    f"found {ledger.location_of(exp)}"
                )
            ledger.move(exp, f"badge:{base}")
        ledger.check()

    locs = ledger.check()
    pool = sorted(n for n, loc in locs.items() if loc == "pool")
    if pool != POOL_FINAL:
        raise TileConservationError(
            f"final pool is {pool}, expected {POOL_FINAL}"
        )
    badges = {int(loc.split(":")[1]): n for n, loc in locs.items()
              if loc.startswith("badge:")}
    expected_badges = {base: exp for base, exp, _ in ALL_ASSIGNMENTS}
    if badges != expected_badges:
        raise TileConservationError(
            f"final badges are {badges}, expected {expected_badges}"
        )
    return ledger


if __name__ == "__main__":
    from tile_invariants import selftest as invariants_selftest

    invariants_selftest()
    lg = audit_tile_plan()
    print(f"[tile_plan] initial pool = {POOL_INITIAL}")
    print(f"[tile_plan] final pool   = {POOL_FINAL}")
    print(f"[tile_plan] assignments  = {ALL_ASSIGNMENTS}")
    print(f"[tile_plan] ledger OK: {lg.summary()}")
