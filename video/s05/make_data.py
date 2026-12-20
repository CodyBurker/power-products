#!/usr/bin/env python3
"""Exact combinatorial data for S05 -- "Two ladders, and a count".

The board for n has the numbers 1 .. 2n.  Every number m is written m = k * 2^j
with k odd; column k holds k, 2k, 4k, ... (up to 2n).  A column has at least
three cells exactly when 4k <= 2n, i.e. k <= n/2.  Its cells are the bases; the
numbers in short columns (k > n/2) are the exponents, which split into

    ladder O:  odd k in (n/2, 2n]
    ladder V:  2k for odd k in (n/2, n]     (the doubles that still fit)

Nothing here is Lean-verified: it is exact integer arithmetic, re-checked in
``qa_check.py`` before delivery.  The n = 11 board is cross-checked against the
verified Lean literal data file research/beautiful/explainer/data_n11.json.
"""

from __future__ import annotations

import json
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "data" / "s05_data.json"
N11_LEAN = ROOT / "research/beautiful/explainer/data_n11.json"


def odd_level(m: int) -> tuple[int, int]:
    j = 0
    while m % 2 == 0:
        m //= 2
        j += 1
    return m, j


def column_cells(k: int, N: int) -> list[int]:
    cells = []
    m = k
    while m <= N:
        cells.append(m)
        m *= 2
    return cells


def bases_count_fast(n: int) -> int:
    """Number of cells in the odd columns k with 4k <= 2n (exact)."""
    N = 2 * n
    total = 0
    k = 1
    while 4 * k <= N:
        m = k
        while m <= N:
            total += 1
            m *= 2
        k += 2
    return total


def board(n: int) -> dict:
    N = 2 * n
    cols: dict[int, list[int]] = {k: column_cells(k, N) for k in range(1, N + 1, 2)}
    tall = [k for k, v in cols.items() if len(v) >= 3]
    bases = sorted(m for k in tall for m in cols[k])
    exps = sorted(m for m in range(1, N + 1) if m not in set(bases))
    ladder_O = [e for e in exps if e % 2 == 1]
    ladder_V = [e for e in exps if e % 2 == 0]
    # structural predictions from the threshold rule (must agree exactly)
    pred_tall = [k for k in cols if 4 * k <= N]
    pred_O = [k for k in cols if k % 2 == 1 and 4 * k > N]
    pred_V = [2 * k for k in cols if k % 2 == 1 and 4 * k > N and 2 * k <= N]
    assert pred_tall == tall, (n, pred_tall, tall)
    assert pred_O == ladder_O, (n, pred_O, ladder_O)
    assert pred_V == ladder_V, (n, pred_V, ladder_V)
    return {
        "n": n,
        "N": N,
        "half": n / 2.0,
        "columns": {str(k): v for k, v in cols.items()},
        "heights": {str(k): len(v) for k, v in cols.items()},
        "tall_columns": tall,
        "bases": bases,
        "exponents": exps,
        "ladder_O": ladder_O,
        "ladder_V": ladder_V,
        "count_bases": len(bases),
        "count_exps": len(exps),
        "d": len(bases) - n,
    }


CARD_N = [12, 13, 14, 15]
SWEEP_N = list(range(9, 16))


def main() -> None:
    t0 = time.time()
    # 1. Exhaustive check of the mod-4 law over a wide range, exact arithmetic.
    for n in range(3, 4001):
        c = bases_count_fast(n)
        expect = {0: 0, 1: -1, 2: 1, 3: 0}[n % 4]
        assert c - n == expect, (n, c - n, expect)
        assert abs(c - n) <= 1
    print(f"[data] mod-4 law verified exactly for n = 3 .. 4000 "
          f"({time.time() - t0:.1f}s)")

    n11 = board(11)
    assert sorted(n11["bases"] + n11["exponents"]) == list(range(1, 23))
    # Cross-check the verified Lean literal (exp/example-coins @ a12a6ee).
    if N11_LEAN.exists():
        lean = json.loads(N11_LEAN.read_text())
        lhs = [(int(b), int(e)) for b, e in lean["lhs"]]
        rhs = [(int(b), int(e)) for b, e in lean["rhs"]]
        assert sorted(b for b, _ in lhs + rhs) == n11["bases"], "n=11 bases != Lean"
        assert sorted(e for _, e in lhs + rhs) == n11["exponents"], "n=11 exps != Lean"
        assert n11["ladder_O"] == [7, 9, 11, 13, 15, 17, 19, 21]
        assert n11["ladder_V"] == [14, 18, 22]
        assert n11["d"] == 0
        print("[data] n = 11 bases/exponents match the Lean literal; ladders O(8) V(3), d = 0")

    data = {
        "source": "exact integer arithmetic (video/s05/make_data.py); n=11 cross-checked against data_n11.json",
        "mod4_law": {"0": 0, "1": -1, "2": 1, "3": 0},
        "checked_range": [3, 4000],
        "n11": n11,
        "sweep": [board(n) for n in SWEEP_N],
        "cards": [
            {
                "n": n,
                "mod4": n % 4,
                "count_bases": board(n)["count_bases"],
                "count_exps": board(n)["count_exps"],
                "d": board(n)["d"],
                "label": {0: "exact", 1: "one short", 2: "one extra", 3: "exact"}[n % 4],
            }
            for n in CARD_N
        ],
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] wrote {OUT}")
    for b in data["sweep"]:
        print(f"  n={b['n']:2d} N={b['N']:2d} bases={b['count_bases']:2d} "
              f"exps={b['count_exps']:2d} d={b['d']:+d} tall={b['tall_columns']}")
    for c in data["cards"]:
        print(f"  card n={c['n']} mod4={c['mod4']} d={c['d']:+d} {c['label']}")


if __name__ == "__main__":
    main()
