#!/usr/bin/env python3
"""Exact combinatorial data for S08 -- "The tray".

Derived from the verified Lean literal ``research/beautiful/explainer/data_n11.json``
(exp/example-coins @ a12a6ee, namespace PowerProducts.Example.CoinsRule.N11)
and, for the S01 thumbnail 1^5, from ``data_n3.json`` (master,
PowerProducts.lean, certified_n_3).

n = 11, N = 22: the board partitions into odd-part columns.  Column 1 has
cells 1, 2, 4, 8, 16.  In the verified solution it carries exactly one crumb,
14 on cell 1 (the pivot), and a four-element tile on cells 2, 4, 8, 16 with
exponents 17, 15, 21, 19 (sides R, L, L, R).  Column 1 has odd part 1, so no
odd primes need to be balanced there: "1 -- nothing to cancel".

The four-disc stack in L4 is a generic ILLUSTRATION (no numbers): levels
0..3, cells 1, 2, 4, 8, sides alternating L, R, L, R (even levels left),
disc sizes strictly decreasing upward so the heaviest sits at the pivot.

Nothing here is Lean-verified: it is exact integer arithmetic performed on
verified Lean literals, re-checked in ``qa_check.py`` before delivery.
"""

from __future__ import annotations

import json
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "data" / "s08_data.json"
N11_LEAN = ROOT / "research/beautiful/explainer/data_n11.json"
N3_LEAN = ROOT / "research/beautiful/explainer/data_n3.json"


def odd_part(m: int) -> int:
    while m % 2 == 0:
        m //= 2
    return m


def prime_factors(m: int) -> list[int]:
    out = []
    d = 2
    while d * d <= m:
        while m % d == 0:
            out.append(d)
            m //= d
        d += 1
    if m > 1:
        out.append(m)
    return out


def odd_primes_balanced(k: int) -> list[int]:
    """Odd primes that appear in the numbers of column k (k, 2k, 4k, ...)."""
    return sorted({p for p in prime_factors(k) if p != 2})


def main() -> None:
    t0 = time.time()
    n11 = json.loads(N11_LEAN.read_text())
    n3 = json.loads(N3_LEAN.read_text())
    n = int(n11["n"])
    N = int(n11["N"])
    assert n == 11 and N == 22

    # n = 3 warm-up: the S01 "one to the fifth" (data_n3.json, rhs contains [1, 5]).
    n3_pairs = [tuple(map(int, p)) for p in n3["lhs"] + n3["rhs"]]
    assert (1, 5) in n3_pairs, n3_pairs
    assert (4, 3) in n3_pairs
    warmup = {"base": 1, "exp": 5, "source": "data_n3.json rhs (certified_n_3)"}

    # Columns from the verified literals.
    columns = {int(k): v for k, v in n11["columns"].items()}
    assert sorted(columns) == [1, 3, 5]
    col_cells = {
        k: [(int(c["cell"]), int(c["level"]), int(c["exp"]), str(c["side"]))
            for c in v["cells"]]
        for k, v in columns.items()
    }
    # Columns 3 and 5 carry ordinary tiles; column 1 is the free column / tray.
    assert col_cells[3] == [(3, 0, 7, "L"), (6, 1, 18, "R"), (12, 2, 11, "L")]
    assert col_cells[5] == [(5, 0, 9, "R"), (10, 1, 22, "L"), (20, 2, 13, "R")]
    assert col_cells[1] == [
        (1, 0, 14, "L"),
        (2, 1, 17, "R"),
        (4, 2, 15, "L"),
        (8, 3, 21, "L"),
        (16, 4, 19, "R"),
    ]
    tray_cells = [c[0] for c in col_cells[1]]
    assert tray_cells == [1, 2, 4, 8, 16]
    assert all(c == 2 ** j for j, c in enumerate(tray_cells))
    assert all(lvl == j for j, (_, lvl, _, _) in enumerate(col_cells[1]))

    # The crumb (verified data_n11 crumbs) and the four-element tile.
    crumbs = [(int(c["exp"]), int(c["cell"]), int(c["level"]), str(c["side"]))
              for c in n11["crumbs"]]
    assert crumbs == [(14, 1, 0, "L")]
    crumb = crumbs[0]
    assert crumb[1] == tray_cells[0] and crumb[2] == 0

    tile_cells = [(cell, lvl, exp, side) for cell, lvl, exp, side in col_cells[1]
                  if cell != crumb[1]]
    assert [c[0] for c in tile_cells] == tray_cells[1:] == [2, 4, 8, 16]
    tile_exps = [c[2] for c in tile_cells]
    assert sorted(tile_exps) == [15, 17, 19, 21]
    assert len(tile_exps) == 4
    left_exps = sorted(e for _, _, e, side in tile_cells if side == "L")
    right_exps = sorted(e for _, _, e, side in tile_cells if side == "R")
    assert left_exps == [15, 21] and right_exps == [17, 19]
    left_sum, right_sum = sum(left_exps), sum(right_exps)
    assert left_sum == right_sum == 36
    # Signed sum: LEFT positive, RIGHT negative (S06 convention).
    signed_tile = sum(e if side == "L" else -e for _, _, e, side in tile_cells)
    signed_col = sum(e if side == "L" else -e for _, _, e, side in col_cells[1])
    torque_tile = sum((1 if side == "L" else -1) * lvl * e
                      for _, lvl, e, side in tile_cells)
    torque_col = sum((1 if side == "L" else -1) * lvl * e
                     for _, lvl, e, side in col_cells[1])
    assert signed_tile == 0 and signed_col == 14
    assert torque_tile == 0 and torque_col == 0

    # Bases / exponents from lhs + rhs (verified equation).
    pairs = [(int(b), int(e)) for b, e in n11["lhs"] + n11["rhs"]]
    all_nums = sorted(b for b, _ in pairs) + sorted(e for _, e in pairs)
    assert sorted(all_nums) == list(range(1, N + 1))
    bases_sol = sorted(b for b, _ in pairs)
    exps_sol = sorted(e for _, e in pairs)
    board_bases = sorted(m for k in (1, 3, 5) for m in (c[0] for c in col_cells[k]))
    assert bases_sol == board_bases
    exps_from_cols = sorted(e for k in (1, 3, 5) for _, _, e, _ in col_cells[k])
    assert exps_sol == exps_from_cols
    assert len(bases_sol) == 11 and len(exps_sol) == 11
    assert {b for b, e in pairs} == set(bases_sol)

    # Odd part of column 1 is 1: no odd primes to cancel there.
    k1 = 1
    assert all(odd_part(cell) == k1 for cell in tray_cells)
    odd_primes = odd_primes_balanced(k1)
    assert odd_part(k1) == 1 and odd_primes == []
    for k in (3, 5):
        assert odd_primes_balanced(k) == [k]

    # Generic illustration: four crumbs, levels 0..3, sides alternating L/R
    # (even levels left), sizes strictly decreasing from the pivot upward.
    ill_crumbs = []
    for lvl in range(4):
        ill_crumbs.append({
            "level": lvl,
            "cell": 2 ** lvl,
            "side": "L" if lvl % 2 == 0 else "R",
            "size": round(0.80 - 0.11 * lvl, 2),
        })
    assert [c["side"] for c in ill_crumbs] == ["L", "R", "L", "R"]
    sizes = [c["size"] for c in ill_crumbs]
    assert all(a > b for a, b in zip(sizes, sizes[1:]))

    data = {
        "source": "data_n11.json (exp/example-coins @ a12a6ee) + exact arithmetic; "
                  "warmup from data_n3.json",
        "n11": {
            "n": n,
            "N": N,
            "columns": {
                str(k): {
                    "cells": [
                        {"cell": cell, "level": lvl, "exp": exp, "side": side}
                        for cell, lvl, exp, side in col_cells[k]
                    ],
                    "signed_sum": sum(e if side == "L" else -e
                                      for _, _, e, side in col_cells[k]),
                    "torque": sum((1 if side == "L" else -1) * lvl * e
                                  for _, lvl, e, side in col_cells[k]),
                }
                for k in (1, 3, 5)
            },
            "bases": bases_sol,
            "exponents": exps_sol,
            "crumb": {"base": crumb[1], "exp": crumb[0], "level": crumb[2],
                      "side": crumb[3]},
            "tile": {
                "cells": tray_cells[1:],
                "levels": [c[1] for c in tile_cells],
                "exps": tile_exps,
                "sides": [c[3] for c in tile_cells],
                "size": len(tile_exps),
                "left_exps": left_exps,
                "right_exps": right_exps,
                "left_sum": left_sum,
                "right_sum": right_sum,
                "signed_sum": signed_tile,
                "torque": torque_tile,
            },
            "tray_cells": tray_cells,
            "col1_odd_part": k1,
            "col1_odd_primes": odd_primes,
            "nothing_to_cancel": len(odd_primes) == 0,
            "crumb_label": f"{crumb[1]}^{crumb[0]}",
        },
        "warmup": warmup,
        "illustration": {
            "crumb_count": len(ill_crumbs),
            "crumbs": ill_crumbs,
            "heaviest_at": "pivot",
            "alternates": True,
        },
        "checks": {
            "tile_left_sum": left_sum,
            "tile_right_sum": right_sum,
            "column1_signed_sum": signed_col,
            "column1_torque": torque_col,
        },
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] wrote {OUT} ({time.time() - t0:.2f}s)")
    print(f"[data] n={n} N={N}: tray cells {tray_cells}; crumb "
          f"{crumb[0]} on cell {crumb[1]} (L); tile exps {tile_exps} on "
          f"cells {tray_cells[1:]} sides {[c[3] for c in tile_cells]}")
    print(f"[data] tile {left_exps} = {right_exps} = {left_sum}; "
          f"tile signed sum {signed_tile}, torque {torque_tile}; "
          f"column 1 signed sum {signed_col}, torque {torque_col}")
    print(f"[data] column 1 odd part {k1}, odd primes to cancel: {odd_primes} "
          f"-> '{k1} — nothing to cancel'")
    print(f"[data] warmup 1^{warmup['exp']} from {warmup['source']}; "
          f"illustration {len(ill_crumbs)} crumbs sides "
          f"{[c['side'] for c in ill_crumbs]} sizes {sizes}")


if __name__ == "__main__":
    main()
