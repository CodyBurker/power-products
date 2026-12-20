#!/usr/bin/env python3
"""Exact combinatorial data for S09 -- "Give or take one".

Reads the two verified Lean literal close-ups under research/beautiful/explainer/
(``data_n14.json`` and ``data_n37.json``), derives the plain board state (tall
columns = bases, short columns = ladder exponents on O and V) by exact integer
arithmetic, checks every derived set against the verified literals, and writes
``data/s09_data.json`` for the scene and the QA gate.

Nothing displayed on screen is typed into the scene: the count table from S05
(d = bases - n as a function of n mod 4), n = 14 (tray 1..16, the 16 cell as a
crumb, crumbs 27 L / 25 R / 18 L / 16 R on cells 1, 2, 4, 8), n = 37 (49 = 7^2
becomes a base with exponent 19 while 7 gets exponent 38, column 7's triple
21 + 33 = 54, counters 37/37) and every label are computed here.
"""

from __future__ import annotations

import json
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "data" / "s09_data.json"
LEAN_DIR = ROOT / "research/beautiful/explainer"
LEAN_N14 = LEAN_DIR / "data_n14.json"
LEAN_N37 = LEAN_DIR / "data_n37.json"
LEAN_N11 = LEAN_DIR / "data_n11.json"


def column_cells(k: int, N: int) -> list[int]:
    cells = []
    m = k
    while m <= N:
        cells.append(m)
        m *= 2
    return cells


def board(n: int) -> dict:
    """Plain board for n: tall odd columns are bases, the rest exponents."""
    N = 2 * n
    cols = {k: column_cells(k, N) for k in range(1, N + 1, 2)}
    tall = {k: v for k, v in cols.items() if len(v) >= 3}
    pred_tall = [k for k in cols if 4 * k <= N]
    assert sorted(tall) == pred_tall, (n, sorted(tall), pred_tall)
    bases = sorted(m for k in tall for m in tall[k])
    base_set = set(bases)
    exps = sorted(m for m in range(1, N + 1) if m not in base_set)
    ladder_O = [e for e in exps if e % 2 == 1]
    ladder_V = [e for e in exps if e % 2 == 0]
    assert sorted(bases + exps) == list(range(1, N + 1))
    assert bases == sorted(set(bases)) and exps == sorted(set(exps))
    assert ladder_O == [e for e in exps if e % 2 == 1]
    return {
        "n": n,
        "N": N,
        "columns": {str(k): v for k, v in sorted(tall.items())},
        "ladder_O": ladder_O,
        "ladder_V": ladder_V,
        "bases": bases,
        "exponents": exps,
        "count_bases": len(bases),
        "count_exps": len(exps),
        "d": len(bases) - n,
    }


def bases_count_fast(n: int) -> int:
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


def load_lean(path: Path) -> dict:
    return json.loads(path.read_text())


def final_roles(lean: dict) -> tuple[list[int], list[int]]:
    roles = lean["board_roles"]
    bases = sorted(int(k) for k, v in roles.items() if v["role"] == "base")
    exps = sorted(int(k) for k, v in roles.items() if v["role"] != "base")
    assert sorted(bases + exps) == list(range(1, int(lean["N"]) + 1))
    pairs = [(int(b), int(e)) for b, e in lean["lhs"] + lean["rhs"]]
    assert sorted(b for b, _ in pairs) == bases
    assert sorted(e for _, e in pairs) == exps
    return bases, exps


def crumbs_of(lean: dict) -> list[dict]:
    out = []
    for c in lean["crumbs"]:
        out.append({
            "cell": int(c["cell"]),
            "level": int(c["level"]),
            "exp": int(c["exp"]),
            "side": str(c["side"]),
            "torque": int(c["torque"]),
        })
    return out


def main() -> None:
    t0 = time.time()
    # 1. The count law from S05 (d = bases - n), checked exhaustively.
    mod4 = {0: 0, 1: -1, 2: 1, 3: 0}
    for n in range(3, 4001):
        c = bases_count_fast(n)
        assert c - n == mod4[n % 4], (n, c - n, mod4[n % 4])
        assert abs(c - n) <= 1
    print(f"[data] mod-4 count law verified exactly for n = 3 .. 4000 "
          f"({time.time() - t0:.1f}s)")

    # 2. n = 14: the tray loses its top cell 16 as a crumb.
    lean14 = load_lean(LEAN_N14)
    n14 = board(14)
    assert n14["d"] == 1 and n14["count_bases"] == 15 and n14["count_exps"] == 13
    assert int(lean14["n"]) == 14 and int(lean14["N"]) == 28
    assert int(lean14["layout"]["d"]) == n14["d"] == 1
    tray_cells = n14["columns"]["1"]
    assert tray_cells == [1, 2, 4, 8, 16], tray_cells
    assert all(c == 2 ** j for j, c in enumerate(tray_cells))
    crumbs14 = crumbs_of(lean14)
    assert [(c["exp"], c["cell"], c["side"]) for c in crumbs14] == [
        (27, 1, "L"), (25, 2, "R"), (18, 4, "L"), (16, 8, "R")
    ], crumbs14
    assert [c["cell"] for c in crumbs14] == tray_cells[:4]
    final_bases14, final_exps14 = final_roles(lean14)
    assert len(final_bases14) == 14 and len(final_exps14) == 14
    assert final_bases14 == sorted(set(n14["bases"]) - {16}), final_bases14
    assert sorted(final_exps14) == sorted(n14["exponents"] + [16])
    # every crumb sits on its cell with the verified side; the pair set is the data
    for c in crumbs14:
        cell = c["cell"]
        col_cell = next(x for x in lean14["columns"]["1"]["cells"]
                        if int(x["cell"]) == cell)
        assert int(col_cell["exp"]) == c["exp"] and col_cell["side"] == c["side"]
        assert cell in final_bases14 and c["exp"] in final_exps14
    # the three other crumbs come from the exponents (two from O, one from V)
    assert 27 in n14["ladder_O"] and 25 in n14["ladder_O"] and 18 in n14["ladder_V"]
    assert 16 in n14["bases"]  # tray top before the move
    p14 = [(int(b), int(e)) for b, e in lean14["lhs"] + lean14["rhs"]]
    assert sorted(b for b, _ in p14) == final_bases14
    assert sorted(e for _, e in p14) == final_exps14
    for prime, counts in lean14["checks"]["prime_exponents"].items():
        assert int(counts["left"]) == int(counts["right"]), (prime, counts)
    labels14 = []
    for c in crumbs14:
        assert c["cell"] in tray_cells[:4]
        labels14.append(f"{c['cell']}^{c['exp']}")
    assert labels14 == ["1^27", "2^25", "4^18", "8^16"], labels14

    # 3. n = 37: the square 49 = 7^2 becomes a base, 19 and 38 become exponents.
    lean37 = load_lean(LEAN_N37)
    n37 = board(37)
    assert n37["d"] == -1 and n37["count_bases"] == 36 and n37["count_exps"] == 38
    assert int(lean37["n"]) == 37 and int(lean37["N"]) == 74
    assert int(lean37["layout"]["d"]) == n37["d"] == -1
    assert n37["ladder_O"] == list(range(19, 74, 2))
    assert n37["ladder_V"] == list(range(38, 75, 4))
    assert lean37["ladder_O"] == n37["ladder_O"]
    assert lean37["ladder_V"] == n37["ladder_V"]
    pair = lean37["square_pair"]
    base_l, exp_l = int(pair["lhs"][0]), int(pair["lhs"][1])
    base_r, exp_r = int(pair["rhs"][0]), int(pair["rhs"][1])
    assert (base_l, exp_l, base_r, exp_r) == (49, 19, 7, 38)
    assert base_l == base_r ** 2 == 49
    assert exp_r == 2 * exp_l
    assert base_l ** exp_l == base_r ** exp_r == 7 ** 38
    # 49 starts on ladder O; 19 at its bottom, 38 at V's bottom; 7 is a base
    assert 49 in n37["ladder_O"] and 19 == n37["ladder_O"][0]
    assert 38 == n37["ladder_V"][0]
    assert 7 in n37["bases"]
    final_bases37, final_exps37 = final_roles(lean37)
    assert len(final_bases37) == 37 and len(final_exps37) == 37
    assert final_bases37 == sorted(n37["bases"] + [49])
    assert final_exps37 == sorted(set(n37["exponents"]) - {49})
    # column 7 and its balanced triple 21 + 33 = 54 after 7 leaves
    col7 = lean37["columns"]["7"]["cells"]
    col7_pairs = [(int(c["cell"]), int(c["exp"]), str(c["side"])) for c in col7]
    assert col7_pairs == [(7, 38, "R"), (14, 21, "R"), (28, 54, "L"), (56, 33, "R")], col7_pairs
    assert col7_pairs[0] == (base_r, exp_r, "R")
    rem = col7_pairs[1:]
    assert [c[0] for c in rem] == [14, 28, 56]
    right_sum = sum(e for _, e, s in rem if s == "R")
    left_sum = sum(e for _, e, s in rem if s == "L")
    assert right_sum == 21 + 33 == 54 and left_sum == 54
    assert left_sum == right_sum
    col49 = lean37["columns"]["49"]["cells"]
    assert len(col49) == 1 and int(col49[0]["cell"]) == base_l
    assert int(col49[0]["exp"]) == exp_l and col49[0]["side"] == "L"
    for prime, counts in lean37["checks"]["prime_exponents"].items():
        assert int(counts["left"]) == int(counts["right"]), (prime, counts)
    # crumb columns of n=37 are not shown in S09; only the pair / column 7 are
    assert len(lean37["crumbs"]) == 7
    assert lean37["crumbs"][0]["exp"] == 73

    d_table = {
        "residues": [0, 1, 2, 3],
        "d": [mod4[r] for r in range(4)],
        "highlight_residue": 2,
        "highlight_d": 1,
        "checked_range": [3, 4000],
    }
    assert d_table["d"] == [0, -1, 1, 0]
    assert mod4[14 % 4] == 1 and mod4[37 % 4] == -1

    data = {
        "source": "video/s09/make_data.py; n=14 and n=37 read from verified "
                  "research/beautiful/explainer/data_n14.json and data_n37.json",
        "d_table": d_table,
        "n14": {
            "n": 14,
            "N": 28,
            "source": lean14["source"],
            "layout": lean14["layout"],
            "initial": {
                "columns": n14["columns"],
                "tray_cells": tray_cells,
                "ladder_O": n14["ladder_O"],
                "ladder_V": n14["ladder_V"],
                "bases": n14["bases"],
                "exponents": n14["exponents"],
                "count_bases": n14["count_bases"],
                "count_exps": n14["count_exps"],
                "d": n14["d"],
            },
            "final": {
                "columns": lean14["columns"],
                "crumbs": crumbs14,
                "bases": final_bases14,
                "exponents": final_exps14,
                "count_bases": len(final_bases14),
                "count_exps": len(final_exps14),
                "tray_removed": 16,
                "tray_remaining": tray_cells[:4],
                "labels": labels14,
            },
            "lhs": lean14["lhs"],
            "rhs": lean14["rhs"],
            "checks": lean14["checks"],
        },
        "n37": {
            "n": 37,
            "N": 74,
            "source": lean37["source"],
            "layout": lean37["layout"],
            "initial": {
                "columns": n37["columns"],
                "ladder_O": n37["ladder_O"],
                "ladder_V": n37["ladder_V"],
                "bases": n37["bases"],
                "exponents": n37["exponents"],
                "count_bases": n37["count_bases"],
                "count_exps": n37["count_exps"],
                "d": n37["d"],
            },
            "final": {
                "columns": lean37["columns"],
                "bases": final_bases37,
                "exponents": final_exps37,
                "count_bases": len(final_bases37),
                "count_exps": len(final_exps37),
                "square_pair": {
                    "base_left": base_l,
                    "exp_left": exp_l,
                    "side_left": str(col49[0]["side"]),
                    "base_right": base_r,
                    "exp_right": exp_r,
                    "side_right": "R",
                    "check": base_l ** exp_l == base_r ** exp_r,
                    "square": base_r ** 2 == base_l,
                    "double": 2 * exp_l == exp_r,
                },
                "equation_tex": f"{base_l}^{{{exp_l}}} = {base_r}^{{{exp_r}}}",
                "identity_tex": f"({base_r}^{{2}})^{{{exp_l}}} = {base_r}^{{{exp_r}}}",
                "col7": {
                    "cells": [
                        {"cell": c, "exp": e, "side": s} for c, e, s in col7_pairs
                    ],
                    "remaining_cells": [c for c, _, _ in rem],
                    "triple": {
                        "cells": [c for c, _, _ in rem],
                        "exps": [
                            {"cell": c, "exp": e, "side": s} for c, e, s in rem
                        ],
                        "left": left_sum,
                        "right": right_sum,
                    },
                },
            },
            "lhs": lean37["lhs"],
            "rhs": lean37["rhs"],
            "checks": lean37["checks"],
        },
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] wrote {OUT}")
    print(f"  d-table: n mod 4 = {d_table['residues']} -> d = {d_table['d']} "
          f"(highlight d = +{d_table['highlight_d']})")
    print(f"  n=14: initial bases {n14['count_bases']} exps {n14['count_exps']} "
          f"d={n14['d']:+d}; tray {tray_cells}; crumbs "
          + ", ".join(f"{c['exp']}{c['side']}->{c['cell']}" for c in crumbs14)
          + f"; final bases {len(final_bases14)} exps {len(final_exps14)}")
    print(f"  n=37: initial bases {n37['count_bases']} exps {n37['count_exps']} "
          f"d={n37['d']:+d}; pair {base_l}^{exp_l} = {base_r}^{exp_r} "
          f"({base_r}^2 = {base_l}, 2*{exp_l} = {exp_r}); column 7 triple "
          f"{right_sum} R = {left_sum} L; final bases 37 exps 37")
    if LEAN_N11.exists():
        n11 = load_lean(LEAN_N11)
        assert int(n11["n"]) == 11 and int(n11["N"]) == 22


if __name__ == "__main__":
    main()
