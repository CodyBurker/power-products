#!/usr/bin/env python3
"""Exact data for S06 -- "The prime 2 is a torque".

Loads the verified n = 11 literals (research/beautiful/explainer/data_n11.json),
re-derives the lever geometry and every torque from the columns, and writes
video/s06/data/s06_data.json.  Nothing is typed in by hand: cells, sides,
exponents, levels and the twos total are read from the verified file and
checked with exact integer arithmetic.

Torque convention: a chip of exponent e on level j contributes

    + j * e   if its side is L (left side of the equation, blue, pulls down)
    - j * e   if its side is R (right, red, pulls up).

For n = 11: column 3 has torque +4, column 5 has torque -4, column 1 has
torque 0; the grand total is 4 - 4 + 0 = 0.  The count of 2s on each side is
137, matching data_n11.json checks.prime_exponents["2"].
"""

from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN_N11 = ROOT / "research/beautiful/explainer/data_n11.json"
OUT = HERE / "data" / "s06_data.json"


def v2(m: int) -> int:
    j = 0
    while m % 2 == 0:
        m //= 2
        j += 1
    return j


def term(level: int, exp: int, side: str) -> int:
    if side not in ("L", "R"):
        raise ValueError(f"bad side {side!r}")
    return level * exp if side == "L" else -level * exp


def sign(e: int) -> str:
    if e > 0:
        return f"+{e}"
    if e < 0:
        return f"-{abs(e)}"
    return "0"


def main() -> None:
    lean = json.loads(LEAN_N11.read_text())
    n = int(lean["n"])
    N = int(lean["N"])
    assert (n, N) == (11, 22)

    columns = {}
    for k in ("1", "3", "5"):
        raw = lean["columns"][k]
        cells = []
        for c in raw["cells"]:
            cell, level, exp, side = int(c["cell"]), int(c["level"]), int(c["exp"]), c["side"]
            assert cell == int(k) * (2 ** level), (k, c)
            t = term(level, exp, side)
            cells.append({
                "cell": cell, "level": level, "exp": exp, "side": side,
                "term": t,
            })
        total = sum(c["term"] for c in cells)
        assert total == int(raw["torque"]), (k, total, raw["torque"])
        columns[k] = {"cells": cells, "torque": total}
    assert columns["3"]["torque"] == 4
    assert columns["5"]["torque"] == -4
    assert columns["1"]["torque"] == 0

    # Column 3: counts in speaking order: pivot 0, 18 R arm 1 (-18), 11 L arm 2 (+22).
    c3 = columns["3"]["cells"]
    assert [(c["cell"], c["exp"], c["side"], c["level"], c["term"]) for c in c3] == [
        (3, 7, "L", 0, 0),
        (6, 18, "R", 1, -18),
        (12, 11, "L", 2, 22),
    ]
    c3_cum = []
    running = 0
    for c in c3:
        running += c["term"]
        c3_cum.append(running)
    assert c3_cum == [0, -18, 4]

    c5 = columns["5"]["cells"]
    assert [(c["cell"], c["exp"], c["side"], c["level"], c["term"]) for c in c5] == [
        (5, 9, "R", 0, 0),
        (10, 22, "L", 1, 22),
        (20, 13, "R", 2, -26),
    ]
    c5_cum = []
    running = 0
    for c in c5:
        running += c["term"]
        c5_cum.append(running)
    assert c5_cum == [0, 22, -4]

    # Column 1: 14 at the pivot (level 0, zero torque) and four upper cells:
    # 17 R arm 1, 15 L arm 2, 21 L arm 3, 19 R arm 4: -17 + 30 + 63 - 76 = 0.
    c1 = columns["1"]["cells"]
    assert [(c["cell"], c["exp"], c["side"], c["level"], c["term"]) for c in c1] == [
        (1, 14, "L", 0, 0),
        (2, 17, "R", 1, -17),
        (4, 15, "L", 2, 30),
        (8, 21, "L", 3, 63),
        (16, 19, "R", 4, -76),
    ]
    c1_upper = c1[1:]
    c1_cum = []
    running = 0
    for c in c1_upper:
        running += c["term"]
        c1_cum.append(running)
    assert c1_cum == [-17, 13, 76, 0]
    assert sum(c["term"] for c in c1_upper) == 0
    assert c1[0]["exp"] == 14 and c1[0]["term"] == 0

    # Grand total: +4 - 4 + 0 = 0.
    grand_terms = [columns["3"]["torque"], columns["5"]["torque"], columns["1"]["torque"]]
    assert grand_terms == [4, -4, 0]
    assert sum(grand_terms) == 0

    # The worked example 12 = 3 * 2 * 2: level 2, exponent 11 -> 2 * 11 = 22 twos.
    c12 = next(c for c in c3 if c["cell"] == 12)
    assert (c12["level"], c12["exp"], c12["side"]) == (2, 11, "L")
    val12 = v2(c12["cell"])
    assert val12 == c12["level"] == 2
    assert val12 * c12["exp"] == 22
    # 3 -> 6 -> 12 takes two doublings.
    assert [3, 6, 12] == [3 << j for j in range(3)]
    assert [v2(m) for m in (3, 6, 12)] == [0, 1, 2]

    # Exact count of 2s on each side from the verified solution (lhs, rhs).
    lhs = [(int(b), int(e)) for b, e in lean["lhs"]]
    rhs = [(int(b), int(e)) for b, e in lean["rhs"]]
    twos_l = sum(v2(b) * e for b, e in lhs)
    twos_r = sum(v2(b) * e for b, e in rhs)
    checks = lean["checks"]["prime_exponents"]["2"]
    assert twos_l == twos_r == 137 == int(checks["left"]) == int(checks["right"])

    # Every number 1..22 is used once (bases on the board, exponents on badges).
    bases = sorted(b for b, _ in lhs + rhs)
    exps = sorted(e for _, e in lhs + rhs)
    assert sorted(bases + exps) == list(range(1, N + 1))
    assert sorted(c["cell"] for k in ("1", "3", "5") for c in columns[k]["cells"]) == bases
    assert sorted(c["exp"] for k in ("1", "3", "5") for c in columns[k]["cells"]) == exps

    data = {
        "source": (
            "exact arithmetic (video/s06/make_data.py) from the verified "
            "n = 11 literal research/beautiful/explainer/data_n11.json"
        ),
        "n": n,
        "N": N,
        "convention": "torque(level j, exponent e, side) = +j*e if L (blue, down), -j*e if R (red, up)",
        "columns": columns,
        "counters": {
            "3": {"cumulative": c3_cum, "torque": columns["3"]["torque"]},
            "5": {"cumulative": c5_cum, "torque": columns["5"]["torque"]},
            "1": {"upper_cumulative": c1_cum, "pivot_exp": c1[0]["exp"],
                  "torque": columns["1"]["torque"]},
        },
        "steps_3_6_12": {
            "cells": [3, 6, 12],
            "doublings": [0, 1, 2],
            "cell12": {
                "level": c12["level"], "exp": c12["exp"], "side": c12["side"],
                "val2": val12, "twos": val12 * c12["exp"],
            },
        },
        "twos": {"left": twos_l, "right": twos_r},
        "grand": {"terms": grand_terms, "sum": sum(grand_terms)},
        "bases": bases,
        "exponents": exps,
        "tokens": sorted(bases + exps),
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] wrote {OUT}")
    print(f"[data] column torques: 3 -> {sign(columns['3']['torque'])}, "
          f"5 -> {sign(columns['5']['torque'])}, 1 -> {sign(columns['1']['torque'])}; "
          f"grand {grand_terms} sum {sum(grand_terms)}")
    print(f"[data] column 3 cumulative {c3_cum}; column 5 cumulative {c5_cum}; "
          f"column 1 upper cumulative {c1_cum}")
    print(f"[data] 12 = 3*2^2, 12^11 -> {val12}*{c12['exp']} = {val12 * c12['exp']} twos; "
          f"side counts 2: {twos_l}/{twos_r}")


if __name__ == "__main__":
    main()
