#!/usr/bin/env python3
"""Exact reference data for S22 -- "What feels inevitable, and what is still a list".

Every displayed integer in the scene is derived here from the verified files in
research/beautiful/explainer/ (data_n11.json, data_n3.json, data_room_n4096.json)
or computed by exact integer arithmetic from them.  Nothing is typed in by hand.

What is computed:
  * the two 66-digit products of the n = 11 solution (equal; digit count 66);
  * the prime tallies 3: 18 = 18 and 5: 22 = 22 (exact factor counts of both sides);
  * column 3's lever: cells (level, exponent, side), signed sum 0, torque +4;
    after sliding the tile up one level, the torque is unchanged (+4);
  * the three column torques 4, -4, 0 and their grand sum 0;
  * the S20 range split: 4096 is the boundary (from data_room_n4096), the small
    range runs 3..4095 and has 4095 - 3 + 1 = 4093 checked certificates.

This is exact arithmetic, re-checked by qa_check.py before delivery.
"""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXPLAINER = ROOT / "research/beautiful/explainer"
OUT = HERE / "data" / "s22_data.json"


def factor(n: int) -> Counter:
    f: Counter = Counter()
    q = 2
    while q * q <= n:
        while n % q == 0:
            f[q] += 1
            n //= q
        q += 1
    if n > 1:
        f[n] += 1
    return f


def side_prime_counts(pairs) -> Counter:
    out: Counter = Counter()
    for b, e in pairs:
        for p, k in factor(b).items():
            out[p] += k * e
    return out


def main() -> None:
    d11 = json.loads((EXPLAINER / "data_n11.json").read_text())
    d3 = json.loads((EXPLAINER / "data_n3.json").read_text())
    droom = json.loads((EXPLAINER / "data_room_n4096.json").read_text())

    n = int(d11["n"])
    N = int(d11["N"])
    assert n == 11 and N == 22, (n, N)
    lhs = sorted((int(b), int(e)) for b, e in d11["lhs"])   # display order: by base
    rhs = sorted((int(b), int(e)) for b, e in d11["rhs"])
    used = sorted([b for b, _ in lhs + rhs] + [e for _, e in lhs + rhs])
    assert used == list(range(1, N + 1)), "n = 11 solution is not a permutation of 1..22"
    bases = sorted(b for b, _ in lhs + rhs)
    exps = sorted(e for _, e in lhs + rhs)
    assert sorted(bases + exps) == used

    lp = 1
    for b, e in lhs:
        lp *= b ** e
    rp = 1
    for b, e in rhs:
        rp *= b ** e
    assert lp == rp, "n = 11 products are not equal"
    digits = len(str(lp))
    assert digits == int(d11["checks"]["product_digits"]) == 66

    cl = side_prime_counts(lhs)
    cr = side_prime_counts(rhs)
    assert cl == cr
    tallies = {}
    for p in (3, 5, 2):
        chk = d11["checks"]["prime_exponents"][str(p)]
        assert cl[p] == int(chk["left"]) and cr[p] == int(chk["right"])
        tallies[str(p)] = {"left": int(cl[p]), "right": int(cr[p])}
    assert tallies["3"] == {"left": 18, "right": 18}
    assert tallies["5"] == {"left": 22, "right": 22}
    assert tallies["2"] == {"left": 137, "right": 137}

    # ---- column 3 lever -----------------------------------------------------
    col3_raw = d11["columns"]["3"]
    cells = sorted(
        (
            {
                "cell": int(c["cell"]),
                "level": int(c["level"]),
                "exp": int(c["exp"]),
                "side": c["side"],
            }
            for c in col3_raw["cells"]
        ),
        key=lambda c: c["level"],
    )
    sign = {"L": 1, "R": -1}
    signed_sum = sum(sign[c["side"]] * c["exp"] for c in cells)
    torque = sum(c["level"] * sign[c["side"]] * c["exp"] for c in cells)
    assert signed_sum == int(col3_raw["signed_sum"]) == 0
    assert torque == int(col3_raw["torque"]) == 4
    contributions = [c["level"] * sign[c["side"]] * c["exp"] for c in cells]
    assert sum(contributions) == torque
    # Slide the whole tile up one level: every arm grows by 1.
    slid = [dict(c, level=c["level"] + 1) for c in cells]
    slid_contributions = [
        c["level"] * sign[c["side"]] * c["exp"] for c in slid
    ]
    slid_torque = sum(slid_contributions)
    assert slid_torque == torque, "sliding a zero-sum tile changed its torque"
    # Direct identity: torque gain = signed sum = 0.
    assert slid_torque - torque == signed_sum

    # ---- all three column torques ------------------------------------------
    col_torques = {}
    column_cells = {}
    for k in ("1", "3", "5"):
        cc = d11["columns"][k]
        column_cells[k] = [
            {
                "cell": int(c["cell"]),
                "level": int(c["level"]),
                "exp": int(c["exp"]),
                "side": c["side"],
            }
            for c in cc["cells"]
        ]
        calc = sum(
            int(c["level"]) * sign[c["side"]] * int(c["exp"]) for c in cc["cells"]
        )
        assert calc == int(cc["torque"]), (k, calc, cc["torque"])
        col_torques[k] = calc
    assert [col_torques[k] for k in ("3", "5", "1")] == [4, -4, 0]
    assert sum(col_torques.values()) == 0

    # ---- S20 range split ----------------------------------------------------
    boundary = int(droom["n"])
    min_n = int(d3["n"])
    assert boundary == 4096 and min_n == 3
    max_small = boundary - 1                   # 4095
    cert_count = max_small - min_n + 1         # 4095 - 3 + 1 = 4093
    assert max_small == 4095 and cert_count == 4093
    assert min_n <= max_small < boundary

    data = {
        "source": (
            "exact integer arithmetic (video/s22/make_data.py) from "
            "research/beautiful/explainer/data_n11.json, data_n3.json, "
            "data_room_n4096.json; n = 11 is LEAN literals (exp/example-coins @ a12a6ee)"
        ),
        "n11": {
            "n": n,
            "N": N,
            "lhs": [list(p) for p in lhs],
            "rhs": [list(p) for p in rhs],
            "bases": bases,
            "exponents": exps,
            "product_digits": digits,
            "prime_tallies": tallies,
            "column3": {
                "cells": cells,
                "signed_sum": signed_sum,
                "torque": torque,
                "contributions": contributions,
                "slid_cells": slid,
                "slid_contributions": slid_contributions,
                "slid_torque": slid_torque,
            },
            "column_torques": col_torques,
            "column_cells": column_cells,
            "torque_order": ["3", "5", "1"],
            "total_torque": sum(col_torques.values()),
        },
        "ranges": {
            "min_n": min_n,
            "max_small": max_small,
            "boundary": boundary,
            "cert_count": cert_count,
            "cert_count_formula": "boundary - 1 - min_n + 1",
        },
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] n=11 products equal, {digits} digits; tallies 3:18=18, 5:22=22, 2:137=137")
    print(f"[data] column 3 cells {[(c['level'], c['exp'], c['side']) for c in cells]}")
    print(f"[data] column 3 torque {torque} = {contributions}; after slide "
          f"{slid_torque} = {slid_contributions}")
    print(f"[data] column torques 3,5,1 = {[col_torques[k] for k in ('3', '5', '1')]}, "
          f"total {sum(col_torques.values())}")
    print(f"[data] ranges {min_n}..{max_small} ({cert_count} certificates) | >= {boundary}")
    print(f"[data] wrote {OUT}")


if __name__ == "__main__":
    main()
