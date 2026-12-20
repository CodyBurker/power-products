#!/usr/bin/env python3
"""Exact combinatorial data for S07 -- "Tiles can slide and flip".

Everything S07 displays is derived here from the verified Lean literal file
research/beautiful/explainer/data_n11.json (exp/example-coins @ a12a6ee):

  * column 3 of the n = 11 solution is the tile: exponents 7 (L), 18 (R),
    11 (L) at levels 0, 1, 2; signed sum 7 - 18 + 11 = 0; torque +4;
  * sliding the tile up one level adds 1 to every arm: torque stays +4 for
    shifts 0, 1, 2;
  * flipping swaps left and right: signed sum stays 0, torque becomes -4;
  * the ghost column has six cells (3 real cells 3, 6, 12 plus three
    illustrative cells) so the tile can be shown at levels 2..4.

This file is exact integer arithmetic re-checked in ``qa_check.py`` before
delivery; the n = 11 values are cross-checked against data_n11.json here.
"""

from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "data" / "s07_data.json"
LEAN_N11 = ROOT / "research/beautiful/explainer/data_n11.json"

SIGN = {"L": 1, "R": -1}
GHOST_EXTRA = 3  # illustrative cells above the three real cells of column 3
SLIDES = 2      # two one-level slides are shown


def signed_sum(rows, flipped=False) -> int:
    total = 0
    for r in rows:
        sign = SIGN[r["side"]]
        if flipped:
            sign = -sign
        total += sign * int(r["exp"])
    return total


def torque(rows, shift=0, flipped=False) -> int:
    total = 0
    for r in rows:
        sign = SIGN[r["side"]]
        if flipped:
            sign = -sign
        total += (int(r["level"]) + shift) * sign * int(r["exp"])
    return total


def column_rows(raw_col):
    rows = []
    for cell in raw_col["cells"]:
        rows.append({
            "cell": int(cell["cell"]),
            "level": int(cell["level"]),
            "exp": int(cell["exp"]),
            "side": str(cell["side"]),
        })
    rows.sort(key=lambda r: r["level"])
    return rows


def main() -> None:
    lean = json.loads(LEAN_N11.read_text())
    assert int(lean["n"]) == 11 and int(lean["N"]) == 22, "expected n=11, N=22"
    assert set(lean["columns"]) == {"1", "3", "5"}, lean["columns"].keys()

    columns = {}
    bases = []
    exps = []
    for k in ("1", "3", "5"):
        rows = column_rows(lean["columns"][k])
        ssum = signed_sum(rows)
        tq = torque(rows)
        assert ssum == int(lean["columns"][k]["signed_sum"]), (k, ssum)
        assert tq == int(lean["columns"][k]["torque"]), (k, tq)
        columns[k] = {
            "cells": rows,
            "signed_sum": ssum,
            "torque": tq,
        }
        bases.extend(r["cell"] for r in rows)
        exps.extend(r["exp"] for r in rows)

    assert sorted(bases) == [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20], bases
    assert sorted(bases + exps) == list(range(1, 23)), "columns are not 1..22 once"
    assert len(bases) == 11 and len(exps) == 11

    rows = columns["3"]["cells"]
    assert [r["cell"] for r in rows] == [3, 6, 12], rows
    assert [r["level"] for r in rows] == [0, 1, 2], rows
    assert [r["exp"] for r in rows] == [7, 18, 11], rows
    assert [r["side"] for r in rows] == ["L", "R", "L"], rows

    s0 = signed_sum(rows)
    assert s0 == 0, s0
    left_exps = [r["exp"] for r in rows if r["side"] == "L"]
    right_exps = [r["exp"] for r in rows if r["side"] == "R"]
    left_gain = sum(left_exps)
    right_gain = sum(right_exps)
    assert left_exps == [7, 11] and right_exps == [18], (left_exps, right_exps)
    assert left_gain == right_gain == 18, (left_gain, right_gain)
    assert left_gain - right_gain == s0 == 0

    slide_torques = {str(s): torque(rows, shift=s) for s in range(0, SLIDES + 1)}
    assert all(v == columns["3"]["torque"] == 4 for v in slide_torques.values()), slide_torques
    slide_terms = {
        str(s): [
            {"level": r["level"] + s, "exp": r["exp"], "side": r["side"]}
            for r in rows
        ]
        for s in range(0, SLIDES + 1)
    }

    flip_sum = signed_sum(rows, flipped=True)
    flip_torque = torque(rows, shift=SLIDES, flipped=True)
    flip_torque_at_zero = torque(rows, shift=0, flipped=True)
    assert flip_sum == 0, flip_sum
    assert flip_torque_at_zero == -columns["3"]["torque"] == -4, flip_torque_at_zero
    assert flip_torque == -4, flip_torque

    real_cells = len(rows)
    ghost_height = real_cells + GHOST_EXTRA
    max_level = rows[-1]["level"] + SLIDES
    assert max_level == 4 < ghost_height == 6
    # Column-3 cell values double at every level: 3, 6, 12, 24, 48, 96.
    ghost_cells = [rows[0]["cell"] * (2 ** k) for k in range(ghost_height)]
    assert ghost_cells[:real_cells] == [r["cell"] for r in rows]
    assert ghost_cells == [3, 6, 12, 24, 48, 96], ghost_cells

    data = {
        "source": (
            "derived from research/beautiful/explainer/data_n11.json "
            f"({lean['source']['branch']} @ {lean['source']['commit']}); "
            "exact integer arithmetic in video/s07/make_data.py"
        ),
        "n": 11,
        "N": 22,
        "tile": {
            "column": 3,
            "cells": rows,
            "exps": [r["exp"] for r in rows],
            "sides": [r["side"] for r in rows],
            "levels": [r["level"] for r in rows],
            "signed_sum": s0,
            "torque": columns["3"]["torque"],
            "left_exps": left_exps,
            "right_exps": right_exps,
            "left_gain": left_gain,
            "right_gain": right_gain,
            "gain_per_slide": left_gain - right_gain,
            "slides_shown": SLIDES,
            "slide_torques": slide_torques,
            "slide_terms": slide_terms,
            "flip_signed_sum": flip_sum,
            "flip_torque": flip_torque,
            "flip_terms": [
                {"level": r["level"] + SLIDES, "exp": r["exp"],
                 "side": "R" if r["side"] == "L" else "L"}
                for r in rows
            ],
            "real_cells": real_cells,
            "ghost_extra": GHOST_EXTRA,
            "ghost_height": ghost_height,
            "ghost_cells": ghost_cells,
            "max_level_after_slides": max_level,
        },
        "columns": columns,
        "bases": sorted(bases),
        "exponents": sorted(exps),
        "numbers": list(range(1, 23)),
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] wrote {OUT}")
    print(f"[data] tile exps={data['tile']['exps']} sides={data['tile']['sides']} "
          f"sum={s0} torque={data['tile']['torque']}")
    print(f"[data] slide torques={slide_torques}; flip torque={flip_torque}; "
          f"left gain {left_gain} = right gain {right_gain}")
    print(f"[data] ghost cells={ghost_cells} (height {ghost_height}, "
          f"max level after {SLIDES} slides = {max_level})")


if __name__ == "__main__":
    main()
