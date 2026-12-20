#!/usr/bin/env python3
"""Exact data for S10 -- "Which tiles do the columns need?".

Every number comes from the verified Lean literal files under
research/beautiful/explainer/ (data_n48.json and data_n11.json) or is derived
from them by exact integer arithmetic.  Nothing is typed in by hand.

What is computed here
---------------------
* n = 48 board: columns 1, 3, ..., 23 hold 48 base cells; ladders O (36 rungs,
  25 ... 95) and V (12 rungs, 50 ... 94) hold the other 48 numbers; together
  they are exactly 1 .. 96 once each.
* Head-tile decomposition by column height:
    height 3 -> one triple (cols 13, 15, 17, 19, 21, 23)
    height 4 -> one quad   (cols 7, 9, 11)
    height 5 -> one five   (col 5)
    height 6 -> one six    (col 3)
    height 7 -> column 1: top quad on cells 8, 16, 32, 64 + tray cells 1, 2, 4
  Counts must match data_n48.json layout: T = 6, F = 1, H = 1.
* n = 11 illustration: four neighbouring exponents 15, 17, 19, 21 from the
  verified ladder_O, with 15 + 21 = 17 + 19 = 36; the same four numbers are
  base cells (level 0) of columns 15, 17, 19, 21 in the n = 48 board.
* Ladder ranges: O 25 .. 95 (36 rungs), V 50 .. 94 (12 rungs).
"""

from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXPLAINER = ROOT / "research/beautiful/explainer"
OUT = HERE / "data" / "s10_data.json"
N48_LEAN = EXPLAINER / "data_n48.json"
N11_LEAN = EXPLAINER / "data_n11.json"


def odd_level(m: int) -> tuple[int, int]:
    j = 0
    while m % 2 == 0:
        m //= 2
        j += 1
    return m, j


def main() -> None:
    d48 = json.loads(N48_LEAN.read_text())
    d11 = json.loads(N11_LEAN.read_text())

    n, N = int(d48["n"]), int(d48["N"])
    assert (n, N) == (48, 96), (n, N)
    assert d11["n"] == 11 and d11["N"] == 22

    # ---- board conservation from the verified file --------------------------
    col_keys = sorted(int(k) for k in d48["columns"])
    expected_keys = list(range(1, 24, 2))
    assert col_keys == expected_keys, col_keys
    col_cells: dict[int, list[int]] = {}
    for k, v in d48["columns"].items():
        k = int(k)
        cells = [int(c["cell"]) for c in v["cells"]]
        assert cells == sorted(cells)
        assert cells == [k * (2 ** j) for j in range(len(cells))], (k, cells)
        levels = [int(c["level"]) for c in v["cells"]]
        assert levels == list(range(len(cells))), (k, levels)
        col_cells[int(k)] = cells

    ladder_O = [int(x) for x in d48["ladder_O"]]
    ladder_V = [int(x) for x in d48["ladder_V"]]
    assert ladder_O == list(range(25, 96, 2)), ladder_O
    assert ladder_V == list(range(50, 95, 4)), ladder_V
    all_nums = sorted(m for cells in col_cells.values() for m in cells) + ladder_O + ladder_V
    assert sorted(all_nums) == list(range(1, N + 1)), "n=48 board is not a permutation of 1..96"
    assert len(all_nums) == len(set(all_nums)) == N

    heights = {str(k): len(v) for k, v in col_cells.items()}
    expected_heights = {str(k): {1: 7, 3: 6, 5: 5, 7: 4, 9: 4, 11: 4}.get(k, 3)
                        for k in expected_keys}
    assert heights == expected_heights, (heights, expected_heights)
    assert len(ladder_O) == 36 and len(ladder_V) == 12
    assert len(ladder_O) + len(ladder_V) + sum(len(v) for v in col_cells.values()) == N

    # ---- head-tile decomposition --------------------------------------------
    triples, quads, fives, sixes = [], [], [], []
    tray_cells: list[int] = []
    col1_quad_cells: list[int] = []
    columns_meta = []
    for k in col_keys:
        cells = col_cells[k]
        h = len(cells)
        if k == 1:
            assert h == 7
            tray_cells = cells[:3]
            col1_quad_cells = cells[3:]
            assert tray_cells == [1, 2, 4] and col1_quad_cells == [8, 16, 32, 64]
            assert [int(c["cell"]) for c in d48["columns"]["1"]["cells"][:3]] == tray_cells
            head = {"kind": "tray", "levels": [0, 1, 2], "cells": tray_cells,
                    "quad_levels": [3, 4, 5, 6], "quad_cells": col1_quad_cells}
            quads.append({"column": 1, "levels": [3, 4, 5, 6], "cells": col1_quad_cells})
        elif h == 3:
            triples.append({"column": k, "levels": [0, 1, 2], "cells": cells})
            head = {"kind": "triple", "levels": [0, 1, 2], "cells": cells}
        elif h == 4:
            quads.append({"column": k, "levels": [0, 1, 2, 3], "cells": cells})
            head = {"kind": "quad", "levels": [0, 1, 2, 3], "cells": cells}
        elif h == 5:
            fives.append({"column": k, "levels": [0, 1, 2, 3, 4], "cells": cells})
            head = {"kind": "five", "levels": [0, 1, 2, 3, 4], "cells": cells}
        elif h == 6:
            sixes.append({"column": k, "levels": [0, 1, 2, 3, 4, 5], "cells": cells})
            head = {"kind": "six", "levels": [0, 1, 2, 3, 4, 5], "cells": cells}
        else:
            raise SystemExit(f"unexpected column height {h} in column {k}")
        columns_meta.append({
            "column": k, "height": h, "cells": cells,
            "head": head, "triple_cells": cells if k >= 13 else [],
        })

    layout = d48["layout"]
    assert layout["T"] == len(triples) == 6, (layout["T"], len(triples))
    assert layout["F"] == len(fives) == 1, (layout["F"], len(fives))
    assert layout["H"] == len(sixes) == 1, (layout["H"], len(sixes))
    assert layout["d"] == 0
    assert [t["column"] for t in triples] == [13, 15, 17, 19, 21, 23]
    assert [f["column"] for f in fives] == [5]
    assert [s["column"] for s in sixes] == [3]
    assert [q["column"] for q in quads] == [1, 7, 9, 11], quads
    assert sorted(tray_cells) == [1, 2, 4]
    assert len(quads) == 4

    # ---- n = 11 illustration: four neighbouring exponents -------------------
    exps11 = sorted(int(e) for _, e in d11["lhs"] + d11["rhs"])
    bases11 = sorted(int(b) for b, _ in d11["lhs"] + d11["rhs"])
    assert sorted(exps11 + bases11) == list(range(1, 23))
    for m in (15, 17, 19, 21):
        assert m in exps11 and m in d11["ladder_O"], m
    assert d11["ladder_O"] == [7, 9, 11, 13, 15, 17, 19, 21]
    outside = 15 + 21
    inside = 17 + 19
    assert outside == inside == 36
    # The same four are bases (level 0) of columns 15, 17, 19, 21 in n = 48.
    for m in (15, 17, 19, 21):
        assert col_cells[m][0] == m
        assert m in col_cells

    data = {
        "source": ("verified Lean literals data_n48.json / data_n11.json, "
                   "re-checked exactly by video/s10/make_data.py"),
        "n": n, "N": N,
        "layout": {"T": layout["T"], "F": layout["F"], "H": layout["H"], "d": layout["d"]},
        "columns": columns_meta,
        "heights": heights,
        "triples": triples,
        "fives": fives,
        "sixes": sixes,
        "quads": quads,
        "tray_cells": tray_cells,
        "ladder_O": ladder_O,
        "ladder_V": ladder_V,
        "ladder_ranges": {"O": [ladder_O[0], ladder_O[-1]], "V": [ladder_V[0], ladder_V[-1]]},
        "n11_quad": {
            "numbers": [15, 17, 19, 21],
            "outside": [15, 21], "inside": [17, 19],
            "outside_sum": outside, "inside_sum": inside,
            "source": "data_n11.json ladder_O (four neighbouring exponents)",
        },
        "counts": {
            "triples": len(triples), "five": len(fives), "six": len(sixes),
            "quads": len(quads), "tray_cells": len(tray_cells),
        },
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] wrote {OUT}")
    print(f"[data] n=48 N=96: columns {len(col_keys)} (48 base cells), "
          f"ladders O={len(ladder_O)} V={len(ladder_V)} -> 1..96 once each")
    print(f"[data] heads: triples {len(triples)} {[t['column'] for t in triples]}, "
          f"five {len(fives)} {[f['column'] for f in fives]}, "
          f"six {len(sixes)} {[s['column'] for s in sixes]}, "
          f"quads {len(quads)} {[q['column'] for q in quads]}, tray {tray_cells}")
    print(f"[data] n=11 quad 15+21 = 17+19 = {outside}; ladder ranges "
          f"O {ladder_O[0]}..{ladder_O[-1]}, V {ladder_V[0]}..{ladder_V[-1]}")


if __name__ == "__main__":
    main()
