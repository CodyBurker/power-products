#!/usr/bin/env python3
"""Exact data for S11 -- "One slide makes all the triples".

Everything displayed in the scene is derived here from the verified n = 48
Lean literal research/beautiful/explainer/data_n48.json (exp/example-coins @
a12a6ee, namespace PowerProducts.Example.CoinsRule.N48).  No integer is typed
in by hand: the family

    x_i = a0 + 2i,   y_i = x_i + Delta,   w_i = x_i + y_i

is generated from the layout constants (sigma = a0, Delta) and then checked
against the Lean literals: the three exponents of each triple must be exactly
the exponent set of one of the six triple columns 13, 15, 17, 19, 21, 23, and
the triple family must be the pre-switch order (block 5 is stored by Lean in
its switched order 82 L, 35 R, 47 R -- see S18).

Output: video/s11/data/s11_data.json
"""

from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "data" / "s11_data.json"
LEAN_N48 = ROOT / "research/beautiful/explainer/data_n48.json"


def main() -> None:
    lean = json.loads(LEAN_N48.read_text())
    n = int(lean["n"])
    N = int(lean["N"])
    assert n == 48 and N == 96, (n, N)
    layout = lean["layout"]
    T = int(layout["T"])
    Delta = int(layout["Delta"])
    sigma = int(layout["sigma"])
    ladder_O = [int(x) for x in lean["ladder_O"]]
    ladder_V = [int(x) for x in lean["ladder_V"]]

    # ---- the six triple columns: every 3-cell column (height 3 = a triple)
    triple_cols = sorted(
        int(k) for k, col in lean["columns"].items() if len(col["cells"]) == 3
    )
    assert len(triple_cols) == T == 6, (triple_cols, T)
    assert triple_cols == [13, 15, 17, 19, 21, 23], triple_cols

    # Column base cells from the verified board_roles: base at level j.
    col_bases: dict[int, list[int]] = {}
    for num_str, role in lean["board_roles"].items():
        if role["role"] == "base" and int(role["column"]) in triple_cols:
            col_bases.setdefault(int(role["column"]), []).append(int(num_str))
    for k in triple_cols:
        col_bases[k] = sorted(col_bases[k])
    # bases are k, 2k, 4k at levels 0, 1, 2
    for k in triple_cols:
        assert col_bases[k] == [k, 2 * k, 4 * k], (k, col_bases[k])

    # Column exponent sets from the Lean column literals.
    col_exps: dict[int, list[int]] = {}
    for k in triple_cols:
        cells = lean["columns"][str(k)]["cells"]
        assert [int(c["level"]) for c in cells] == [0, 1, 2]
        col_exps[k] = [int(c["exp"]) for c in cells]

    # ---- family parameters computed from the layout
    a0 = sigma
    # x_i = a0 + o_step * i; find o_step from the data: both x and x+step are in ladder_O
    # ladder_O is consecutive odd numbers 25..95, so the O step is the common
    # difference of the ladder (computed, not assumed).
    o_step = ladder_O[1] - ladder_O[0]
    # ladder V: consecutive numbers differing by 4
    v_step = ladder_V[1] - ladder_V[0]
    assert o_step == 2 and v_step == 4, (o_step, v_step)
    assert o_step * 2 == v_step == 4, (o_step, v_step)
    # w_i = x_i + y_i with y_i = x_i + Delta -> w step = 2 * o_step = v_step
    w_step = 2 * o_step
    assert w_step == v_step

    # Least multiple of 4 (the V step) >= 2T is Delta.
    multiples = [m for m in range(0, 10_000, v_step) if m >= 2 * T]
    assert multiples[0] == Delta, (multiples[0], Delta)
    assert Delta >= 2 * T and Delta % v_step == 0

    triples = []
    for i, k in enumerate(triple_cols):
        x = a0 + o_step * i
        y = x + Delta
        w = x + y
        assert w == (2 * a0 + Delta) + w_step * i
        # pre-switch order: x at level 0 (bottom), w at level 1 (middle), y at level 2 (top)
        assert set(col_exps[k]) == {x, w, y}, (k, col_exps[k], x, w, y)
        # Lean final order: levels 0,1,2 for columns 13..21 equal x,w,y;
        # column 23 is stored switched (82,35,47) -- noted in the script.
        if k == triple_cols[-1]:
            assert col_exps[k] == [w, x, y], (k, col_exps[k])
        else:
            assert col_exps[k] == [x, w, y], (k, col_exps[k])
        # find the matching Lean block (set equality; block 5's order is switched)
        blocks = [
            b for b in lean["blocks_with_final_sides"]
            if b["kind"] == "triple"
            and {int(m["exp"]) for m in b["members_bottom_to_top"]} == {x, w, y}
        ]
        assert len(blocks) == 1, (k, blocks)
        assert x in ladder_O and y in ladder_O and w in ladder_V
        assert x % 2 == 1 and y % 2 == 1 and w % 2 == 0
        torque = -w + 2 * y
        assert torque == Delta == y - x == -(x + y) + 2 * y
        assert -w + 2 * y == -(x + y) + 2 * y
        triples.append({
            "index": i,
            "column": k,
            "bases": [k, 2 * k, 4 * k],
            "x": x,
            "w": w,
            "y": y,
            "sides": ["L", "R", "L"],
            "levels": [0, 1, 2],
            "sum_check": [x, y, w, x + y == w],
            "torque": torque,
            "lean_block": int(blocks[0]["index"]),
            "lean_final_order": [int(m["exp"]) for m in blocks[0]["members_bottom_to_top"]],
            "lean_final_sides": [m["side"] for m in blocks[0]["members_bottom_to_top"]],
            "lean_final_torque": int(blocks[0]["torque"]),
        })

    # consistent family across triples
    xs = [t["x"] for t in triples]
    ys = [t["y"] for t in triples]
    ws = [t["w"] for t in triples]
    assert xs == [a0 + o_step * i for i in range(T)]
    assert ys == [x + Delta for x in xs]
    assert ws == [x + y for x, y in zip(xs, ys)]
    assert all(t["torque"] == Delta for t in triples)

    # ---- what the ladders look like in this scene (a window of the full ladders)
    # O window: 25..47 (x and y for all six triples); V window: 62..82 (w for all six)
    O_show = [m for m in ladder_O if xs[0] <= m <= ys[-1]]
    V_show = [m for m in ladder_V if ws[0] <= m <= ws[-1]]
    assert O_show == list(range(xs[0], ys[-1] + 1, o_step))
    assert V_show == list(range(ws[0], ws[-1] + 1, v_step))
    assert len(O_show) == 2 * T and len(V_show) == T, (len(O_show), len(V_show))
    # the rung index of y is Delta // o_step above x; the rung index of w equals that of x
    rung_gap = Delta // o_step
    assert rung_gap * o_step == Delta

    all_bases = sorted(
        int(num) for num, role in lean["board_roles"].items() if role["role"] == "base"
    )
    all_exps = sorted(
        int(num) for num, role in lean["board_roles"].items() if role["role"] == "exponent"
    )
    assert sorted(all_bases + all_exps) == list(range(1, N + 1))
    # every board base, grouped by column (for the small dimmed columns)
    columns_all: dict[str, list[int]] = {}
    for k in sorted(int(k) for k in lean["columns"]):
        cells = sorted(
            [int(num) for num, role in lean["board_roles"].items()
             if role["role"] == "base" and int(role["column"]) == k]
        )
        columns_all[str(k)] = cells
    # heads (top cell of each column) from board_roles
    column_heights = {k: len(v) for k, v in columns_all.items()}

    lean_blocks = [b for b in lean["blocks_with_final_sides"] if b["kind"] == "triple"]
    assert len(lean_blocks) == T

    data = {
        "source": (
            "video/s11/make_data.py from verified Lean literal "
            "research/beautiful/explainer/data_n48.json (exp/example-coins @ a12a6ee)"
        ),
        "n": n,
        "N": N,
        "T": T,
        "Delta": Delta,
        "sigma": sigma,
        "o_step": o_step,
        "v_step": v_step,
        "w_step": w_step,
        "two_T": 2 * T,
        "least_multiple_of_v_step_ge_2T": Delta,
        "rung_gap": rung_gap,
        "triple_columns": triple_cols,
        "triples": triples,
        "ladder_O": ladder_O,
        "ladder_V": ladder_V,
        "O_show": O_show,
        "V_show": V_show,
        "ladder_O_hidden": [m for m in ladder_O if m not in O_show],
        "ladder_V_hidden": [m for m in ladder_V if m not in V_show],
        "bases": all_bases,
        "exponents": all_exps,
        "columns_all": columns_all,
        "column_heights": column_heights,
        "torques": [t["torque"] for t in triples],
        "equations": [
            f"{t['x']} + {t['y']} = {t['w']}" for t in triples
        ],
    }

    # sanity: totals
    assert len(O_show) + len(data["ladder_O_hidden"]) == len(ladder_O)
    assert len(V_show) + len(data["ladder_V_hidden"]) == len(ladder_V)
    assert len(all_bases) == n and len(all_exps) == n

    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] wrote {OUT}")
    print(f"[data] n={n} N={N} T={T} Delta={Delta} sigma={sigma} "
          f"o_step={o_step} v_step={v_step}")
    for t in triples:
        print(f"  col {t['column']:2d}: {t['x']} + {t['y']} = {t['w']}  "
              f"sides {''.join(t['sides'])}  torque {t['torque']}  "
              f"(Lean block {t['lean_block']}, final order {t['lean_final_order']})")
    print(f"[data] O window {O_show[0]}..{O_show[-1]} ({len(O_show)}), "
          f"V window {V_show[0]}..{V_show[-1]} ({len(V_show)}); "
          f"hidden O={len(data['ladder_O_hidden'])} V={len(data['ladder_V_hidden'])}")


if __name__ == "__main__":
    main()
