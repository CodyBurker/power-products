#!/usr/bin/env python3
"""Exact combinatorial data for S13 -- "Coins and crumbs" (n = 48, inset n = 11).

Everything is derived from the verified Lean-literal files

    research/beautiful/explainer/data_n48.json   (n = 48 example, exp/example-coins @ a12a6ee)
    research/beautiful/explainer/data_n11.json   (n = 11 example, same commit)

and re-checked here with exact integer arithmetic.  No displayed integer is
typed in by hand: free runs, coins, leftovers, the domino quad, crumbs, tray
cells, the n = 11 coin and the generic O-coin order cycle are all computed.

Output: video/s13/data/s13_data.json
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXPLAINER = ROOT / "research/beautiful/explainer"
OUT = HERE / "data/s13_data.json"


def odd_part(m: int) -> tuple[int, int]:
    j = 0
    while m % 2 == 0:
        m //= 2
        j += 1
    return m, j


def runs_of(numbers: list[int], step: int) -> list[list[int]]:
    """Maximal runs of consecutive ladder members (difference == step)."""
    if not numbers:
        return []
    nums = sorted(numbers)
    runs = [[nums[0]]]
    for m in nums[1:]:
        if m - runs[-1][-1] == step:
            runs[-1].append(m)
        else:
            runs.append([m])
    return runs


def block_torque(blk: list[dict]) -> int:
    return sum(i * (m["exp"] if m["side"] == "L" else -m["exp"])
               for i, m in enumerate(blk))


def coin_orders() -> dict:
    """All torque-0/±6/±8/±10 orders of a generic O-coin.

    A generic O-coin is x, x+2, x+4, x+6 at levels 0..3 with element sides
    (+,-,-,+) = (L,R,R,L) (and all swapped for the negative torques).  For a
    permutation perm[k] = level of element x+2k, the torque is

        sum_k level_k * sign_k * (x + 2k).

    We keep only permutations where the x coefficient is zero (so the torque is
    independent of x); the constant term is then an integer in {0, ±6, ±8, ±10}.
    """
    vals = [0, 2, 4, 6]            # x+2k minus x
    base_signs = [1, -1, -1, 1]    # L, R, R, L
    solutions: dict[int, list[tuple[int, ...]]] = {}
    for perm in itertools.permutations(range(4)):
        xcoef = sum(perm[k] * base_signs[k] for k in range(4))
        if xcoef != 0:
            continue
        const = sum(perm[k] * base_signs[k] * vals[k] for k in range(4))
        solutions.setdefault(const, []).append(perm)
    for t in solutions:
        solutions[t].sort()
    # x cancels exactly for every stored order; torques are the expected set.
    assert set(solutions) == {0, 6, 8, 10, -6, -8, -10}, sorted(solutions)
    # For a positive torque use the lexicographically smallest positive-side
    # order; for a negative torque swap every side of the matching positive one.
    pos_perm = {t: solutions[t][0] for t in (0, 6, 8, 10, -6, -8, -10) if t >= 0}
    # canonical zero order from the MANIM_PLAN: (1,0,3,2)
    assert (1, 0, 3, 2) in solutions[0]
    pos_perm[0] = (1, 0, 3, 2)
    for t in (6, 8, 10):
        assert len(solutions[t]) == 1, (t, solutions[t])
    positive_sides = ["L", "R", "R", "L"]
    negative_sides = ["R", "L", "L", "R"]
    cycle_vals = [0, 6, 8, 10, -6, -8, -10]
    cycle = []
    for t in cycle_vals:
        src = abs(t)
        levels = list(pos_perm[src])
        sides = list(positive_sides if t >= 0 else negative_sides)
        # recompute the constant to assert the stored torque is exact
        calc = sum(levels[k] * (1 if sides[k] == "L" else -1) * vals[k]
                   for k in range(4))
        assert calc == t, (t, calc, levels, sides)
        assert sum(levels[k] * (1 if sides[k] == "L" else -1) for k in range(4)) == 0
        assert sum(1 if s == "L" else -1 for s in sides) == 0
        cycle.append({
            "torque": t,
            "levels": levels,       # levels[k] = level of symbol x+2k
            "sides": sides,         # sides[k] = side of symbol x+2k
        })
    # Verify the cycle hits exactly the six nonzero meters in order.
    assert [c["torque"] for c in cycle] == [0, 6, 8, 10, -6, -8, -10]
    return {
        "symbols": ["x", "x+2", "x+4", "x+6"],
        "base_sides": positive_sides,
        "cycle": cycle,
    }


def main() -> None:
    n48 = json.loads((EXPLAINER / "data_n48.json").read_text())
    n11 = json.loads((EXPLAINER / "data_n11.json").read_text())

    n, N = int(n48["n"]), int(n48["N"])
    assert (n, N) == (48, 96)
    assert int(n11["n"]) == 11 and int(n11["N"]) == 22

    ladder_O = [int(x) for x in n48["ladder_O"]]
    ladder_V = [int(x) for x in n48["ladder_V"]]
    assert ladder_O == list(range(25, 96, 2))
    assert ladder_V == list(range(50, 95, 4))
    ladder_set = set(ladder_O) | set(ladder_V)

    # Base cells (columns 1,3,...,23) straight from the verified columns map.
    column_keys = sorted(int(k) for k in n48["columns"])
    base_cells = {}
    for k in column_keys:
        for c in n48["columns"][str(k)]["cells"]:
            m = int(c["cell"])
            assert m not in ladder_set, (m, "base cell on ladder")
            assert str(m) in n48["board_roles"]
            assert n48["board_roles"][str(m)]["role"] == "base"
            assert int(n48["board_roles"][str(m)]["column"]) == k
            assert int(n48["board_roles"][str(m)]["level"]) == int(c["level"])
            base_cells[str(m)] = {"column": k, "level": int(c["level"])}
    assert sorted(int(m) for m in base_cells) == sorted(set(range(1, N + 1)) - ladder_set)
    assert len(base_cells) == n
    for m in ladder_O:
        assert n48["board_roles"][str(m)]["role"] == "exponent"
        assert n48["board_roles"][str(m)]["ladder"] == "O"
    for m in ladder_V:
        assert n48["board_roles"][str(m)]["role"] == "exponent"
        assert n48["board_roles"][str(m)]["ladder"] == "V"

    blocks = n48["blocks_with_final_sides"]
    kinds = [b["kind"] for b in blocks]
    assert kinds[:6] == ["triple"] * 6 and kinds[6] == "five" and kinds[7] == "six"
    used_blocks = blocks[:8]
    used = {int(m["exp"]) for b in used_blocks for m in b["members_bottom_to_top"]}
    used_O = sorted(x for x in used if x in ladder_O)
    used_V = sorted(x for x in used if x in ladder_V)
    free_O = sorted(set(ladder_O) - used)
    free_V = sorted(set(ladder_V) - used)
    free = set(free_O) | set(free_V)
    assert not (set(ladder_O) & set(ladder_V))

    free_runs = {
        "O": runs_of(free_O, 2),
        "V": runs_of(free_V, 4),
    }
    # Structural checks of the shed rule on the n = 48 ladders.
    assert free_runs["O"] == [[55, 57], list(range(69, 96, 2))], free_runs
    assert free_runs["V"] == [[58], [90, 94]], free_runs
    for lad, runs in free_runs.items():
        for run in runs:
            rem = len(run) % 4
            assert rem <= 3, (lad, run)

    # Coins: blocks 9, 10, 11 (kind coin); chunks of four from the bottom of the
    # long O run, leaving its top two members.
    coin_blocks = [b for b in blocks if b["kind"] == "coin"]
    assert len(coin_blocks) == 3
    coin_blocks.sort(key=lambda b: min(m["exp"] for m in b["members_bottom_to_top"]))
    long_run = free_runs["O"][1]
    coins = []
    for i, b in enumerate(coin_blocks):
        chunk = long_run[i * 4:(i + 1) * 4]
        members = [int(m["exp"]) for m in b["members_bottom_to_top"]]
        assert sorted(members) == chunk, (members, chunk)
        assert block_torque(b["members_bottom_to_top"]) == int(b["torque"])
        assert int(b["signed_sum"]) == 0
        coins.append({
            "block_index": int(b["index"]),
            "members_bottom_to_top": [
                {"exp": int(m["exp"]), "side": str(m["side"])}
                for m in b["members_bottom_to_top"]
            ],
            "members_sorted": chunk,
            "range": [chunk[0], chunk[-1]],
            "torque": int(b["torque"]),
        })
    leftover_top = long_run[len(coins) * 4:]
    assert leftover_top == [93, 95], leftover_top

    # Dominoes and the domino quad (block 8).
    quad_blocks = [b for b in blocks if b["kind"] == "domino_quad"]
    assert len(quad_blocks) == 1
    qb = quad_blocks[0]
    quad_members = qb["members_bottom_to_top"]
    quad_set = {int(m["exp"]) for m in quad_members}
    dominoes_O = [free_runs["O"][0], leftover_top]
    dominoes_V = [free_runs["V"][1]]
    # equal gaps for the two O-dominoes
    gap_O = [abs(p[1] - p[0]) for p in dominoes_O]
    assert gap_O[0] == gap_O[1] == 2, gap_O
    assert set(dominoes_O[0]) | set(dominoes_O[1]) == quad_set
    gap_V = abs(dominoes_V[0][1] - dominoes_V[0][0])
    assert gap_V == 4
    # The lone V member 58 is a single; the domino {90,94} cracks into two crumbs.
    lone_V = free_runs["V"][0]
    assert lone_V == [58]
    assert block_torque(quad_members) == int(qb["torque"]) == -34
    assert int(qb["signed_sum"]) == 0
    # cells of column 1 that receive the quad, ordered bottom-to-top like block 8
    col1 = n48["columns"]["1"]["cells"]
    cell_of = {int(c["exp"]): int(c["cell"]) for c in col1}
    quad_cells = [cell_of[int(m["exp"])] for m in quad_members]
    assert quad_cells == [8, 16, 32, 64], quad_cells
    for i, m in enumerate(quad_members):
        assert int(col1[[int(c["cell"]) for c in col1].index(quad_cells[i])]["level"]) == 3 + i
    left_vals = [int(m["exp"]) for m in quad_members if m["side"] == "L"]
    right_vals = [int(m["exp"]) for m in quad_members if m["side"] == "R"]
    assert sum(left_vals) == sum(right_vals) == 150, (left_vals, right_vals)
    assert sorted(left_vals) == [55, 95] and sorted(right_vals) == [57, 93]

    # Crumbs from the verified file: 94 L on 1, 90 R on 2, 58 L on 4.
    crumbs = [
        {
            "exp": int(c["exp"]), "cell": int(c["cell"]),
            "level": int(c["level"]), "side": str(c["side"]),
            "torque": int(c["torque"]),
        }
        for c in n48["crumbs"]
    ]
    assert [(c["exp"], c["cell"], c["side"]) for c in crumbs] == [
        (94, 1, "L"), (90, 2, "R"), (58, 4, "L")
    ], crumbs
    assert sorted(c["exp"] for c in crumbs) == sorted([94, 90, 58])
    assert [c["level"] for c in crumbs] == [0, 1, 2]
    for c in crumbs:
        assert c["cell"] == 2 ** c["level"]
        assert c["side"] == ("L" if c["level"] % 2 == 0 else "R")
    assert sum(c["torque"] for c in crumbs) == int(n48["layout"]["crumb_torque"])

    # Tray = column 1 of the board; crumbs on cells 1,2,4 and the quad on 8..64.
    tray_cells = sorted(int(c["cell"]) for c in col1)
    assert tray_cells == [1, 2, 4, 8, 16, 32, 64], tray_cells
    assert sorted(c["cell"] for c in crumbs) == [1, 2, 4]
    assert sorted(quad_cells) == [8, 16, 32, 64]
    assert sorted([c["cell"] for c in crumbs] + quad_cells) == tray_cells

    # The free exponents must be exactly the coins + quad + crumbs.
    assert free == (set().union(*[set(c["members_sorted"]) for c in coins])
                    | quad_set | {c["exp"] for c in crumbs})

    # n = 11 coin (block 2): order 17 R, 15 L, 21 L, 19 R on cells 2,4,8,16.
    n11_blocks = n11["blocks_with_final_sides"]
    n11_coin_blocks = [b for b in n11_blocks if b["kind"] == "coin"]
    assert len(n11_coin_blocks) == 1
    c11 = n11_coin_blocks[0]
    mem11 = [
        {"exp": int(m["exp"]), "side": str(m["side"])}
        for m in c11["members_bottom_to_top"]
    ]
    assert [(m["exp"], m["side"]) for m in mem11] == [
        (17, "R"), (15, "L"), (21, "L"), (19, "R")
    ]
    assert block_torque(c11["members_bottom_to_top"]) == 0
    col1_11 = n11["columns"]["1"]["cells"]
    cell11 = {int(c["exp"]): (int(c["cell"]), int(c["level"]), str(c["side"]))
              for c in col1_11}
    n11_cells = [cell11[m["exp"]][0] for m in mem11]
    assert n11_cells == [2, 4, 8, 16], n11_cells
    assert [cell11[m["exp"]][1] for m in mem11] == [1, 2, 3, 4]
    assert [cell11[m["exp"]][2] for m in mem11] == [m["side"] for m in mem11]
    n11_order_caption = " · ".join(f"{m['exp']} {m['side']}" for m in mem11)
    assert n11_order_caption == "17 R · 15 L · 21 L · 19 R"

    orders = coin_orders()
    orders["n11_coin"] = {
        "block_index": int(c11["index"]),
        "cells": n11_cells,
        "members_bottom_to_top": mem11,
        "torque": 0,
        "order_caption": n11_order_caption,
    }

    # The caption constant "crumbs ≤ 10" is the large-n bound of EXPLAINER_SCRIPT
    # S13 (paper Lemma "ten crumbs"; Lean CoinsN.length_cr_le, for n >= 4096).
    max_crumbs = 10
    caption_crumbs = f"crumbs ≤ {max_crumbs}"

    data = {
        "source": {
            "n48": "research/beautiful/explainer/data_n48.json (LEAN literals, exp/example-coins @ a12a6ee)",
            "n11": "research/beautiful/explainer/data_n11.json (LEAN literals, exp/example-coins @ a12a6ee)",
            "max_crumbs": "EXPLAINER_SCRIPT.md S13 caption / paper Lem. ten crumbs (CoinsN.length_cr_le)",
            "note": "all sets/runs/orders computed exactly by video/s13/make_data.py",
        },
        "n": n, "N": N, "n11": 11, "N11": 22,
        "layout": n48["layout"],
        "rule": n48["rule"],
        "ladder_O": ladder_O,
        "ladder_V": ladder_V,
        "column_keys": column_keys,
        "base_cells": base_cells,
        "used_O": used_O,
        "used_V": used_V,
        "free_O": free_O,
        "free_V": free_V,
        "free_runs": free_runs,
        "coins": coins,
        "leftover_top": leftover_top,
        "dominoes": {"O": dominoes_O, "V": dominoes_V, "gaps": {"O": gap_O, "V": [gap_V]}},
        "lone_V": lone_V,
        "quad": {
            "block_index": int(qb["index"]),
            "members_bottom_to_top": [
                {"exp": int(m["exp"]), "side": str(m["side"])} for m in quad_members
            ],
            "cells": quad_cells,
            "torque": int(qb["torque"]),
            "signed_sum": int(qb["signed_sum"]),
            "gap": gap_O[0],
            "left_sum": sum(left_vals),
            "right_sum": sum(right_vals),
            "balance_equation": f"{sum(left_vals)} = {sum(right_vals)}",
        },
        "crumbs": crumbs,
        "tray_cells": tray_cells,
        "coin_orders": orders,
        "max_crumbs": max_crumbs,
        "caption_crumbs": caption_crumbs,
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] wrote {OUT}")
    print(f"  ladders O {len(ladder_O)} rungs, V {len(ladder_V)} rungs; used {len(used)}")
    print(f"  free runs O {free_runs['O']}")
    print(f"  free runs V {free_runs['V']}")
    print(f"  coins {[c['range'] for c in coins]}; leftover {leftover_top}")
    print(f"  quad {[(m['exp'], m['side']) for m in quad_members]} on cells {quad_cells}")
    print(f"  crumbs {[(c['exp'], c['cell'], c['side']) for c in crumbs]}; tray {tray_cells}")
    print(f"  n11 coin order {n11_order_caption} on cells {n11_cells}")
    print(f"  generic coin cycle torques {[o['torque'] for o in orders['cycle']]}")


if __name__ == "__main__":
    main()
