#!/usr/bin/env python3
"""Exact combinatorial data for S17 -- "Notes and change" (n = 22 close-up).

Everything is derived from the verified Lean-literal files

    research/beautiful/explainer/data_n22.json   (n = 22 example, exp/example-coins @ a12a6ee)
    research/beautiful/explainer/data_n48.json   (only the n = 48 R0 = 145 carry-over)

and re-checked here with exact integer arithmetic.  No displayed integer is
typed in by hand: board columns, triple signs/torques before and after the
notes, the two banknotes, coin orders/torques, crumbs and the change table are
all computed and asserted.

Output: video/s17/data/s17_data.json
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXPLAINER = ROOT / "research/beautiful/explainer"
OUT = HERE / "data/s17_data.json"

N22 = EXPLAINER / "data_n22.json"
N48 = EXPLAINER / "data_n48.json"


def flip_side(side: str) -> str:
    return "R" if side == "L" else "L"


def block_torque(members: list[dict]) -> int:
    return sum(i * (int(m["exp"]) if m["side"] == "L" else -int(m["exp"]))
               for i, m in enumerate(members))


def crumb_torque(c: dict) -> int:
    return int(c["level"]) * (int(c["exp"]) if c["side"] == "L" else -int(c["exp"]))


def coin_order_cycle() -> dict:
    """Torques reachable by a generic O-coin x, x+2, x+4, x+6.

    The four sides are (L, R, R, L) for positive/zero torques and swapped for
    the negative ones; levels are a permutation of 0..3.  We keep orders whose
    x-coefficient vanishes and compute the constant torque exactly.
    """
    vals = [0, 2, 4, 6]
    pos_signs = [1, -1, -1, 1]
    solutions: dict[int, list[tuple[int, ...]]] = {}
    for perm in itertools.permutations(range(4)):
        xcoef = sum(perm[k] * pos_signs[k] for k in range(4))
        if xcoef != 0:
            continue
        const = sum(perm[k] * pos_signs[k] * vals[k] for k in range(4))
        solutions.setdefault(const, []).append(perm)
    assert set(solutions) == {0, 6, 8, 10, -6, -8, -10}, sorted(solutions)
    magnitudes = sorted(abs(t) for t in solutions if t != 0)
    assert sorted(set(magnitudes)) == [6, 8, 10]
    zero_orders = sorted(solutions[0])
    # canonical zero order from MANIM_PLAN / S13: (1, 0, 3, 2)
    assert (1, 0, 3, 2) in solutions[0]
    return {
        "magnitudes": [6, 8, 10],
        "min_coin": 6,
        "zero_levels": [1, 0, 3, 2],
        "torques": sorted(solutions),
        "all_orders": {str(k): [list(p) for p in sorted(v)]
                       for k, v in sorted(solutions.items())},
    }


def main() -> None:
    d22 = json.loads(N22.read_text())
    d48 = json.loads(N48.read_text())

    assert d22["n"] == 22 and d22["N"] == 44
    n = int(d22["n"])
    N = int(d22["N"])
    layout = d22["layout"]
    rule = d22["rule"]
    Delta = int(layout["Delta"])
    assert Delta == 8
    assert int(layout["crumb_torque"]) == 26

    # ---- board roles: partition 1..44 into bases and exponents ---------------
    roles = d22["board_roles"]
    assert sorted(int(k) for k in roles) == list(range(1, N + 1))
    bases = sorted(m for m in range(1, N + 1) if roles[str(m)]["role"] == "base")
    exps = sorted(m for m in range(1, N + 1) if roles[str(m)]["role"] == "exponent")
    assert sorted(bases + exps) == list(range(1, N + 1))
    assert len(bases) == 22 and len(exps) == 22
    assert sorted(bases) == sorted(int(b) for b, _ in d22["lhs"] + d22["rhs"])

    # base columns (odd part -> cells bottom to top at their levels)
    columns: dict[str, list[int]] = {}
    for m in bases:
        r = roles[str(m)]
        k = str(int(r["column"]))
        lvl = int(r["level"])
        columns.setdefault(k, [])
        columns[k].append((lvl, m))
    board = {}
    for k, items in columns.items():
        items.sort()
        lvls = [lvl for lvl, _ in items]
        assert lvls == list(range(len(items))), (k, lvls)
        cells = [m for _, m in items]
        ref = [int(c["cell"]) for c in d22["columns"][k]["cells"]]
        assert cells == ref, (k, cells, ref)
        board[k] = {"column": int(k), "cells": cells, "height": len(cells)}

    # ---- triples: pre-note signs + - +, final sides after the two notes ------
    blocks = d22["blocks_with_final_sides"]
    triple_blocks = [b for b in blocks if b["kind"] == "triple"]
    coin_blocks = [b for b in blocks if b["kind"] == "coin"]
    assert len(triple_blocks) == 3 and len(coin_blocks) == 2
    triples = []
    for i, b in enumerate(triple_blocks):
        assert int(b["index"]) == i
        final = [(int(m["exp"]), str(m["side"])) for m in b["members_bottom_to_top"]]
        fin_members = [{"exp": e, "side": s} for e, s in final]
        assert block_torque(fin_members) == int(b["torque"]) == -Delta, i
        # Rule pattern for triples is + - +: blocks 0 and 2 are still on the
        # plus side before the notes, block 1 is already on the minus side.
        pre_sign = 1 if i % 2 == 0 else -1
        if pre_sign > 0:
            pre = [(e, flip_side(s)) for e, s in final]
            after_flip = final
        else:
            pre = final
            after_flip = final
        pre_members = [{"exp": e, "side": s} for e, s in pre]
        pre_t = block_torque(pre_members)
        assert pre_t == pre_sign * Delta, (i, pre_t)
        after_t = block_torque([{"exp": e, "side": s} for e, s in after_flip])
        assert after_t == -Delta, (i, after_t)
        triples.append({
            "index": i,
            "kind": "triple",
            "before_notes_bottom_to_top": [{"exp": e, "side": s} for e, s in pre],
            "after_notes_bottom_to_top": [{"exp": e, "side": s} for e, s in after_flip],
            "before_torque": pre_t,
            "after_torque": after_t,
            "needs_note": pre_sign > 0,
        })
    assert [t["before_torque"] for t in triples] == [8, -8, 8]
    assert [t["after_torque"] for t in triples] == [-8, -8, -8]
    assert [t["needs_note"] for t in triples] == [True, False, True]
    assert sorted(m["exp"] for t in triples
                  for m in t["before_notes_bottom_to_top"]) == sorted(
        int(m["exp"]) for b in triple_blocks for m in b["members_bottom_to_top"])

    # ---- crumbs --------------------------------------------------------------
    crumbs = []
    for c in d22["crumbs"]:
        t = crumb_torque(c)
        assert t == int(c["torque"]), c
        crumbs.append({
            "exp": int(c["exp"]),
            "cell": int(c["cell"]),
            "level": int(c["level"]),
            "side": str(c["side"]),
            "torque": t,
        })
    crumb_total = sum(c["torque"] for c in crumbs)
    assert crumb_total == int(layout["crumb_torque"]) == 26

    # ---- notes and remaining leftover ----------------------------------------
    R0 = sum(t["before_torque"] for t in triples) + crumb_total
    assert R0 == int(rule["R0"]) == 34
    assert R0 % 2 == 0
    flip_delta = 2 * Delta
    assert flip_delta == 16
    # notesK = floor((|R| + Delta) / (2 Delta)); leftover = R - notes*2Delta <= Delta
    notes = (abs(R0) + Delta) // flip_delta
    assert notes == int(rule["notes"]) == 2
    assert sum(1 for t in triples if t["needs_note"]) == notes
    leftover = R0 - notes * flip_delta
    assert leftover == int(rule["change_after_notes"]) == 2
    assert abs(leftover) <= Delta and leftover % 2 == 0

    # ---- coins ---------------------------------------------------------------
    cycle = coin_order_cycle()
    assert leftover == 2 < cycle["min_coin"] == 6     # "smaller than any of our coins"

    coins = []
    for j, b in enumerate(coin_blocks):
        final = [(int(m["exp"]), str(m["side"])) for m in b["members_bottom_to_top"]]
        members = sorted(e for e, _ in final)
        assert len(members) == 4 and members == [members[0] + 2 * k for k in range(4)]
        final_members = [{"exp": e, "side": s} for e, s in final]
        t = block_torque(final_members)
        assert t == int(b["torque"]), (j, t, b["torque"])
        assert sorted(e for e, _ in final) == members
        # pre-bank order: canonical torque-0 order of the sorted members
        zl = cycle["zero_levels"]
        pre_level_to_member = {zl[k]: members[k] for k in range(4)}
        pre_order = [pre_level_to_member[lvl] for lvl in range(4)]
        coins.append({
            "index": int(b["index"]),
            "kind": "coin",
            "range": [members[0], members[-1]],
            "label": f"{members[0]}–{members[-1]}",
            "members_sorted": members,
            "bank_bottom_to_top": pre_order,
            "final_bottom_to_top": [{"exp": e, "side": s} for e, s in final],
            "torque": t,
        })
    assert [c["label"] for c in coins] == ["27–33", "35–41"]
    assert [c["torque"] for c in coins] == [-8, 6]
    assert [c["range"] for c in coins] == [[27, 33], [35, 41]]
    assert [sorted(c["members_sorted"]) for c in coins] == [
        [27, 29, 31, 33], [35, 37, 39, 41]]
    # paying leftover by the two coin torques: leftover + t1 + t2 == 0
    assert leftover + sum(c["torque"] for c in coins) == 0

    # ---- change table (computed from the coin magnitudes) --------------------
    table = []
    for b in (2, 4, 6, 8):
        if b in cycle["magnitudes"]:
            terms = [b]
        else:
            terms = None
            # smallest coin c whose partner c + b is also a coin: 2 = 8 - 6, 4 = 10 - 6
            for c in sorted(cycle["magnitudes"]):
                if c + b in cycle["magnitudes"]:
                    terms = [c + b, -c]
                    break
            assert terms is not None
        assert sum(terms) == b
        if len(terms) == 1:
            expr = str(terms[0])
        else:
            expr = f"{terms[0]} - {abs(terms[1])}"
        table.append({"value": b, "terms": terms, "expr": expr})
    assert [(r["value"], r["expr"]) for r in table] == [
        (2, "8 - 6"), (4, "10 - 6"), (6, "6"), (8, "8")]
    # highlight row for the current leftover (2)
    assert table[0]["value"] == leftover

    # ---- carry-over from S16 (n = 48) ----------------------------------------
    n48_r0 = int(d48["rule"]["R0"])
    n48_n = int(d48["n"])
    assert n48_r0 == 145 and n48_n == 48

    # exact token partition: every exponent appears in exactly one tile group
    triple_exps = [m["exp"] for t in triples for m in t["before_notes_bottom_to_top"]]
    crumb_exps = [c["exp"] for c in crumbs]
    coin_exps = [m["exp"] for c in coins
                 for m in c["final_bottom_to_top"]]
    assert sorted(triple_exps + crumb_exps + coin_exps) == exps
    assert len(triple_exps + crumb_exps + coin_exps) == len(set(triple_exps + crumb_exps + coin_exps)) == 22

    out = {
        "source": {
            "n22": "research/beautiful/explainer/data_n22.json "
                   "(LEAN literals, exp/example-coins @ a12a6ee)",
            "n48": "research/beautiful/explainer/data_n48.json "
                   "(only rule.R0 = 145 carry-over)",
            "note": "all sets, signs, torques, orders and the change table "
                    "computed exactly by video/s17/make_data.py",
        },
        "n": n,
        "N": N,
        "Delta": Delta,
        "layout": layout,
        "rule": rule,
        "n48": n48_n,
        "n48_r0": n48_r0,
        "bases": bases,
        "exponents": exps,
        "columns": board,
        "triples": triples,
        "crumbs": crumbs,
        "crumb_total": crumb_total,
        "R0": R0,
        "flip_delta": flip_delta,
        "notes": notes,
        "leftover": leftover,
        "coins": coins,
        "coin_cycle": cycle,
        "change_table": table,
        "pay_sum": [leftover, coins[0]["torque"], coins[1]["torque"], 0],
    }
    assert sum(out["pay_sum"][:3]) == out["pay_sum"][3] == 0

    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(out, indent=2) + "\n")
    print(f"[data] wrote {OUT}")
    print(f"  n={n} N={N} Delta={Delta} R0={R0} notes={notes} leftover={leftover}")
    print(f"  triples before {[t['before_torque'] for t in triples]} -> "
          f"after {[t['after_torque'] for t in triples]}")
    print(f"  crumbs total {crumb_total}; coins {[c['label'] for c in coins]} "
          f"torques {[c['torque'] for c in coins]}; pay {out['pay_sum']}")
    table_txt = ", ".join("{} = {}".format(r["value"], r["expr"]) for r in table)
    print(f"  change table {table_txt}")


if __name__ == "__main__":
    main()
