#!/usr/bin/env python3
"""Exact combinatorial data for S19 -- "The whole machine" (n = 48).

Reads the verified Lean literal file research/beautiful/explainer/data_n48.json
(exp/example-coins @ a12a6ee, Example/CoinsRule.lean N48.*) and derives every
number the scene displays:

  * the 12 odd columns 1, 3, ..., 23 (bases 1..96 with odd part <= 23);
  * the 48 exponents (ladder O = odd 25..95, ladder V = 50, 54, ..., 94);
  * the 12 tile groups (6 triples, one five, one six, domino quad, 3 coins,
    3 crumbs) with their final sides from ``columns``;
  * the initial state before signs/notes/change (triple sign pattern
    + - + - + -, torque-zero coin orders, five/six/domino quad/crumbs final);
  * the switch of triple #5, the note flip of triple #0, the change on
    coins #9 and #10; the running torques 145 -> 28 -> 4 -> 0;
  * the final n = 48 equation (24 powers per side, sorted by base), checked
    exactly: both products equal, product_digits = 2023.

Nothing is typed in by hand: every integer is read from data_n48.json or
computed exactly from it, and every structural claim is asserted here and
again in qa_check.py.
"""

from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "data" / "s19_data.json"
N48 = ROOT / "research/beautiful/explainer/data_n48.json"


def odd_level(m: int) -> tuple[int, int]:
    j = 0
    while m % 2 == 0:
        m //= 2
        j += 1
    return m, j


def torque(members) -> int:
    """members: iterable of (level, exp, side); L contributes +level*exp."""
    return sum((1 if side == "L" else -1) * int(level) * int(exp)
               for level, exp, side in members)


def main() -> None:
    raw = json.loads(N48.read_text())
    n = int(raw["n"])
    N = int(raw["N"])
    assert (n, N) == (48, 96), (n, N)

    roles = {int(m): v["role"] for m, v in raw["board_roles"].items()}
    assert len(roles) == N and set(roles) == set(range(1, N + 1))
    base_nums = sorted(m for m, r in roles.items() if r == "base")
    exp_nums = sorted(m for m, r in roles.items() if r == "exponent")
    assert len(base_nums) == 48 and len(exp_nums) == 48

    ladder_O = sorted(int(x) for x in raw["ladder_O"])
    ladder_V = sorted(int(x) for x in raw["ladder_V"])
    assert len(ladder_O) == 36 and len(ladder_V) == 12
    assert sorted(ladder_O + ladder_V) == exp_nums
    assert all(x % 2 == 1 for x in ladder_O) and all(x % 4 == 2 for x in ladder_V)

    # ---- odd columns ---------------------------------------------------------
    columns = {}
    for k_str, col in raw["columns"].items():
        k = int(k_str)
        cells = []
        for c in col["cells"]:
            cell = int(c["cell"])
            level = int(c["level"])
            exp = int(c["exp"])
            side = str(c["side"])
            # cell must be k * 2^level
            assert cell == k * (2 ** level), (k, cell, level)
            assert roles[cell] == "base" and roles[exp] == "exponent"
            cells.append({"base": cell, "level": level, "exp": exp,
                          "side": side})
        cells.sort(key=lambda c: c["level"])
        assert [c["level"] for c in cells] == list(range(len(cells)))
        t = torque([(c["level"], c["exp"], c["side"]) for c in cells])
        assert t == int(col["torque"]), (k, t, col["torque"])
        columns[k] = {
            "k": k,
            "cells": cells,
            "torque_final": t,
            "signed_sum": int(col["signed_sum"]),
        }
    assert sorted(columns) == [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23]
    assert sorted(c["base"] for col in columns.values() for c in col["cells"]) == base_nums

    # exp -> base cell assignment
    exp_to_base = {}
    for k, col in columns.items():
        for c in col["cells"]:
            assert c["exp"] not in exp_to_base
            exp_to_base[c["exp"]] = {"base": c["base"], "level": c["level"],
                                     "column": k}
    assert sorted(exp_to_base) == exp_nums
    assert set(c["exp"] for col in columns.values() for c in col["cells"]) == set(exp_nums)

    # ---- blocks / tile groups ------------------------------------------------
    # Map each verified block to its column and confirm its final sides equal
    # the column cells.
    block = {int(b["index"]): b for b in raw["blocks_with_final_sides"]}
    assert sorted(block) == list(range(12))
    kinds = {i: block[i]["kind"] for i in range(12)}
    assert [kinds[i] for i in range(6)] == ["triple"] * 6
    assert kinds[6] == "five" and kinds[7] == "six" and kinds[8] == "domino_quad"
    assert [kinds[i] for i in range(9, 12)] == ["coin"] * 3

    def final_members(i):
        return [(int(m["exp"]), str(m["side"])) for m in block[i]["members_bottom_to_top"]]

    # group -> column, levels
    groups = []
    # triples 0..5 on columns 13,15,17,19,21,23
    for i in range(6):
        k = 13 + 2 * i
        cells = columns[k]["cells"]
        assert len(cells) == 3
        assert [(c["exp"], c["side"]) for c in cells] == final_members(i)
        groups.append({"index": i, "kind": "triple", "column": k,
                       "levels": [c["level"] for c in cells]})
    # five on column 5
    k = 5
    assert [(c["exp"], c["side"]) for c in columns[k]["cells"]] == final_members(6)
    groups.append({"index": 6, "kind": "five", "column": k,
                   "levels": [c["level"] for c in columns[k]["cells"]]})
    # six on column 3
    k = 3
    assert [(c["exp"], c["side"]) for c in columns[k]["cells"]] == final_members(7)
    groups.append({"index": 7, "kind": "six", "column": k,
                   "levels": [c["level"] for c in columns[k]["cells"]]})
    # domino quad on column 1 levels 3..6
    cells1 = columns[1]["cells"]
    dq_cells = [c for c in cells1 if c["level"] >= 3]
    assert len(dq_cells) == 4
    assert [(c["exp"], c["side"]) for c in dq_cells] == final_members(8)
    groups.append({"index": 8, "kind": "domino_quad", "column": 1,
                   "levels": [c["level"] for c in dq_cells]})
    # coins 9,10,11 on columns 7,9,11
    for idx, i in enumerate((9, 10, 11)):
        k = 7 + 2 * idx
        cells = columns[k]["cells"]
        assert len(cells) == 4
        assert [(c["exp"], c["side"]) for c in cells] == final_members(i)
        groups.append({"index": i, "kind": "coin", "column": k,
                       "levels": [c["level"] for c in cells]})
    # crumbs on column 1 levels 0..2
    crumb_cells = [c for c in cells1 if c["level"] <= 2]
    assert len(crumb_cells) == 3
    crumbs_data = {int(c["exp"]): c for c in raw["crumbs"]}
    assert sorted(crumbs_data) == sorted(c["exp"] for c in crumb_cells)
    for c in crumb_cells:
        cr = crumbs_data[c["exp"]]
        assert int(cr["cell"]) == c["base"] and int(cr["level"]) == c["level"]
        assert str(cr["side"]) == c["side"]
        assert int(cr["torque"]) == torque([(c["level"], c["exp"], c["side"])])
    crumb_torque = sum(torque([(c["level"], c["exp"], c["side"])]) for c in crumb_cells)
    assert crumb_torque == int(raw["layout"]["crumb_torque"]) == 26
    groups.append({"index": 12, "kind": "crumbs", "column": 1,
                   "levels": [c["level"] for c in crumb_cells]})

    # ---- initial state -------------------------------------------------------
    # triples: pattern + - + - + - over (x, w, y) at levels 0,1,2
    #   pattern + => level 0 L, level 1 R, level 2 L  (torque +Delta)
    #   pattern - => level 0 R, level 1 L, level 2 R  (torque -Delta)
    delta = int(raw["layout"]["Delta"])
    assert delta == 12
    initial = {e: {"level": exp_to_base[e]["level"], "side": None,
                   "base": exp_to_base[e]["base"]} for e in exp_nums}
    final = {e: {"level": exp_to_base[e]["level"], "side": None,
                 "base": exp_to_base[e]["base"]} for e in exp_nums}
    for k, col in columns.items():
        for c in col["cells"]:
            final[c["exp"]]["side"] = c["side"]

    tour = []
    for g in groups:
        if g["kind"] == "triple":
            i = g["index"]
            k = g["column"]
            exps3 = sorted(c["exp"] for c in columns[k]["cells"])
            # S11 form: (x, w, y) with x + y = w, x < y; levels 0, 1, 2.
            w = next(e for e in exps3 if e == sum(o for o in exps3 if o != e))
            x, y = sorted(e for e in exps3 if e != w)
            assert x + y == w
            before = [(0, x), (1, w), (2, y)]
            pattern_plus = (i % 2 == 0)
            for lvl, e in before:
                s = ("L" if lvl in (0, 2) else "R") if pattern_plus else \
                    ("R" if lvl in (0, 2) else "L")
                initial[e]["level"] = lvl
                initial[e]["side"] = s
            t0 = torque([(lvl, e, initial[e]["side"]) for lvl, e in before])
            assert t0 == (delta if pattern_plus else -delta), (i, t0)
        else:
            # five, six, domino quad, crumbs, coins: start in final arrangement,
            # except coins start in their torque-zero order.
            for c in columns[g["column"]]["cells"]:
                if c["level"] in g["levels"]:
                    if g["kind"] == "coin":
                        pass  # set below
                    else:
                        initial[c["exp"]]["side"] = c["side"]
        tour.append(g)

    # coins: torque-zero order (levels of x, x+2, x+4, x+6; sides L,R,R,L)
    coin_initial = {}
    for g in groups:
        if g["kind"] != "coin":
            continue
        k = g["column"]
        exps = sorted(c["exp"] for c in columns[k]["cells"])
        x = exps[0]
        assert exps == [x, x + 2, x + 4, x + 6], exps
        levels = (1, 0, 3, 2)
        sides = ("L", "R", "R", "L")
        for num, lvl, side in zip(exps, levels, sides):
            coin_initial[num] = {"level": lvl, "side": side}
        # confirm torque zero with that order
        t0 = torque([(coin_initial[num]["level"], num, coin_initial[num]["side"])
                     for num in exps])
        assert t0 == 0, (k, t0)
    for g in groups:
        if g["kind"] == "coin":
            k = g["column"]
            for c in columns[k]["cells"]:
                init = coin_initial[c["exp"]]
                initial[c["exp"]]["level"] = init["level"]
                initial[c["exp"]]["side"] = init["side"]

    # ---- running torques -----------------------------------------------------
    def group_torque(g, state):
        k = g["column"]
        cells = [c for c in columns[k]["cells"] if c["level"] in g["levels"]]
        return torque([(state[c["exp"]]["level"], c["exp"], state[c["exp"]]["side"])
                       for c in cells])

    # initial: cancelled groups (triples as a block, coins) sum to zero;
    # residuals are five, six, domino quad, crumbs.
    triple0_torques = [group_torque(g, initial) for g in groups if g["kind"] == "triple"]
    assert triple0_torques == [12, -12, 12, -12, 12, -12], triple0_torques
    assert sum(triple0_torques) == 0
    coin_torques = [group_torque(g, initial) for g in groups if g["kind"] == "coin"]
    assert coin_torques == [0, 0, 0], coin_torques

    resid = {}
    for g in groups:
        if g["kind"] in ("five", "six", "domino_quad"):
            resid[g["kind"]] = group_torque(g, initial)
    assert resid == {"five": -11, "six": 164, "domino_quad": -34}, resid
    crumbs_initial = sum(torque([(initial[c["exp"]]["level"], c["exp"],
                                  initial[c["exp"]]["side"])])
                         for c in crumb_cells)
    assert crumbs_initial == 26
    R0 = resid["five"] + resid["six"] + resid["domino_quad"] + crumbs_initial
    assert R0 == int(raw["rule"]["R0"]) == 145

    # switch triple #5: final arrangement (82 L level 0, 35 R level 1, 47 R level 2)
    after_switch = {e: dict(v) for e, v in initial.items()}
    g5 = next(g for g in groups if g["index"] == 5)
    for c in columns[g5["column"]]["cells"]:
        after_switch[c["exp"]]["level"] = c["level"]
        after_switch[c["exp"]]["side"] = c["side"]
    t5_before = group_torque(g5, initial)
    t5_after = group_torque(g5, after_switch)
    assert t5_before == -12 and t5_after == -129, (t5_before, t5_after)
    R1 = R0 - t5_before + t5_after
    assert R1 == int(raw["rule"]["R1"]) == 28

    # note: flip triple #0 (first plus-side banknote)
    after_note = {e: dict(v) for e, v in after_switch.items()}
    g0 = next(g for g in groups if g["index"] == 0)
    for c in columns[g0["column"]]["cells"]:
        s = after_note[c["exp"]]["side"]
        after_note[c["exp"]]["side"] = "R" if s == "L" else "L"
    t0_before = group_torque(g0, after_switch)
    t0_after = group_torque(g0, after_note)
    assert t0_before == 12 and t0_after == -12, (t0_before, t0_after)
    after_notes = R1 - t0_before + t0_after
    assert after_notes == int(raw["rule"]["change_after_notes"]) == 4

    # change: coins #9 and #10 go to their final orders (triple #11 already final)
    after_change = {e: dict(v) for e, v in after_note.items()}
    coin_steps = []
    for i in (9, 10):
        g = next(g for g in groups if g["index"] == i)
        before = group_torque(g, after_change)
        for c in columns[g["column"]]["cells"]:
            after_change[c["exp"]]["level"] = c["level"]
            after_change[c["exp"]]["side"] = c["side"]
        after = group_torque(g, after_change)
        coin_steps.append({"index": i, "column": g["column"],
                           "before": before, "after": after})
    assert [s["before"] for s in coin_steps] == [0, 0]
    assert [s["after"] for s in coin_steps] == [-10, 6]
    final_total = after_notes + sum(s["after"] - s["before"] for s in coin_steps)
    assert final_total == 0
    # and the final state equals data columns exactly for every exponent
    for e in exp_nums:
        assert after_change[e]["level"] == final[e]["level"]
        assert after_change[e]["side"] == final[e]["side"]
        assert after_change[e]["base"] == final[e]["base"]

    # ---- equation ------------------------------------------------------------
    lhs = sorted((int(b), int(e)) for b, e in raw["lhs"])
    rhs = sorted((int(b), int(e)) for b, e in raw["rhs"])
    assert len(lhs) == 24 and len(rhs) == 24
    used = sorted([b for b, _ in lhs + rhs] + [e for _, e in lhs + rhs])
    assert used == list(range(1, N + 1)), "equation numbers are not 1..96 once each"
    assert sorted(b for b, _ in lhs + rhs) == base_nums
    assert sorted(e for _, e in lhs + rhs) == exp_nums
    P_L = 1
    for b, e in lhs:
        P_L *= b ** e
    P_R = 1
    for b, e in rhs:
        P_R *= b ** e
    assert P_L == P_R, "n = 48 products are not equal"
    digits = len(str(P_L))
    assert digits == int(raw["checks"]["product_digits"]) == 2023

    # save all derived data
    out = {
        "n": n,
        "N": N,
        "source": raw.get("source", {}),
        "layout": raw["layout"],
        "rule": {
            "R0": R0,
            "R1": R1,
            "after_notes": after_notes,
            "final": final_total,
            "switch_triple": 5,
            "switch_before": t5_before,
            "switch_after": t5_after,
            "note_triple": 0,
            "note_before": t0_before,
            "note_after": t0_after,
            "change_coins": [9, 10],
        },
        "columns": [
            {"k": k, "cells": columns[k]["cells"],
             "torque_final": columns[k]["torque_final"]}
            for k in sorted(columns)
        ],
        "groups": [
            {
                "index": g["index"],
                "kind": g["kind"],
                "column": g["column"],
                "levels": g["levels"],
                "torque_initial": group_torque(g, initial),
                "torque_final": group_torque(g, after_change),
                "initial": [
                    {"exp": c["exp"],
                     "level": initial[c["exp"]]["level"],
                     "side": initial[c["exp"]]["side"]}
                    for c in sorted(
                        (c for c in columns[g["column"]]["cells"] if c["level"] in g["levels"]),
                        key=lambda c: c["level"])
                ],
                "final": [
                    {"exp": c["exp"], "level": c["level"], "side": c["side"]}
                    for c in columns[g["column"]]["cells"] if c["level"] in g["levels"]
                ],
            }
            for g in sorted(groups, key=lambda x: x["index"])
        ],
        "initial": {
            str(e): {"column": exp_to_base[e]["column"],
                     "level": initial[e]["level"], "side": initial[e]["side"]}
            for e in exp_nums
        },
        "after_switch": {
            str(e): {"column": exp_to_base[e]["column"],
                     "level": after_switch[e]["level"],
                     "side": after_switch[e]["side"]}
            for e in exp_nums
        },
        "after_note": {
            str(e): {"column": exp_to_base[e]["column"],
                     "level": after_note[e]["level"],
                     "side": after_note[e]["side"]}
            for e in exp_nums
        },
        "final": {
            str(e): {"column": exp_to_base[e]["column"],
                     "level": final[e]["level"], "side": final[e]["side"],
                     "base": exp_to_base[e]["base"]}
            for e in exp_nums
        },
        "exp_to_base": {str(e): exp_to_base[e] for e in exp_nums},
        "residuals": {
            "five": resid["five"],
            "six": resid["six"],
            "domino_quad": resid["domino_quad"],
            "crumbs": crumbs_initial,
        },
        "coin_steps": coin_steps,
        "ladder_O": ladder_O,
        "ladder_V": ladder_V,
        "bases": base_nums,
        "exponents": exp_nums,
        "equation": {"lhs": lhs, "rhs": rhs},
        "product_digits": digits,
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(out, indent=2) + "\n")
    print(f"[data] wrote {OUT}")
    print(f"[data] n=48: 12 columns, 48 bases, 48 exponents (O {len(ladder_O)}, V {len(ladder_V)})")
    print(f"[data] triples initial torques {triple0_torques}; coins initial {coin_torques}")
    print(f"[data] residuals five={resid['five']} six={resid['six']} "
          f"domino_quad={resid['domino_quad']} crumbs={crumbs_initial} -> R0={R0}")
    print(f"[data] switch triple 5: {t5_before} -> {t5_after}, R1={R1}; "
          f"note triple 0: {t0_before} -> {t0_after}, after_notes={after_notes}")
    print(f"[data] change coins: {[(s['index'], s['before'], s['after']) for s in coin_steps]} "
          f"-> final {final_total}")
    print(f"[data] equation: {len(lhs)} + {len(rhs)} powers, products equal, "
          f"{digits} digits each")


if __name__ == "__main__":
    main()
