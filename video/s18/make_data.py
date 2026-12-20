#!/usr/bin/env python3
"""Exact combinatorial data for S18 -- "An odd remainder" (n = 48 board).

Everything is derived from the verified Lean-literal files

    research/beautiful/explainer/data_n48.json   (n = 48 example, exp/example-coins @ a12a6ee)
    research/beautiful/explainer/data_room_n4096.json  (ILLUSTRATION: layout constants at n = 4096)

and re-checked here with exact integer arithmetic.  No displayed integer is
typed in by hand: the parity move magnitudes, the switched triple on column 23
(before / re-ordered / final sides and torques), the note flip, the two paying
coins (ranges, bank order, final orders, torques), R0, R1, the remainder and
the n = 4096 capacity/coin-supply bounds are all computed and asserted.

Output: video/s18/data/s18_data.json
"""

from __future__ import annotations

import itertools
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXPLAINER = ROOT / "research/beautiful/explainer"
OUT = HERE / "data/s18_data.json"

N48 = EXPLAINER / "data_n48.json"
ROOM = EXPLAINER / "data_room_n4096.json"


def flip_side(side: str) -> str:
    return "R" if side == "L" else "L"


def block_torque(members: list[dict]) -> int:
    return sum(i * (int(m["exp"]) if m["side"] == "L" else -int(m["exp"]))
               for i, m in enumerate(members))


def signed(exp: int, side: str) -> int:
    return int(exp) if side == "L" else -int(exp)


def coin_order_cycle() -> dict:
    """Torques reachable by a generic O-coin x, x+2, x+4, x+6 (exact)."""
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
    assert (1, 0, 3, 2) in solutions[0]
    return {
        "magnitudes": [6, 8, 10],
        "min_coin": 6,
        "zero_levels": [1, 0, 3, 2],
        "torques": sorted(solutions),
        "all_orders": {str(k): [list(p) for p in sorted(v)]
                       for k, v in sorted(solutions.items())},
    }


def room_layout(n: int) -> dict:
    """Copy of the Coins/Layout formulas (review/cold_coins_rule/build.py, cold builder).

    Returns exact T, F, H, Delta and, at n = 4096, the full tile census that
    cross-checks data_room_n4096.json.  ILLUSTRATION / TESTED, not Lean.
    """
    N = 2 * n
    t = N.bit_length() - 1
    cols = {}
    for k in range(3, N // 4 + 1, 2):
        cols[k] = [k * 2 ** j for j in range(t + 1) if k * 2 ** j <= N]
    head = {k: len(c) % 4 for k, c in cols.items()}
    T = sum(1 for k in cols if head[k] == 3)
    F = sum(1 for k in cols if head[k] == 1)
    H = sum(1 for k in cols if head[k] == 2)
    Delta = 4 * math.ceil(2 * T / 4)
    out = {"n": n, "N": N, "T": T, "F": F, "H": H, "Delta": Delta}
    if n != 4096:
        return out

    assert t == 13
    Oall = [m for m in range(1, N + 1) if m % 2 and 4 * m > N]
    Vall = [2 * m for m in range(1, n + 1) if m % 2 and 4 * m > N]
    a0, b0 = Oall[0], 2 * Oall[0]
    assert (a0, b0) == (2049, 4098)
    usedO, usedV = set(), set()
    triples, fives, sixes = [], [], []
    for i in range(T):
        x = a0 + 2 * i
        y = x + Delta
        w = b0 + Delta + 4 * i
        assert x + y == w
        triples.append((x, w, y))
        usedO |= {x, y}
        usedV.add(w)
    A = a0 + Delta + 2 * T
    de = a0 + 2 * Delta + 2 * T + 6 * F
    for i in range(F):
        a, b, c = A + 2 * i, A + 2 * F + 2 * i, A + 4 * F + 2 * i
        w = b0 + Delta + 4 * T + 4 * i
        dd = de + 2 * i
        assert a + b + c == dd + w
        fives.append((a, dd, b, w, c))
        usedO |= {a, b, c, dd}
        usedV.add(w)
    X = de - 4
    assert 8 * H <= Delta
    for j in range(H):
        v = b0 + 8 * j
        u = X - 4 * j
        u2 = X - 4 * H - 4 * j
        sixes.append((v, u, u2))
        usedO |= {u, u + 2, u2, u2 + 2}
        usedV |= {v, v + 4}
    assert usedO <= set(Oall) and usedV <= set(Vall)

    def runs(ladder, used):
        out_runs, cur = [], []
        for m in ladder:
            if m in used:
                if cur:
                    out_runs.append(cur)
                    cur = []
            else:
                cur.append(m)
        if cur:
            out_runs.append(cur)
        return out_runs

    Oruns, Vruns = runs(Oall, usedO), runs(Vall, usedV)
    coinsO, coinsV, dquads = [], [], []
    crumbs = []
    for rs, coins in ((Oruns, coinsO), (Vruns, coinsV)):
        left = []
        for r in rs:
            q = len(r) // 4
            for c in range(q):
                coins.append(r[4 * c:4 * c + 4])
            rest = r[4 * q:]
            if len(rest) >= 2:
                left.append(rest[:2])
            if len(rest) % 2 == 1:
                crumbs.append(rest[-1])
        for c in range(0, len(left) - 1, 2):
            (x, xd), (y, yd) = left[c], left[c + 1]
            dquads.append((xd, x, yd, y))
        if len(left) % 2:
            crumbs += left[-1]
    crumbs.sort(reverse=True)
    # tile torques (build.py signs; levels 0..h-1, sign +1 = LEFT)
    R0 = 0
    for i, (x, w, y) in enumerate(triples):
        D = -w + 2 * y                      # 0*x - 1*w + 2*y
        R0 += (1 if i % 2 == 0 else -1) * D
    for i, (a, dd, b, w, c) in enumerate(fives):
        D = -dd + 2 * b - 3 * w + 4 * c
        R0 += [1, -1, -1, 1][i % 4] * D
    for i, (v, u, u2) in enumerate(sixes):
        D = (v + 4) - 2 * (u + 2) + 3 * u - 4 * (u2 + 2) + 5 * u2
        R0 += (1 if i % 2 == 0 else -1) * D
    for i, (xd, x, yd, y) in enumerate(dquads):
        D = x + 2 * yd - 3 * y              # 0*xd + 1*x + 2*yd - 3*y
        R0 += (1 if i % 2 == 0 else -1) * D
    for j, e in enumerate(crumbs):
        R0 += (1 if j % 2 == 0 else -1) * j * e
    # switch last triple
    R = R0
    if R0 % 2:
        i = T - 1
        x, w, y = triples[i]
        sgn = 1 if i % 2 == 0 else -1
        R -= sgn * (-w + 2 * y)
        D = x + 2 * y
        sgn = 1 if abs(R + D) < abs(R - D) else -1
        R += sgn * D
    R1 = R
    k = (abs(R1) + Delta) // (2 * Delta)
    sgn = 1 if R1 > 0 else -1
    heavy = sum(1 for i, _ in enumerate(triples) if not (i == T - 1) and (1 if i % 2 == 0 else -1) == sgn)
    assert k <= heavy, (k, heavy)
    R -= k * 2 * sgn * Delta
    assert abs(R) <= Delta and R % 2 == 0
    K = len(coinsO) + len(coinsV)
    out.update({
        "O_runs": [[r[0], r[-1]] for r in Oruns],
        "V_runs": [[r[0], r[-1]] for r in Vruns],
        "R0": R0, "R1": R1, "notes": k, "remainder": R,
        "coins": K, "coins_O": len(coinsO), "coins_V": len(coinsV),
        "dquads": len(dquads), "crumbs": crumbs,
    })
    return out


def main() -> None:
    d48 = json.loads(N48.read_text())
    room_raw = json.loads(ROOM.read_text())

    assert d48["n"] == 48 and d48["N"] == 96
    n, N = int(d48["n"]), int(d48["N"])
    layout = d48["layout"]
    rule = d48["rule"]
    T = int(layout["T"])
    Delta = int(layout["Delta"])
    assert T == 6 and Delta == 12
    assert int(layout["crumb_torque"]) == 26
    assert int(layout["bank_coins"]) == 3

    # ---- token partition 1..96 ------------------------------------------------
    roles = d48["board_roles"]
    assert sorted(int(k) for k in roles) == list(range(1, N + 1))
    bases = sorted(m for m in range(1, N + 1) if roles[str(m)]["role"] == "base")
    exps = sorted(m for m in range(1, N + 1) if roles[str(m)]["role"] == "exponent")
    assert sorted(bases + exps) == list(range(1, N + 1))
    assert len(bases) == 48 and len(exps) == 48
    assert sorted(bases) == sorted(int(b) for b, _ in d48["lhs"] + d48["rhs"])

    blocks = d48["blocks_with_final_sides"]
    triple_blocks = [b for b in blocks if b["kind"] == "triple"]
    coin_blocks = [b for b in blocks if b["kind"] == "coin"]
    assert len(triple_blocks) == T == 6
    assert len(coin_blocks) == 3
    assert [int(b["index"]) for b in triple_blocks] == list(range(6))
    assert [int(b["index"]) for b in coin_blocks] == [9, 10, 11]

    # ---- the six triples: per-triple final sides + rule pattern + - + - + - ----
    triples = []
    assert [int(b["torque"]) for b in triple_blocks] == [-12, -12, 12, -12, 12, -129]
    # blocks 0..4 are in final state after the single note (block 0 flipped);
    # block 5 is the switched triple and is handled explicitly below.
    for i in range(5):
        b = triple_blocks[i]
        final = [(int(m["exp"]), str(m["side"])) for m in b["members_bottom_to_top"]]
        fin_members = [{"exp": e, "side": s} for e, s in final]
        assert block_torque(fin_members) == int(b["torque"])
        if i == 0:
            # the single note flips the first plus-side triple 0 (+12 -> -12)
            after = final
            before = [(e, flip_side(s)) for e, s in final]
        else:
            after = final
            before = final
        pre_members = [{"exp": e, "side": s} for e, s in before]
        post_members = [{"exp": e, "side": s} for e, s in after]
        pre_t = block_torque(pre_members)
        post_t = block_torque(post_members)
        assert pre_t == (1 if i % 2 == 0 else -1) * Delta, (i, pre_t)
        assert post_t == int(b["torque"])
        triples.append({
            "index": i,
            "before_note_bottom_to_top": pre_members,
            "after_note_bottom_to_top": post_members,
            "before_torque": pre_t,
            "after_torque": post_t,
            "needs_note": i == 0,
        })
    assert [t["before_torque"] for t in triples] == [12, -12, 12, -12, 12]
    assert [t["after_torque"] for t in triples] == [-12, -12, 12, -12, 12]
    assert [t["needs_note"] for t in triples] == [True, False, False, False, False]

    # ---- the switched triple (block 5) on column 23 ---------------------------
    b5 = triple_blocks[5]
    final5 = [(int(m["exp"]), str(m["side"])) for m in b5["members_bottom_to_top"]]
    assert final5 == [(82, "L"), (35, "R"), (47, "R")]
    final5_members = [{"exp": e, "side": s} for e, s in final5]
    assert block_torque(final5_members) == int(b5["torque"]) == -129
    # unswitched tile order (x, w, y) = (35, 82, 47) on the minus side -> (35 R, 82 L, 47 R)
    before5 = [(35, "R"), (82, "L"), (47, "R")]
    before5_members = [{"exp": e, "side": s} for e, s in before5]
    assert block_torque(before5_members) == -12
    assert sorted(e for e, _ in before5) == sorted(e for e, _ in final5) == [35, 47, 82]
    # re-ordered neutral order (w, x, y) = (82, 35, 47); left-facing value
    reordered = [e for e, _ in final5]  # (82, 35, 47)
    assert reordered == [82, 35, 47]
    left_terms = [[lvl, e] for lvl, e in enumerate(reordered)]
    left_value = sum(lvl * e for lvl, e in left_terms)
    assert left_value == 0 * 82 + 1 * 35 + 2 * 47 == 129
    assert left_value == -int(b5["torque"])
    # column 23 base cells from the verified board roles
    col23_cells = []
    for cell in (23, 46, 92):
        r = roles[str(cell)]
        assert r["role"] == "base" and int(r["column"]) == 23
        col23_cells.append((int(r["level"]), cell))
    col23_cells.sort()
    assert [c for _, c in col23_cells] == [23, 46, 92]
    assert [lvl for lvl, _ in col23_cells] == [0, 1, 2]
    triple5 = {
        "index": 5,
        "column": 23,
        "cells_bottom_to_top": [c for _, c in col23_cells],
        "before_switch_bottom_to_top": before5_members,
        "before_torque": -12,
        "reordered": reordered,
        "left_facing_terms": left_terms,
        "left_facing_value": left_value,
        "final_bottom_to_top": final5_members,
        "final_torque": -129,
    }

    # ---- triple 0: the first plus-side banknote that flips ---------------------
    col0_cells = []
    for m in [int(b) for b, _ in d48["lhs"] + d48["rhs"]]:
        pass
    t0 = triples[0]
    assert t0["before_torque"] == 12 and t0["after_torque"] == -12
    triple0 = {
        "index": 0,
        "before_note_bottom_to_top": t0["before_note_bottom_to_top"],
        "before_torque": t0["before_torque"],
        "after_note_bottom_to_top": t0["after_note_bottom_to_top"],
        "after_torque": t0["after_torque"],
        "note_before": Delta,
        "note_after": -Delta,
    }

    # ---- leftovers and R0, R1 -------------------------------------------------
    other = {}
    for b in blocks:
        if b["kind"] in ("five", "six", "domino_quad"):
            other[b["kind"]] = int(b["torque"])
    crumb_total = sum(int(c["torque"]) for c in d48["crumbs"])
    assert crumb_total == int(layout["crumb_torque"]) == 26
    assert sum(int(c["torque"]) for c in d48["crumbs"]) == crumb_total
    leftovers = {
        "triples_before": [12, -12, 12, -12, 12, -12],
        "five": other["five"],
        "six": other["six"],
        "domino_quad": other["domino_quad"],
        "crumbs": crumb_total,
        "coins_initial": 0,
    }
    assert sum(leftovers["triples_before"]) == 0
    assert (other["five"] + other["six"] + other["domino_quad"] + crumb_total) == 145
    assert sum(leftovers["triples_before"]) + 145 == int(rule["R0"]) == 145
    R0 = int(rule["R0"])
    assert R0 == 145 and R0 % 2 == 1
    # switch replaces triple 5's -12 by -129
    assert R0 + 12 - 129 == int(rule["R1"]) == 28
    R1 = int(rule["R1"])
    assert R1 == 28
    flip_delta = 2 * Delta
    assert flip_delta == 24 and flip_delta % 2 == 0
    notes = (abs(R1) + Delta) // flip_delta
    assert notes == int(rule["notes"]) == 1
    after_notes = R1 - notes * flip_delta
    assert after_notes == int(rule["change_after_notes"]) == 4
    assert after_notes % 2 == 0 and abs(after_notes) <= Delta

    # parity: every move is even, so an odd total can never reach zero
    cycle = coin_order_cycle()
    moves = [flip_delta] + cycle["magnitudes"]
    assert moves == [24, 6, 8, 10]
    assert all(m % 2 == 0 for m in moves)
    assert R0 % 2 == 1
    parity = {
        "moves": moves,
        "all_even": all(m % 2 == 0 for m in moves),
        "R0": R0,
        "R0_odd": R0 % 2 == 1,
        "one_away": True,
        "repair": {"switch": True, "triple_index": 5, "new_torque": -129},
    }

    # ---- paying coins: blocks 9 and 10 ---------------------------------------
    coins = []
    for j, b in enumerate(coin_blocks):
        final = [(int(m["exp"]), str(m["side"])) for m in b["members_bottom_to_top"]]
        members = sorted(e for e, _ in final)
        assert len(members) == 4 and members == [members[0] + 2 * k for k in range(4)]
        final_members = [{"exp": e, "side": s} for e, s in final]
        t = block_torque(final_members)
        assert t == int(b["torque"]), (j, t, b["torque"])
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
            "final_bottom_to_top": final_members,
            "torque": t,
            "pays": t != 0,
        })
    assert [c["label"] for c in coins] == ["69–75", "77–83", "85–91"]
    assert [c["torque"] for c in coins] == [-10, 6, 0]
    assert [c["range"] for c in coins] == [[69, 75], [77, 83], [85, 91]]
    assert coins[0]["final_bottom_to_top"] == [
        {"exp": 69, "side": "R"}, {"exp": 73, "side": "L"},
        {"exp": 71, "side": "L"}, {"exp": 75, "side": "R"}]
    assert coins[1]["final_bottom_to_top"] == [
        {"exp": 81, "side": "R"}, {"exp": 77, "side": "L"},
        {"exp": 83, "side": "L"}, {"exp": 79, "side": "R"}]
    assert after_notes + coins[0]["torque"] + coins[1]["torque"] == 0
    pay_sum = [after_notes, coins[0]["torque"], coins[1]["torque"], 0]
    assert sum(pay_sum[:3]) == 0

    # ---- exact token partition into tile groups -------------------------------
    groups = {
        "triple0": sorted(m["exp"] for m in triple0["before_note_bottom_to_top"]),
        "triple5": sorted(m["exp"] for m in triple5["before_switch_bottom_to_top"]),
        "coin9": coins[0]["members_sorted"],
        "coin10": coins[1]["members_sorted"],
        "coin11": coins[2]["members_sorted"],
    }
    for i in range(1, 5):
        groups[f"triple{i}"] = sorted(m["exp"] for m in triples[i]["before_note_bottom_to_top"])
    five_b = next(b for b in blocks if b["kind"] == "five")
    six_b = next(b for b in blocks if b["kind"] == "six")
    dq_b = next(b for b in blocks if b["kind"] == "domino_quad")
    groups["five"] = sorted(int(m["exp"]) for m in five_b["members_bottom_to_top"])
    groups["six"] = sorted(int(m["exp"]) for m in six_b["members_bottom_to_top"])
    groups["domino"] = sorted(int(m["exp"]) for m in dq_b["members_bottom_to_top"])
    groups["crumbs"] = sorted(int(c["exp"]) for c in d48["crumbs"])
    flat = [m for g in groups.values() for m in g]
    assert sorted(flat) == exps and len(flat) == len(set(flat)) == 48

    # ---- n = 4096 room: exact bounds (ILLUSTRATION / TESTED) ------------------
    r4096 = room_layout(4096)
    r8192 = room_layout(8192)
    assert r4096["T"] == int(room_raw["T"]) == 546
    assert r4096["F"] == int(room_raw["F"]) == 136
    assert r4096["H"] == int(room_raw["H"]) == 68
    assert r4096["Delta"] == int(room_raw["Delta"]) == 1092
    assert r4096["R0"] == -7778 and r4096["R1"] == -7778
    assert r4096["notes"] == 4 and r4096["remainder"] == 958
    assert r4096["coins"] == 341 and r4096["coins_O"] == 290
    assert len(r4096["crumbs"]) == 2 and r4096["dquads"] == 1
    assert r4096["crumbs"] == [8190, 5186]
    # builder log cross-check
    log = " ".join(room_raw.get("builder_log", []))
    for frag in ("R0=-7778", "R1=-7778 notes=4 r=958"):
        assert frag in log, (frag, log)
    # flip capacity: |R1| < (T - 1) * Delta  (via T*Delta >= 45N)
    cap_lhs = abs(r4096["R1"])
    cap_rhs = (r4096["T"] - 1) * r4096["Delta"]
    assert cap_lhs == 7778 and cap_rhs == 545 * 1092 == 595140
    assert cap_lhs < cap_rhs
    assert 45 * r4096["N"] == 368640 <= r4096["T"] * r4096["Delta"] == 546 * 1092 == 596232
    # coin supply: Delta + 20 <= 10 * #coins
    coin_lhs = r4096["Delta"] + 20
    coin_rhs = 10 * r4096["coins"]
    assert coin_lhs == 1112 and coin_rhs == 3410 and coin_lhs <= coin_rhs
    # change coins needed: 95 tens + one 8 = 96 <= 290 O-coins
    a, b = divmod(abs(r4096["remainder"]), 10)
    pay_len = a + {0: 0, 2: 2, 4: 2, 6: 1, 8: 1}[b]
    assert pay_len == 96 <= r4096["coins_O"] == 290
    # doubling: T and Delta roughly double -> buying power ~ x4
    growth = {
        "4096": {"T": r4096["T"], "Delta": r4096["Delta"], "N": r4096["N"]},
        "8192": {"T": r8192["T"], "Delta": r8192["Delta"], "N": r8192["N"]},
    }
    assert abs(r8192["T"] / r4096["T"] - 2) < 0.01
    assert abs(r8192["Delta"] / r4096["Delta"] - 2) < 0.01
    room = {
        "status": room_raw["status"],
        "n": 4096, "N": r4096["N"],
        "T": r4096["T"], "F": r4096["F"], "H": r4096["H"], "Delta": r4096["Delta"],
        "R0": r4096["R0"], "R1": r4096["R1"],
        "notes": r4096["notes"], "remainder": r4096["remainder"],
        "coins": r4096["coins"], "coins_O": r4096["coins_O"], "coins_V": r4096["coins_V"],
        "flip_capacity": {"lhs": cap_lhs, "rhs": cap_rhs,
                          "formula": "|R1| < (T - 1) Delta",
                          "also": "T Delta >= 45 N",
                          "t_delta": r4096["T"] * r4096["Delta"],
                          "fortyfive_n": 45 * r4096["N"]},
        "coin_supply": {"lhs": coin_lhs, "rhs": coin_rhs,
                        "formula": "Delta + 20 <= 10 * #coins",
                        "coins": r4096["coins"]},
        "change_coins_needed": pay_len,
        "growth": growth,
        "caveat": "ILLUSTRATION / TESTED: computed by Coins/Layout formulas, not a Lean literal",
    }

    out = {
        "source": {
            "n48": "research/beautiful/explainer/data_n48.json "
                   "(LEAN literals, exp/example-coins @ a12a6ee)",
            "room": "research/beautiful/explainer/data_room_n4096.json (ILLUSTRATION / TESTED)",
            "note": "all sets, signs, torques, orders and bounds computed exactly by "
                    "video/s18/make_data.py",
        },
        "n": n, "N": N, "Delta": Delta, "layout": layout, "rule": rule,
        "bases": bases, "exponents": exps, "groups": groups,
        "triples": triples, "triple0": triple0, "triple5": triple5,
        "leftovers": leftovers, "crumb_total": crumb_total,
        "R0": R0, "R1": R1, "flip_delta": flip_delta, "notes": notes,
        "after_notes": after_notes, "parity": parity,
        "coins": coins, "coin_cycle": cycle, "pay_sum": pay_sum,
        "room": room,
    }
    assert sum(x["pays"] for x in coins) == int(rule["coins_paying"]) == 2

    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(out, indent=2) + "\n")
    print(f"[data] wrote {OUT}")
    print(f"  n={n} N={N} Delta={Delta} R0={R0} (odd) -> R1={R1} -> notes {notes} -> {after_notes}")
    print(f"  triple 5 col 23: before {[(m['exp'], m['side']) for m in before5_members]} "
          f"({triple5['before_torque']}) -> reordered {reordered} -> final "
          f"{[(m['exp'], m['side']) for m in final5_members]} ({triple5['final_torque']})")
    print(f"  left-facing 0*82 + 1*35 + 2*47 = {left_value}")
    print(f"  triple 0 note: {triple0['before_torque']} -> {triple0['after_torque']}")
    print(f"  coins: {[c['label'] for c in coins]} torques {[c['torque'] for c in coins]}, "
          f"pay {pay_sum}")
    print(f"  room n=4096: T={room['T']} Delta={room['Delta']} R1={room['R1']} notes={room['notes']} "
          f"r={room['remainder']} coins={room['coins']} (O {room['coins_O']})")
    print(f"  flip capacity {cap_lhs} < {cap_rhs}; coin supply {coin_lhs} <= {coin_rhs}; "
          f"change coins needed {pay_len} <= {r4096['coins_O']}")
    print(f"  growth 4096 -> 8192: T {growth['4096']['T']} -> {growth['8192']['T']}, "
          f"Delta {growth['4096']['Delta']} -> {growth['8192']['Delta']}")


if __name__ == "__main__":
    main()
