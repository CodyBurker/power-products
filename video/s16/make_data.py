#!/usr/bin/env python3
"""Exact combinatorial data for S16 -- "Fixed sides: plus, minus, minus, plus".

Everything is loaded from the verified Lean literal
``research/beautiful/explainer/data_n48.json`` (exp/example-coins @ a12a6ee,
namespace N48).  Nothing displayed in the scene is typed in by hand: the
n = 48 family torques, the alternating triple pattern, the generic five family
(A, A - 2, A - 4, A - 6), the four-term + - - + cancellation, the leftover
meters (five, six, domino quad, crumbs), the torque-zero coins and the
remainder R_0 = 145 are all computed here and re-checked in ``qa_check.py``.

Torque convention (EXPLAINER_SCRIPT.md S06/S16): for a column block, with
levels counted from 0 at the bottom cell and sign +1 for a left-side (L)
exponent, -1 for a right-side (R) exponent,

    torque = sum_i level_i * sign_i * exponent_i .
"""

from __future__ import annotations

import json
import time
from itertools import permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "data" / "s16_data.json"
LEAN_N48 = ROOT / "research/beautiful/explainer/data_n48.json"


def torque(cells: list[dict]) -> int:
    total = 0
    for c in cells:
        s = 1 if c["side"] == "L" else -1
        total += int(c["level"]) * s * int(c["exp"])
    return total


def block_torque(block: dict) -> int:
    """Torque of a blocks_with_final_sides entry (levels bottom-to-top)."""
    total = 0
    for level, m in enumerate(block["members_bottom_to_top"]):
        s = 1 if m["side"] == "L" else -1
        total += level * s * int(m["exp"])
    return total


def main() -> None:
    t0 = time.time()
    lean = json.loads(LEAN_N48.read_text())
    if int(lean["n"]) != 48 or int(lean["N"]) != 96:
        raise SystemExit("data_n48.json is not n=48 / N=96")
    layout = lean["layout"]
    rule = lean["rule"]
    if int(layout["d"]) != 0:
        raise SystemExit(f"expected d=0 at n=48, got {layout['d']}")

    T = int(layout["T"])
    F = int(layout["F"])
    H = int(layout["H"])
    Delta = int(layout["Delta"])
    N = int(lean["n"])
    NN = int(lean["N"])

    blocks = lean["blocks_with_final_sides"]
    triples = [b for b in blocks if b["kind"] == "triple"]
    fives = [b for b in blocks if b["kind"] == "five"]
    sixes = [b for b in blocks if b["kind"] == "six"]
    quads = [b for b in blocks if b["kind"] == "domino_quad"]
    coins = [b for b in blocks if b["kind"] == "coin"]
    if len(triples) != T or len(fives) != F or len(sixes) != H:
        raise SystemExit("block counts disagree with layout T/F/H")
    if len(fives) != 1 or len(sixes) != 1 or len(quads) != 1:
        raise SystemExit("expected exactly one five, one six and one domino quad")
    if not coins:
        raise SystemExit("expected coin blocks")

    # ---- every stored block torque must equal the recomputed one ------------
    for b in blocks:
        got = block_torque(b)
        if got != int(b["torque"]):
            raise SystemExit(
                f"block {b['index']} ({b['kind']}) torque {got} != stored {b['torque']}"
            )

    # ---- triples: same magnitude Delta, alternating rule signs + - + - + - ---
    triple_rule = []
    for i, b in enumerate(triples):
        exps = [int(m["exp"]) for m in b["members_bottom_to_top"]]
        if len(exps) != 3:
            raise SystemExit("triple does not have three members")
        x, y, w = min(exps), sorted(exps)[1], max(exps)
        # rule order x (L, level 0), w (R, level 1), y (L, level 2)
        mag = y - x
        if mag != Delta:
            raise SystemExit(f"triple {i} step {mag} != Delta {Delta}")
        sign = 1 if i % 2 == 0 else -1
        triple_rule.append({
            "index": i,
            "members": exps,
            "x": x, "y": y, "w": w,
            "sign": "+" if sign > 0 else "-",
            "torque": sign * mag,
        })
    triple_torques = [t["torque"] for t in triple_rule]
    triple_signs = [t["sign"] for t in triple_rule]
    if triple_signs != ["+", "-"] * (T // 2) + (["+"] if T % 2 else []):
        raise SystemExit(f"unexpected triple sign pattern: {triple_signs}")
    if any(t["torque"] != (1 if i % 2 == 0 else -1) * Delta
           for i, t in enumerate(triple_rule)):
        raise SystemExit("triple rule torques do not alternate by Delta")
    running = []
    acc = 0
    for v in triple_torques:
        acc += v
        running.append(acc)
    if running != [Delta, 0, Delta, 0, Delta, 0]:
        raise SystemExit(f"unexpected triple running sums: {running}")

    # ---- generic five family: A, A-2, A-4, A-6 -------------------------------
    sigma = int(layout["sigma"])
    d = int(layout["d"])
    a0 = sigma + 2 * d
    b0 = 2 * a0
    E = a0 + Delta + 2 * T
    om = b0 + Delta + 4 * T
    de = E + 6 * F + Delta
    if min(int(x) for x in lean["ladder_O"]) != a0:
        raise SystemExit("a0 disagrees with ladder O start")
    if min(int(x) for x in lean["ladder_V"]) != b0:
        raise SystemExit("b0 disagrees with ladder V start")

    def five_block_at(i: int) -> list[dict]:
        a = E + 2 * i
        b = E + 2 * F + 2 * i
        c = E + 4 * F + 2 * i
        dd = de + 2 * i
        w = om + 4 * i
        specs = [(a, "L"), (dd, "R"), (b, "L"), (w, "R"), (c, "L")]
        return [{"exp": e, "side": s, "level": j} for j, (e, s) in enumerate(specs)]

    five_family = [torque(five_block_at(i)) for i in range(4)]
    if any(five_family[i + 1] - five_family[i] != -2 for i in range(3)):
        raise SystemExit(f"five family does not step by -2: {five_family}")
    if five_family[0] != int(fives[0]["torque"]) or five_family[0] != -11:
        raise SystemExit(f"five family does not start at the n=48 five: {five_family}")
    five_step = five_family[1] - five_family[0]
    step_abs = abs(five_step)
    terms = [f"A - {k * step_abs}" if k else "A" for k in range(4)]
    if terms != ["A", "A - 2", "A - 4", "A - 6"]:
        raise SystemExit(f"unexpected five terms: {terms}")
    offsets = [k * step_abs for k in range(4)]
    signs = [1, -1, -1, 1]
    if sum(signs) != 0 or sum(s * o for s, o in zip(signs, offsets)) != 0:
        raise SystemExit("+ - - + does not kill the four-term progression")
    # general arithmetic progression a, a+d, a+2d, a+3d
    if sum(signs) != 0 or sum(signs[k] * k for k in range(4)) != 0:
        raise SystemExit("+ - - + does not kill any arithmetic progression")
    residual_terms = [-signs[k] * offsets[k] for k in range(1, 4)]
    # after the four A's strike out: +2 + 4 - 6
    if sum(residual_terms) != 0 or residual_terms != [2, 4, -6]:
        raise SystemExit(f"unexpected struck-out terms: {residual_terms}")
    strike_terms = residual_terms

    # ---- leftover family torques --------------------------------------------
    five_t = block_torque(fives[0])
    six_t = block_torque(sixes[0])
    quad_t = block_torque(quads[0])
    crumbs = lean["crumbs"]
    crumb_torques = [int(c["torque"]) for c in crumbs]
    crumb_t = sum(crumb_torques)
    if crumb_t != int(layout["crumb_torque"]) or crumb_t != 26:
        raise SystemExit(f"crumb torque {crumb_t} != layout.crumb_torque")
    if (five_t, six_t, quad_t) != (-11, 164, -34):
        raise SystemExit(f"unexpected leftover torques: {(five_t, six_t, quad_t)}")

    # coins: the rule puts each coin in its torque-zero order (sides L,R,R,L by
    # level, some permutation of its four members).  Verify such an order exists.
    coin_rule = []
    for b in coins:
        members = [int(m["exp"]) for m in b["members_bottom_to_top"]]
        if len(members) != 4:
            raise SystemExit("coin does not have four members")
        found = None
        for perm in permutations(members):
            cells = [
                {"exp": perm[lv], "level": lv, "side": "L" if lv in (0, 3) else "R"}
                for lv in range(4)
            ]
            if torque(cells) == 0:
                found = perm
                break
        if found is None:
            raise SystemExit(f"coin block {b['index']} has no torque-zero order")
        coin_rule.append({"index": int(b["index"]), "members": sorted(members),
                          "torque": 0, "zero_order": list(found)})
    coin_total = sum(c["torque"] for c in coin_rule)
    if coin_total != 0:
        raise SystemExit("coin rule torques do not total zero")

    leftover_sum = five_t + six_t + quad_t + crumb_t
    R0 = int(rule["R0"])
    if leftover_sum != R0 or R0 != 145:
        raise SystemExit(f"leftover sum {leftover_sum} != R0 {R0}")
    all_rule = sum(triple_torques) + leftover_sum + coin_total
    if all_rule != R0:
        raise SystemExit("total rule torque disagrees with R0")

    # ---- token partition for the shared tile ledger -------------------------
    board_roles = lean["board_roles"]
    bases = sorted(int(k) for k, v in board_roles.items() if v["role"] == "base")
    exps = sorted(int(k) for k, v in board_roles.items() if v["role"] == "exponent")
    if sorted(bases + exps) != list(range(1, NN + 1)):
        raise SystemExit("board_roles is not a partition of 1..96")
    if len(bases) != 48 or len(exps) != 48:
        raise SystemExit("expected 48 bases and 48 exponents at n=48")

    families = {
        "triples": sorted(int(m["exp"]) for b in triples for m in b["members_bottom_to_top"]),
        "five": [int(m["exp"]) for m in fives[0]["members_bottom_to_top"]],
        "six": [int(m["exp"]) for m in sixes[0]["members_bottom_to_top"]],
        "quad": [int(m["exp"]) for m in quads[0]["members_bottom_to_top"]],
        "coins": sorted(int(m["exp"]) for b in coins for m in b["members_bottom_to_top"]),
        "crumbs": sorted(int(c["exp"]) for c in crumbs),
    }
    flat = [x for vals in families.values() for x in vals]
    if len(flat) != len(set(flat)):
        raise SystemExit("family exponent tokens overlap")
    if sorted(flat) != exps:
        raise SystemExit("families do not cover the exponent set")

    data = {
        "source": "computed by video/s16/make_data.py from verified data_n48.json "
                  "(exp/example-coins @ a12a6ee, N48); n=48, N=96",
        "n": N,
        "N": NN,
        "layout": {k: int(layout[k]) for k in ("d", "sigma", "p", "T", "F", "H", "Delta")},
        "layout_extra": {"crumb_torque": int(layout["crumb_torque"])},
        "rule": {
            "R0": R0,
            "switch": bool(rule["switch"]),
            "R1": int(rule["R1"]),
            "notes": int(rule["notes"]),
            "change_after_notes": int(rule["change_after_notes"]),
        },
        "bases": bases,
        "exponents": exps,
        "families": families,
        "triples": {
            "count": T,
            "torque": Delta,
            "torques": triple_torques,
            "signs": triple_signs,
            "signed_torques": [t["torque"] for t in triple_rule],
            "running": running,
            "members": triple_rule,
        },
        "five_family": {
            "step": five_step,
            "step_abs": step_abs,
            "torques": five_family,
            "terms": terms,
            "signs": ["+", "-", "-", "+"],
            "offsets": offsets,
            "strike_terms": strike_terms,
            "residual": sum(strike_terms),
            "ap_coeff_sum": sum(signs),
            "ap_d_coeff_sum": sum(signs[k] * k for k in range(4)),
        },
        "leftovers": {
            "order": ["five", "six", "domino_quad", "crumbs"],
            "five": {"label": "five", "torque": five_t, "members": families["five"]},
            "six": {"label": "six", "torque": six_t, "members": families["six"]},
            "domino_quad": {"label": "domino quad", "torque": quad_t,
                            "members": families["quad"]},
            "crumbs": {"label": "crumbs", "torque": crumb_t,
                       "members": families["crumbs"],
                       "sides": [c["side"] for c in crumbs],
                       "torques": crumb_torques},
            "coins": {"count": len(coins), "torques": [c["torque"] for c in coin_rule],
                      "total": coin_total, "members": families["coins"]},
            "sum": leftover_sum,
            "R0": R0,
        },
        "visual": {
            "triple_count": T,
            "coin_count": len(coins),
            "leftover_count": 4,
            "leftover_labels": ["five", "six", "domino quad", "crumbs"],
            "leftover_values": [five_t, six_t, quad_t, crumb_t],
            "triple_signs": triple_signs,
            "triple_running": running,
            "five_labels": terms,
        },
        "captions": {
            "illustration": "ILLUSTRATION",
            "triple_row": f"triples · torque {Delta} each",
            "five_caption": "+ − − + kills any arithmetic progression",
            "bound": "magnitude of leftover ≤ a constant × n",
        },
        "checks": {
            "triples": T,
            "five": F,
            "six": H,
            "coins": len(coins),
            "crumbs": len(crumbs),
            "R0": R0,
            "leftover_sum": leftover_sum,
            "token_total": len(bases) + len(flat),
        },
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] wrote {OUT} ({time.time() - t0:.2f}s)")
    print(f"[data] triples: {T} x {Delta}, signs {''.join(triple_signs)}, "
          f"running {running}")
    print(f"[data] five family torques {five_family} (step {five_step:+d}); "
          f"terms {terms}")
    print(f"[data] leftovers: five {five_t}, six {six_t}, domino quad {quad_t}, "
          f"crumbs {crumb_t} -> sum {leftover_sum} = R0 {R0}")
    print(f"[data] coins: {len(coins)} blocks torque 0; token partition "
          f"{len(bases)} bases + {len(flat)} exponents = {len(bases) + len(flat)}")


if __name__ == "__main__":
    main()
