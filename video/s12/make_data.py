#!/usr/bin/env python3
"""Exact combinatorial data for S12 -- "Fives and sixes".

Everything is loaded from the verified Lean literal
``research/beautiful/explainer/data_n48.json`` (exp/example-coins @ a12a6ee,
namespace N48).  Nothing displayed in the scene is typed in by hand: the five
and six blocks, their cells, sides, sums, torques, the free rungs and the
generic sliding-family torques are all computed here and re-checked in
``qa_check.py`` before delivery.

Torque convention (EXPLAINER_SCRIPT.md S06/S12): for a column block, with
levels counted from 0 at the bottom cell and sign +1 for a left-side (L)
exponent, -1 for a right-side (R) exponent,

    torque = sum_i level_i * sign_i * exponent_i .
"""

from __future__ import annotations

import json
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "data" / "s12_data.json"
LEAN_N48 = ROOT / "research/beautiful/explainer/data_n48.json"


def torque(cells: list[dict]) -> int:
    total = 0
    for c in cells:
        s = 1 if c["side"] == "L" else -1
        total += int(c["level"]) * s * int(c["exp"])
    return total


def runs(values: list[int], step: int) -> list[list[int]]:
    """Maximal runs of consecutive ladder values (step 2 on O, 4 on V)."""
    out: list[list[int]] = []
    for v in sorted(values):
        if out and v == out[-1][1] + step:
            out[-1][1] = v
        else:
            out.append([v, v])
    return out


def main() -> None:
    t0 = time.time()
    lean = json.loads(LEAN_N48.read_text())
    if int(lean["n"]) != 48 or int(lean["N"]) != 96:
        raise SystemExit("data_n48.json is not n=48 / N=96")
    layout = lean["layout"]
    if int(layout["d"]) != 0:
        raise SystemExit(f"expected d=0 at n=48, got {layout['d']}")

    columns = lean["columns"]
    col_of = {}
    for k, col in columns.items():
        for c in col["cells"]:
            e = int(c["exp"])
            if e in col_of:
                raise SystemExit(f"exponent {e} appears in two columns")
            col_of[e] = {
                "column": int(k), "cell": int(c["cell"]), "level": int(c["level"]),
                "side": c["side"],
            }
    if sorted(col_of) != list(range(1, 97)) and False:
        pass
    bases = sorted(int(k) for k, v in lean["board_roles"].items() if v["role"] == "base")
    exps = sorted(int(k) for k, v in lean["board_roles"].items() if v["role"] == "exponent")
    if sorted(bases + exps) != list(range(1, 97)):
        raise SystemExit("board_roles is not a partition of 1..96")
    if len(bases) != 48 or len(exps) != 48:
        raise SystemExit("expected 48 bases and 48 exponents at n=48")
    if sorted(col_of) != exps:
        raise SystemExit("column exponents do not match board_roles exponents")

    # Column torques must match the verified literals.
    for k, col in columns.items():
        got = torque(col["cells"])
        if got != int(col["torque"]):
            raise SystemExit(f"column {k} torque {got} != stored {col['torque']}")

    blocks = lean["blocks_with_final_sides"]
    fives = [b for b in blocks if b["kind"] == "five"]
    sixes = [b for b in blocks if b["kind"] == "six"]
    triples = [b for b in blocks if b["kind"] == "triple"]
    if len(fives) != int(layout["F"]) or len(sixes) != int(layout["H"]):
        raise SystemExit("number of fives/sixes disagrees with layout F/H")
    if len(fives) != 1 or len(sixes) != 1:
        raise SystemExit("n=48 must have exactly one five and one six")
    five_block, six_block = fives[0], sixes[0]

    def enrich(block: dict, expect_col: int) -> list[dict]:
        rows = []
        for m in block["members_bottom_to_top"]:
            e = int(m["exp"])
            info = col_of[e]
            if info["column"] != expect_col:
                raise SystemExit(f"exponent {e} not on column {expect_col}")
            if info["side"] != m["side"]:
                raise SystemExit(f"side mismatch for exponent {e}")
            rows.append({
                "exp": e, "side": m["side"], "cell": info["cell"],
                "level": info["level"], "column": info["column"],
            })
        rows.sort(key=lambda r: r["level"])
        if [r["level"] for r in rows] != list(range(len(rows))):
            raise SystemExit(f"block on column {expect_col} is not a level ladder")
        got_t = torque(rows)
        if got_t != int(block["torque"]):
            raise SystemExit(f"block torque {got_t} != stored {block['torque']}")
        if sum((1 if r["side"] == "L" else -1) * r["exp"] for r in rows) != 0:
            raise SystemExit("block signed sum is not zero")
        return rows

    five_rows = enrich(five_block, 5)
    six_rows = enrich(six_block, 3)
    if [r["exp"] for r in five_rows] != [49, 67, 51, 86, 53]:
        raise SystemExit(f"unexpected five order: {[r['exp'] for r in five_rows]}")
    if [r["exp"] for r in six_rows] != [50, 54, 65, 63, 61, 59]:
        raise SystemExit(f"unexpected six order: {[r['exp'] for r in six_rows]}")
    if [r["side"] for r in five_rows] != ["L", "R", "L", "R", "L"]:
        raise SystemExit("unexpected five sides")
    if [r["side"] for r in six_rows] != ["R", "L", "R", "L", "R", "L"]:
        raise SystemExit("unexpected six sides")

    # Five equation: three numbers on one side, two on the other.
    five_lhs = sorted(r["exp"] for r in five_rows if r["side"] == "L")
    five_rhs = sorted(r["exp"] for r in five_rows if r["side"] == "R")
    if len(five_lhs) != 3 or len(five_rhs) != 2:
        raise SystemExit("the five is not 3 against 2")
    if sum(five_lhs) != sum(five_rhs):
        raise SystemExit("the five does not balance")

    # Six equations: V-domino against two O-dominoes.
    # Block order: (w,R),(w+4,L),(x+2,R),(x,L),(y+2,R),(y,L).
    pairs = [six_rows[0:2], six_rows[2:4], six_rows[4:6]]
    pair_vals = []
    for pr in pairs:
        if pr[0]["side"] != "R" or pr[1]["side"] != "L":
            raise SystemExit("unexpected six pair orientation")
        pair_vals.append(abs(pr[1]["exp"] - pr[0]["exp"]))
    v_dom, o_dom1, o_dom2 = pairs
    for r in v_dom:
        if lean["board_roles"][str(r["exp"])]["ladder"] != "V":
            raise SystemExit("V domino member is not on the V ladder")
    for r in o_dom1 + o_dom2:
        if lean["board_roles"][str(r["exp"])]["ladder"] != "O":
            raise SystemExit("O domino member is not on the O ladder")
    if abs(v_dom[1]["exp"] - v_dom[0]["exp"]) != 4:
        raise SystemExit("V domino step is not 4")
    if abs(o_dom1[1]["exp"] - o_dom1[0]["exp"]) != 2 or abs(o_dom2[1]["exp"] - o_dom2[0]["exp"]) != 2:
        raise SystemExit("O domino step is not 2")
    if pair_vals[0] != pair_vals[1] + pair_vals[2]:
        raise SystemExit("the six does not balance")

    # Ladders and the state split: S11 placed the triples; S12 places the five
    # and the six; the rest stay on the ladders.
    ladder_O = [int(v) for v in lean["ladder_O"]]
    ladder_V = [int(v) for v in lean["ladder_V"]]
    if len(ladder_O) != 36 or len(ladder_V) != 12:
        raise SystemExit(f"unexpected ladder sizes: {len(ladder_O)}, {len(ladder_V)}")
    if sorted(ladder_O + ladder_V) != exps:
        raise SystemExit("ladders are not the exponent set")
    for e in ladder_O:
        if lean["board_roles"][str(e)]["ladder"] != "O":
            raise SystemExit(f"{e} ladder role is not O")
    for e in ladder_V:
        if lean["board_roles"][str(e)]["ladder"] != "V":
            raise SystemExit(f"{e} ladder role is not V")

    triple_members = sorted(int(m["exp"]) for b in triples for m in b["members_bottom_to_top"])
    five_members = [r["exp"] for r in five_rows]
    six_members = [r["exp"] for r in six_rows]
    placed_after = sorted(triple_members + five_members + six_members)
    if len(set(placed_after)) != len(placed_after):
        raise SystemExit("placed exponents overlap")
    free_O = [e for e in ladder_O if e not in set(placed_after)]
    free_V = [e for e in ladder_V if e not in set(placed_after)]
    if free_O != [55, 57] + list(range(69, 96, 2)):
        raise SystemExit(f"unexpected free O rungs: {free_O}")
    if free_V != [58, 90, 94]:
        raise SystemExit(f"unexpected free V rungs: {free_V}")
    if len(free_O) + len(free_V) != 19:
        raise SystemExit("expected 19 free rungs after S12")

    # Initial ladder tokens: everything not already placed by the triples.
    init_O = [e for e in ladder_O if e not in set(triple_members)]
    init_V = [e for e in ladder_V if e not in set(triple_members)]
    if sorted(init_O + init_V) != sorted(five_members + six_members + free_O + free_V):
        raise SystemExit("initial ladder tokens inconsistent")

    # Generic sliding families, exactly as the Lean parameters define them
    # (Coins/Layout.lean Params.five / Params.six).
    T, F, H, Delta = int(layout["T"]), int(layout["F"]), int(layout["H"]), int(layout["Delta"])
    a0 = int(layout["sigma"]) + 2 * int(layout["d"])
    b0 = 2 * a0
    E = a0 + Delta + 2 * T
    om = b0 + Delta + 4 * T
    de = E + 6 * F + Delta
    if T != len(triples) or F != 1 or H != 1:
        raise SystemExit("layout T/F/H disagree with blocks")
    if min(ladder_O) != a0 or min(ladder_V) != b0:
        raise SystemExit("a0/b0 disagree with ladder starts")
    if E != 49 or om != 86 or de != 67:
        raise SystemExit(f"unexpected params E={E} om={om} de={de}")

    def five_block_at(i: int) -> list[dict]:
        a = E + 2 * i
        b = E + 2 * F + 2 * i
        c = E + 4 * F + 2 * i
        d = de + 2 * i
        w = om + 4 * i
        # fiveB a+ d- b+ w- c+
        specs = [(a, "L"), (d, "R"), (b, "L"), (w, "R"), (c, "L")]
        return [{"exp": e, "side": s, "level": j} for j, (e, s) in enumerate(specs)]

    def six_block_at(j: int) -> list[dict]:
        w = b0 + 8 * j
        x = de - 4 - 4 * j
        y = de - 4 - 4 * H - 4 * j
        # sixB w- (w+4)+ (x+2)- x+ (y+2)- y+
        specs = [(w, "R"), (w + 4, "L"), (x + 2, "R"), (x, "L"), (y + 2, "R"), (y, "L")]
        return [{"exp": e, "side": s, "level": lv} for lv, (e, s) in enumerate(specs)]

    got_five0 = [(r["exp"], r["side"]) for r in five_block_at(0)]
    want_five0 = [(r["exp"], r["side"]) for r in five_rows]
    if got_five0 != want_five0:
        raise SystemExit("Params.five formula does not reproduce the n=48 five block")
    got_six0 = [(r["exp"], r["side"]) for r in six_block_at(0)]
    want_six0 = [(r["exp"], r["side"]) for r in six_rows]
    if got_six0 != want_six0:
        raise SystemExit("Params.six formula does not reproduce the n=48 six block")

    five_family = [torque(five_block_at(i)) for i in range(4)]
    six_family = [torque(six_block_at(j)) for j in range(3)]
    if any(five_family[i + 1] - five_family[i] != -2 for i in range(len(five_family) - 1)):
        raise SystemExit(f"fives do not step down by 2: {five_family}")
    if len(set(six_family)) != 1:
        raise SystemExit(f"sixes do not share one torque: {six_family}")
    if six_family[0] != b0 + 2 * de - 16 - 4 * H:
        raise SystemExit("six torque disagrees with six_D formula")

    # Everything that is on the board at the start of S12.
    triple_badges = []
    for b in triples:
        for m in b["members_bottom_to_top"]:
            e = int(m["exp"])
            info = col_of[e]
            triple_badges.append({
                "exp": e, "side": m["side"], "cell": info["cell"],
                "level": info["level"], "column": info["column"],
                "block": int(b["index"]),
            })
    triple_badges.sort(key=lambda r: r["exp"])
    if sorted(r["exp"] for r in triple_badges) != triple_members:
        raise SystemExit("triple badge table mismatch")

    data = {
        "source": "computed by video/s12/make_data.py from verified data_n48.json "
                  "(exp/example-coins @ a12a6ee, N48); n=48, N=96",
        "n": 48,
        "N": 96,
        "layout": {k: int(layout[k]) for k in ("d", "sigma", "p", "T", "F", "H", "Delta")},
        "bases": bases,
        "exponents": exps,
        "ladders": {"O": ladder_O, "V": ladder_V},
        "columns": {
            k: {
                "cells": [
                    {"cell": int(c["cell"]), "level": int(c["level"]),
                     "exp": int(c["exp"]), "side": c["side"]}
                    for c in col["cells"]
                ],
                "torque": int(col["torque"]),
            }
            for k, col in columns.items()
        },
        "five": {
            "block_index": int(five_block["index"]),
            "members": five_rows,
            "order": five_members,
            "lhs_terms": five_lhs,
            "rhs_terms": five_rhs,
            "lhs_sum": sum(five_lhs),
            "rhs_sum": sum(five_rhs),
            "torque": int(five_block["torque"]),
            "column": 5,
        },
        "six": {
            "block_index": int(six_block["index"]),
            "members": six_rows,
            "order": six_members,
            "v_domino": [r["exp"] for r in v_dom],
            "o_dominoes": [[r["exp"] for r in o_dom1], [r["exp"] for r in o_dom2]],
            "lhs_terms": [max(v_dom[0]["exp"], v_dom[1]["exp"]), min(v_dom[0]["exp"], v_dom[1]["exp"])],
            "lhs_value": pair_vals[0],
            "rhs_pairs": [
                [max(o_dom1[0]["exp"], o_dom1[1]["exp"]), min(o_dom1[0]["exp"], o_dom1[1]["exp"])],
                [max(o_dom2[0]["exp"], o_dom2[1]["exp"]), min(o_dom2[0]["exp"], o_dom2[1]["exp"])],
            ],
            "rhs_values": [pair_vals[1], pair_vals[2]],
            "rhs_value": pair_vals[1] + pair_vals[2],
            "step_four": abs(v_dom[1]["exp"] - v_dom[0]["exp"]),
            "step_two": [pair_vals[1], pair_vals[2]],
            "torque": int(six_block["torque"]),
            "column": 3,
        },
        "triple_badges": triple_badges,
        "triple_members": triple_members,
        "initial_ladders": {"O": init_O, "V": init_V},
        "placed": placed_after,
        "free_runs": {"O": runs(free_O, 2), "V": runs(free_V, 4)},
        "free": {"O": free_O, "V": free_V},
        "family": {
            "E": E, "om": om, "de": de, "a0": a0, "b0": b0,
            "five_torques": five_family,
            "five_step": -2,
            "six_torques": six_family,
            "six_torque": six_family[0],
            "five_blocks": [
                [[r["exp"], r["side"]] for r in five_block_at(i)]
                for i in range(4)
            ],
            "six_blocks": [
                [[r["exp"], r["side"]] for r in six_block_at(j)]
                for j in range(3)
            ],
        },
        "checks": {
            "bases_count": len(bases),
            "exponents_count": len(exps),
            "triples": len(triples),
            "fives": len(fives),
            "sixes": len(sixes),
            "free_count": len(free_O) + len(free_V),
            "initial_ladder_count": len(init_O) + len(init_V),
        },
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] wrote {OUT} ({time.time() - t0:.2f}s)")
    print(f"[data] five: {'+'.join(map(str, five_lhs))} = {'+'.join(map(str, five_rhs))} "
          f"= {data['five']['lhs_sum']}; order {five_members}; torque {data['five']['torque']}")
    print(f"[data] six: {data['six']['lhs_terms'][0]}-{data['six']['lhs_terms'][1]} = "
          f"({data['six']['rhs_pairs'][0][0]}-{data['six']['rhs_pairs'][0][1]}) + "
          f"({data['six']['rhs_pairs'][1][0]}-{data['six']['rhs_pairs'][1][1]}) = "
          f"{data['six']['lhs_value']}; order {six_members}; torque {data['six']['torque']}")
    print(f"[data] family five torques {five_family} (step -2); six torques {six_family} (equal)")
    print(f"[data] free runs O={data['free_runs']['O']} V={data['free_runs']['V']} "
          f"({data['checks']['free_count']} unused rungs)")


if __name__ == "__main__":
    main()
