#!/usr/bin/env python3
"""Exact n = 48 data for S14 -- "Everything exactly once".

Everything here is derived from the verified Lean literal data file
research/beautiful/explainer/data_n48.json (exp/example-coins @ a12a6ee,
Example/CoinsRule.lean; roles from the builder log, LEAN [X] N48.perm_ok /
N48.example_main).  Nothing is typed in by hand.

The derived file data/s14_data.json holds:
  * the 48 base cells (base, column, level) and the 48 exponent attachments
    (exp, base, column, level, side, ladder);
  * ladders O and V, blocks (with kinds), crumbs;
  * contiguous strips on each ladder (triples split into x, w, y as in S11)
    and the leftover runs (rungs not touched by triples / fives / sixes);
  * the worked trace for 37 (odd ladder -> 25 + 37 = 62 -> exponent slot of 52).
"""

from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SRC = ROOT / "research/beautiful/explainer/data_n48.json"
OUT = HERE / "data" / "s14_data.json"


def contiguous_runs(values: list[int], step: int) -> list[list[int]]:
    vals = sorted(values)
    runs: list[list[int]] = []
    for v in vals:
        if runs and v == runs[-1][1] + step:
            runs[-1][1] = v
        else:
            runs.append([v, v])
    return runs


def main() -> None:
    raw = json.loads(SRC.read_text())
    n, N = int(raw["n"]), int(raw["N"])
    assert n == 48 and N == 96, (n, N)
    board_roles = {int(k): v for k, v in raw["board_roles"].items()}
    assert sorted(board_roles) == list(range(1, N + 1)), "board_roles not 1..96"

    # ---- 48 base cells and 48 exponent attachments --------------------------
    cells = []
    for k, col in sorted(((int(k), v) for k, v in raw["columns"].items()), key=lambda kv: kv[0]):
        for c in col["cells"]:
            cells.append({
                "base": int(c["cell"]),
                "column": k,
                "level": int(c["level"]),
                "exp": int(c["exp"]),
                "side": c["side"],
            })
    assert len(cells) == 48, len(cells)
    bases = sorted(c["base"] for c in cells)
    exps = sorted(c["exp"] for c in cells)
    assert sorted(bases + exps) == list(range(1, N + 1)), "board is not a permutation of 1..96"
    for c in cells:
        br = board_roles[c["base"]]
        assert br["role"] == "base" and int(br["column"]) == c["column"] and int(br["level"]) == c["level"], c
        er = board_roles[c["exp"]]
        assert er["role"] == "exponent", (c, er)

    base_of_exp = {c["exp"]: c["base"] for c in cells}
    side_of_exp = {c["exp"]: c["side"] for c in cells}
    assert len(base_of_exp) == 48

    ladder_O = [int(m) for m in raw["ladder_O"]]
    ladder_V = [int(m) for m in raw["ladder_V"]]
    assert ladder_O == list(range(25, 96, 2)), "unexpected ladder O"
    assert ladder_V == [2 * k for k in range(25, 48, 2)], "unexpected ladder V"
    assert sorted(ladder_O + ladder_V) == exps, "ladders do not partition the exponents"
    for e in ladder_O:
        assert board_roles[e].get("ladder") == "O", e
    for e in ladder_V:
        assert board_roles[e].get("ladder") == "V", e

    blocks = []
    block_members: list[int] = []
    for b in raw["blocks_with_final_sides"]:
        members = [int(m["exp"]) for m in b["members_bottom_to_top"]]
        sides = [m["side"] for m in b["members_bottom_to_top"]]
        blocks.append({
            "index": int(b["index"]),
            "kind": b["kind"],
            "members_bottom_to_top": members,
            "sides": sides,
            "torque": int(b["torque"]),
        })
        block_members += members
    crumbs = [{"exp": int(c["exp"]), "cell": int(c["cell"]),
               "level": int(c["level"]), "side": c["side"]} for c in raw["crumbs"]]
    crumb_exps = [c["exp"] for c in crumbs]
    assert sorted(block_members + crumb_exps) == exps, "blocks + crumbs do not partition the exponents"
    kinds = [b["kind"] for b in blocks]
    assert kinds.count("triple") == 6 and kinds.count("five") == 1 and kinds.count("six") == 1
    assert kinds.count("domino_quad") == 1 and kinds.count("coin") == 3
    assert len(crumbs) == 3

    # ---- worked trace: 37 -> 25 + 37 = 62 -> exponent slot of 52 ------------
    assert 37 in ladder_O
    triple0 = next(b for b in blocks if b["index"] == 0 and b["kind"] == "triple")
    x, w, y = triple0["members_bottom_to_top"]  # S11 order: x, w, y (bottom to top)
    assert x + y == w == 62 and (x, y) == (25, 37), (x, y, w)
    assert base_of_exp[37] == 52 and side_of_exp[37] == "R"
    cell37 = next(c for c in cells if c["exp"] == 37)
    assert (cell37["column"], cell37["level"]) == (13, 2), cell37

    # ---- strips (contiguous runs on a ladder) and leftover runs ------------
    step = {"O": 2, "V": 4}
    ladder_of = {e: "O" for e in ladder_O}
    ladder_of.update({e: "V" for e in ladder_V})

    strips = []

    def add_strip(ladder: str, kind: str, name: str, members: list[int]) -> None:
        runs = contiguous_runs(members, step[ladder])
        assert runs, (ladder, kind, members)
        for lo, hi in runs:
            n_rungs = (hi - lo) // step[ladder] + 1
            assert n_rungs == len([m for m in members if lo <= m <= hi]), (kind, lo, hi)
            strips.append({
                "ladder": ladder, "kind": kind, "name": name,
                "start": lo, "end": hi, "count": n_rungs,
                "members": sorted(m for m in members if lo <= m <= hi),
            })

    triples = [b for b in blocks if b["kind"] == "triple"]
    x_members, y_members, w_members = [], [], []
    for b in triples:
        ms = b["members_bottom_to_top"]
        assert len(ms) == 3
        w_c = next(m for m in ms if sum(ms) == 2 * m)
        others = sorted(m for m in ms if m != w_c)
        assert others[0] + others[1] == w_c
        x_members.append(others[0])
        y_members.append(others[1])
        w_members.append(w_c)
        assert ladder_of[others[0]] == "O" and ladder_of[others[1]] == "O"
        assert ladder_of[w_c] == "V"
    add_strip("O", "triple", "x", x_members)
    add_strip("O", "triple", "y", y_members)
    add_strip("V", "triple", "w", w_members)
    for kind in ("five", "six", "domino_quad", "coin"):
        for b in [b for b in blocks if b["kind"] == kind]:
            members = b["members_bottom_to_top"]
            for lad in ("O", "V"):
                sub = [m for m in members if ladder_of[m] == lad]
                if sub:
                    add_strip(lad, kind, kind, sub)
    for cr in crumbs:
        add_strip(ladder_of[cr["exp"]], "crumb", "crumb", [cr["exp"]])

    # Every exponent is in exactly one strip; no strip overlaps another.
    covered = [m for s in strips for m in s["members"]]
    assert sorted(covered) == exps, "strips do not partition the exponents"
    assert len(covered) == len(set(covered)), "duplicate strip member"

    core = set()
    for b in blocks:
        if b["kind"] in ("triple", "five", "six"):
            core.update(b["members_bottom_to_top"])
    leftover = {}
    for lad, members in (("O", ladder_O), ("V", ladder_V)):
        left = [m for m in members if m not in core]
        runs = contiguous_runs(left, step[lad])
        leftover[lad] = [{"start": lo, "end": hi,
                          "count": (hi - lo) // step[lad] + 1} for lo, hi in runs]
    assert leftover["O"] == [{"start": 55, "end": 57, "count": 2},
                             {"start": 69, "end": 95, "count": 14}], leftover["O"]
    assert leftover["V"] == [{"start": 58, "end": 58, "count": 1},
                             {"start": 90, "end": 94, "count": 2}], leftover["V"]
    rest = set(exps) - core
    assert rest == set(m for lad in ("O", "V")
                       for r in leftover[lad]
                       for m in range(r["start"], r["end"] + 1, step[lad]))

    out = {
        "source": "derived from research/beautiful/explainer/data_n48.json (LEAN literals, exp/example-coins @ a12a6ee)",
        "n": n,
        "N": N,
        "count_bases": len(bases),
        "count_exps": len(exps),
        "bases": bases,
        "exponents": exps,
        "cells": cells,
        "base_of_exp": {str(k): v for k, v in sorted(base_of_exp.items())},
        "side_of_exp": {str(k): v for k, v in sorted(side_of_exp.items())},
        "ladder_O": ladder_O,
        "ladder_V": ladder_V,
        "blocks": blocks,
        "crumbs": crumbs,
        "strips": strips,
        "leftover_runs": leftover,
        "trace": {
            "number": 37,
            "ladder": "O",
            "triple_index": 0,
            "x": x, "y": y, "w": w,
            "relation": "25 + 37 = 62",
            "base": 52, "side": "R", "column": 13, "level": 2,
        },
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(out, indent=2) + "\n")
    print(f"[data] wrote {OUT}")
    print(f"[data] n=48 N=96 bases={len(bases)} exps={len(exps)}; "
          f"trace {x} + {y} = {w} -> base {base_of_exp[37]} ({side_of_exp[37]}); "
          f"strips={len(strips)}; leftover O={leftover['O']} V={leftover['V']}")


if __name__ == "__main__":
    main()
