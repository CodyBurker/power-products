#!/usr/bin/env python3
"""Exact integer data for S15 -- "Is there room?".

The single source is research/beautiful/explainer/data_room_n4096.json, the
ILLUSTRATION record of ladder V occupancy at n = 4096 computed by the
Coins/Layout formulas and cross-checked against the cold reviewer's builder
log.  Nothing here is Lean-verified; it is exact integer arithmetic,
re-checked in ``qa_check.py`` before delivery.

Ladder V is the shorter ladder: its rungs are the even numbers

    V = [2 * m for m in 1..n  if  m odd and 4 * m > 2n]

At n = 4096 (N = 8192) that is 1024 rungs, 4098, 4102, ..., 8190 (step 4).
The strips occupy consecutive rung ranges:

    sixes' V-dominoes  136   (gold)
    free               137
    triples' w         546   (green)
    fives' w           136   (purple)
    free                69   (white, the top)

    136 + 137 + 546 + 136 + 69 = 1024.

The output is video/s15/data/s15_data.json: every number the scene displays
is read from this file (or computed from its n), never typed into the scene.
"""

from __future__ import annotations

import json
import re
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "data" / "s15_data.json"
ROOM = ROOT / "research/beautiful/explainer/data_room_n4096.json"


def v_ladder(n: int) -> list[int]:
    N = 2 * n
    return [2 * m for m in range(1, n + 1) if m % 2 == 1 and 4 * m > N]


def strip_segment(lo: int, hi: int, bottom: int, step: int) -> dict:
    assert (lo - bottom) % step == 0 and (hi - bottom) % step == 0, (lo, hi)
    assert hi >= lo, (lo, hi)
    return {
        "lo": lo,
        "hi": hi,
        "start_rung": (lo - bottom) // step,
        "count": (hi - lo) // step + 1,
    }


def main() -> None:
    t0 = time.time()
    room = json.loads(ROOM.read_text())
    n = int(room["n"])
    N = int(room["N"])
    if (n, N) != (4096, 8192):
        raise SystemExit(f"S15 expects n = 4096 / N = 8192, got {n}/{N}")
    T, F, H, Delta = (int(room["T"]), int(room["F"]),
                      int(room["H"]), int(room["Delta"]))
    V = room["V"]
    bottom, top, members = int(V["bottom"]), int(V["top"]), int(V["members"])
    step = 4
    vals = v_ladder(n)
    assert len(vals) == members, (len(vals), members)
    assert vals[0] == bottom and vals[-1] == top, (vals[0], vals[-1], bottom, top)
    assert all(b - a == step for a, b in zip(vals, vals[1:])), "V rungs not spaced by 4"
    assert bottom % 2 == 0 and top % 2 == 0

    six = strip_segment(int(V["six_V_dominoes"][0]), int(V["six_V_dominoes"][1]), bottom, step)
    tri = strip_segment(int(V["triples_w"][0]), int(V["triples_w"][1]), bottom, step)
    fiv = strip_segment(int(V["fives_w"][0]), int(V["fives_w"][1]), bottom, step)
    free_top_count = int(V["free_above_fives_w"])

    assert six["count"] == int(V["six_V_dominoes"][2]), "sixes count mismatch"
    assert tri["count"] == int(V["triples_w"][2]), "triples count mismatch"
    assert fiv["count"] == int(V["fives_w"][2]), "fives count mismatch"
    # structural checks against the Layout parameters
    assert six["count"] == 2 * H, (six["count"], 2 * H)
    assert tri["count"] == T, (tri["count"], T)
    assert fiv["count"] == F, (fiv["count"], F)
    assert six["start_rung"] == 0
    assert (tri["lo"] - six["hi"]) % step == 0 and tri["lo"] > six["hi"]
    gap1 = (tri["lo"] - six["hi"]) // step - 1
    assert fiv["start_rung"] == tri["start_rung"] + tri["count"]
    assert (top - fiv["hi"]) % step == 0 and top > fiv["hi"]
    free_top_start = fiv["start_rung"] + fiv["count"]
    free_top = (top - fiv["hi"]) // step
    assert free_top == free_top_count, (free_top, free_top_count)
    assert free_top_start + free_top == members

    total = six["count"] + gap1 + tri["count"] + fiv["count"] + free_top
    assert total == members, (total, members)
    assert sum([six["count"], gap1, tri["count"], fiv["count"], free_top]) == 1024
    assert free_top == 69 and gap1 == 137

    # Cross-check the free runs recorded in the builder log.
    log = "\n".join(room.get("builder_log", []))
    m = re.search(r"V runs \[\((\d+), (\d+)\), \((\d+), (\d+)\)\]", log)
    assert m, "builder log has no V runs line"
    runs = [(int(m.group(1)), int(m.group(2))), (int(m.group(3)), int(m.group(4)))]
    assert runs[0] == (six["hi"] + step, tri["lo"] - step), (runs[0], six["hi"], tri["lo"])
    assert runs[1] == (fiv["hi"] + step, top), (runs[1], fiv["hi"], top)
    assert (runs[0][1] - runs[0][0]) // step + 1 == gap1
    assert (runs[1][1] - runs[1][0]) // step + 1 == free_top

    segments = [
        {
            "name": "sixes_v_dominoes",
            "label": "sixes' V-dominoes",
            "short": "sixes",
            "color": "gold",
            "start_rung": six["start_rung"],
            "count": six["count"],
            "lo": six["lo"],
            "hi": six["hi"],
            "kind": "filled",
        },
        {
            "name": "free_after_sixes",
            "label": "free",
            "short": "free",
            "color": "white",
            "start_rung": six["start_rung"] + six["count"],
            "count": gap1,
            "lo": six["hi"] + step,
            "hi": tri["lo"] - step,
            "kind": "free",
        },
        {
            "name": "triples_w",
            "label": "triples' w",
            "short": "triples",
            "color": "green",
            "start_rung": tri["start_rung"],
            "count": tri["count"],
            "lo": tri["lo"],
            "hi": tri["hi"],
            "kind": "filled",
        },
        {
            "name": "fives_w",
            "label": "fives' w",
            "short": "fives",
            "color": "purple",
            "start_rung": fiv["start_rung"],
            "count": fiv["count"],
            "lo": fiv["lo"],
            "hi": fiv["hi"],
            "kind": "filled",
        },
        {
            "name": "free_top",
            "label": "free",
            "short": "free",
            "color": "white",
            "start_rung": free_top_start,
            "count": free_top,
            "lo": fiv["hi"] + step,
            "hi": top,
            "kind": "free",
        },
    ]
    assert sum(s["count"] for s in segments) == members
    for a, b in zip(segments, segments[1:]):
        assert a["start_rung"] + a["count"] == b["start_rung"], (a["name"], b["name"])

    data = {
        "source": "research/beautiful/explainer/data_room_n4096.json "
                  "(ILLUSTRATION / TESTED, Coins/Layout formulas + builder log); "
                  "re-checked exactly by video/s15/make_data.py",
        "status": room["status"],
        "illustration": True,
        "n": n,
        "N": N,
        "T": T,
        "F": F,
        "H": H,
        "Delta": Delta,
        "ladder_V": {
            "bottom": bottom,
            "top": top,
            "step": step,
            "members": members,
            "member_range": [bottom, top],
        },
        "segments": segments,
        "spare_rungs": free_top,
        "total_rungs": members,
        "crowded_rungs": members - free_top,
        "spare_percent": round(100.0 * free_top / members, 2),
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] wrote {OUT} ({time.time() - t0:.1f}s)")
    print(f"[data] n={n} N={N} ladder V: {members} rungs {bottom}..{top} step {step}")
    for s in segments:
        print(f"  {s['name']:18s} {s['count']:4d} rungs  rungs {s['start_rung']:4d}.."
              f"{s['start_rung'] + s['count'] - 1:4d}  exp {s['lo']}..{s['hi']}  ({s['color']})")
    print(f"[data] total {total} = {members}; spare {free_top} "
          f"({data['spare_percent']}% of {members}); builder V runs {runs} OK")


if __name__ == "__main__":
    main()
