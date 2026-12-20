#!/usr/bin/env python3
"""Exact, verified-data-only numbers for S20 -- "Every n".

Everything displayed in S20 is loaded from the verified files under
``research/beautiful/explainer/`` (or computed from them), never typed in by
hand:

  * ``data_n3.json``          n = 3           (the bottom of the covered range)
  * ``data_room_n4096.json``  n = 4096        (the construction cutoff)
  * ``data_n11.json``         n = 11          (checked rule example)
  * ``data_n48.json``         n = 48          (checked rule example)

Derived: the lower range [3, 4095] has 4095 - 3 + 1 = 4093 values; both example
boards are verified permutations of 1..2n split into n bases and n exponents.
Writes ``video/s20/data/s20_data.json``; ``qa_check.py`` re-checks every claim.
"""

from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXPLAINER = ROOT / "research/beautiful/explainer"
OUT = HERE / "data" / "s20_data.json"


def load(name: str) -> dict:
    path = EXPLAINER / name
    if not path.exists():
        raise SystemExit(f"missing verified data file: {path}")
    return json.loads(path.read_text())


def example(name: str) -> dict:
    d = load(name)
    n = int(d["n"])
    N = int(d["N"])
    if N != 2 * n:
        raise SystemExit(f"{name}: N={N} != 2n={2 * n}")
    roles = d["board_roles"]
    if sorted(int(k) for k in roles) != list(range(1, N + 1)):
        raise SystemExit(f"{name}: board_roles is not a partition of 1..{N}")
    bases = sorted(int(k) for k, v in roles.items() if v["role"] == "base")
    exps = sorted(int(k) for k, v in roles.items() if v["role"] == "exponent")
    if sorted(bases + exps) != list(range(1, N + 1)):
        raise SystemExit(f"{name}: roles are not a permutation of 1..{N}")
    if len(bases) != n or len(exps) != n:
        raise SystemExit(f"{name}: expected {n} bases and {n} exponents, "
                         f"got {len(bases)}/{len(exps)}")
    # Cross-check against the solution pairs lhs/rhs.
    pairs = [(int(b), int(e)) for b, e in d["lhs"] + d["rhs"]]
    if sorted(b for b, _ in pairs) != bases:
        raise SystemExit(f"{name}: lhs/rhs bases disagree with board_roles")
    if sorted(e for _, e in pairs) != exps:
        raise SystemExit(f"{name}: lhs/rhs exponents disagree with board_roles")
    # Columns must also cover 1..N exactly once (cells + exponents).
    if "columns" in d:
        seen = []
        for col in d["columns"].values():
            for cell in col["cells"]:
                seen.append(int(cell["cell"]))
                seen.append(int(cell["exp"]))
        if sorted(seen) != list(range(1, N + 1)):
            raise SystemExit(f"{name}: columns do not cover 1..{N} exactly once")
    return {
        "n": n,
        "N": N,
        "source": d.get("source", {}),
        "rule": d.get("rule", {}),
        "layout": d.get("layout", {}),
        "bases": bases,
        "exponents": exps,
        "count_bases": len(bases),
        "count_exps": len(exps),
        "ladder_O": [int(x) for x in d.get("ladder_O", [])],
        "ladder_V": [int(x) for x in d.get("ladder_V", [])],
    }


def main() -> None:
    n3 = load("data_n3.json")
    lo = int(n3["n"])
    if lo != 3:
        raise SystemExit(f"data_n3.json has n={lo}, expected 3")
    room = load("data_room_n4096.json")
    cutoff = int(room["n"])
    if cutoff != 4096 or int(room["N"]) != 2 * cutoff:
        raise SystemExit("data_room_n4096.json is not n=4096/N=8192")
    hi_low = cutoff - 1
    cert_count = hi_low - lo + 1
    if cert_count != 4093:
        raise SystemExit(f"certificate count computed as {cert_count}, expected 4093")

    ex11 = example("data_n11.json")
    ex48 = example("data_n48.json")
    for ex in (ex11, ex48):
        if not (lo <= ex["n"] < cutoff):
            raise SystemExit(f"example n={ex['n']} is not in the lower range")
        if ex["layout"].get("d") != ex["count_bases"] - ex["n"]:
            raise SystemExit(f"n={ex['n']}: layout d disagrees with count_bases - n")

    data = {
        "source": "loaded/computed from verified research/beautiful/explainer/data_*.json",
        "range": {
            "lo": lo,
            "cutoff": cutoff,
            "hi_low": hi_low,
            "cert_count": cert_count,
        },
        "examples": [ex11, ex48],
        "cutoff_room": {
            "n": cutoff,
            "N": int(room["N"]),
            "status": room.get("status", ""),
        },
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] range: {lo} .. {hi_low} ({cert_count} certificates); cutoff n = {cutoff}")
    for ex in data["examples"]:
        print(f"[data] example n={ex['n']}: {ex['count_bases']} bases, "
              f"{ex['count_exps']} exponents, N={ex['N']}, "
              f"rule={ex['rule']}")


if __name__ == "__main__":
    main()
