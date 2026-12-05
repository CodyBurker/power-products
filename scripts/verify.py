#!/usr/bin/env python3
"""Independent verifier for Power Products solutions (untrusted, but deliberately simple).

Depends on nothing outside the standard library. A solution for n is valid when
  * the pairs use every integer 1..2n exactly once, and
  * prod_{(a,b) in lhs} a^b == prod_{(c,d) in rhs} c^d.

Equality is checked by comparing prime-exponent vectors (trial-division factorisation), and,
when the numbers are small enough, also by direct big-integer evaluation.

Usage:
  scripts/verify.py                    # verify every entry in data/solutions.json
  scripts/verify.py path/to/file.json  # same, for another file
"""
from __future__ import annotations

import json
import sys
from collections import Counter
from pathlib import Path

Pair = tuple[int, int]


def factor(x: int) -> dict[int, int]:
    out: dict[int, int] = {}
    d = 2
    while d * d <= x:
        while x % d == 0:
            out[d] = out.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        out[x] = out.get(x, 0) + 1
    return out


def exponent_vector(pairs: list[Pair]) -> Counter:
    v: Counter = Counter()
    for a, b in pairs:
        for p, e in factor(a).items():
            v[p] += b * e
    return v


def check(n: int, lhs: list[Pair], rhs: list[Pair], direct_limit: int = 200) -> tuple[bool, str]:
    if n < 3:
        return False, "n < 3"
    nums = sorted(x for pair in lhs + rhs for x in pair)
    if nums != list(range(1, 2 * n + 1)):
        return False, "not a permutation of 1..2n"
    if exponent_vector(lhs) != exponent_vector(rhs):
        return False, "prime exponent vectors differ"
    if n <= direct_limit:
        pl = pr = 1
        for a, b in lhs:
            pl *= a**b
        for a, b in rhs:
            pr *= a**b
        if pl != pr:
            return False, "direct products differ"
    return True, "OK"


def main(argv: list[str]) -> int:
    path = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parent.parent / "data" / "solutions.json"
    data = json.loads(path.read_text())
    bad = 0
    for rec in data["solutions"]:
        ok, msg = check(rec["n"], [tuple(p) for p in rec["lhs"]], [tuple(p) for p in rec["rhs"]])
        if not ok:
            bad += 1
            print(f"n={rec['n']} ({rec.get('method', '?')}): FAIL {msg}")
    print(f"{len(data['solutions']) - bad}/{len(data['solutions'])} solutions verified")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
