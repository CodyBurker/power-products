#!/usr/bin/env python3
"""Re-emit compact Lean certificates from stored raw solutions (`data/cube_solutions/*.json.gz`).

The stored solutions were produced by `scripts/cube_construct.py` and only keep the final pair
lists, not the cube structure.  But the structure is recoverable:

* every pair's base is `s * k` with `s` 7-smooth and `k` 7-rough; bases of the repaired leftover
  are exactly the 7-smooth numbers (the construction's `keep` reserve), cube bases never are;
* cube bases sit in 7-rough columns `k`, paired as consecutive rough numbers starting at 11; the
  multiset of smooth parts in `k1` equals that in `k2`, and each group of four is a parallelogram
  `a*auv = au*av` (corner order `a, au, av, auv` = index `i + 2j`);
* cube exponents split into additive cubes `{e + iα + jβ + lγ}`, canonical order
  `e, e+α, e+β, e+α+β, e+γ, ...` (index `i + 2j + 4l`); any bijection with the base cubes works.

The result is passed to `scripts/cube_pack.emit`, which reconstructs the pair lists and checks
them exactly with `scripts/verify.check` before writing.  If recovery is ambiguous the script
exits non-zero and the caller falls back to constructing n from scratch.

Usage: scripts/extract_stored.py N [N ...] [--out-dir Certs]
       scripts/extract_stored.py --range LO HI [--out-dir Certs]
"""
from __future__ import annotations

import argparse
import gzip
import json
import sys
from collections import Counter
from itertools import permutations
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from cube_construct import PS, exponent_cubes  # noqa: E402
from cube_lean import cube_params  # noqa: E402
from cube_pack import emit, smooth_upto  # noqa: E402


def rough_part(x: int) -> int:
    for p in PS:
        while x % p == 0:
            x //= p
    return x


def next_rough(k: int) -> int:
    k += 1
    while any(k % p == 0 for p in PS):
        k += 1
    return k


def split_base(b: int) -> tuple[int, int]:
    k = rough_part(b)
    return k, b // k


def decompose_parallelograms(vals: list[int]) -> list[tuple[int, int, int, int]] | None:
    """Partition a multiset of smooth values into quadruples (a, au, av, auv), a*auv = au*av.
    Deterministic backtracking; returns None if no partition exists."""
    vals = sorted(vals)
    if not vals:
        return []
    if len(vals) % 4:
        return None
    a = vals[0]
    rest = vals[1:]
    # find an ordered pair (p, q) of the remaining values with a*p divisible by q
    for i in range(len(rest)):
        for j in range(len(rest)):
            if i == j:
                continue
            p, q = rest[i], rest[j]
            if (a * p) % q:
                continue
            r = a * p // q
            if r not in rest:
                continue
            idx_r = rest.index(r)
            if idx_r in (i, j):
                # need a third occurrence of the value r
                occ = [t for t, v in enumerate(rest) if v == r and t not in (i, j)]
                if not occ:
                    continue
                idx_r = occ[0]
            remain = rest[:]
            for idx in sorted((i, j, idx_r), reverse=True):
                remain.pop(idx)
            sub = decompose_parallelograms(remain)
            if sub is not None:
                # a*p = q*r, so (a, q, r, p) is the corner order (a, au, av, auv)
                return [(a, q, r, p)] + sub
    return None


def exponent_cube_from(multiset: Counter, e: int, limit: int = 64):
    """Find α < β < γ with {e + iα + jβ + lγ} (i,j,l ∈ {0,1}) inside `multiset`."""
    diffs = sorted(d for d in multiset if d > e)
    if len(diffs) < 7:
        return None
    for ia, al in enumerate(diffs[:limit]):
        for ib in range(ia + 1, min(len(diffs), limit)):
            be = diffs[ib]
            for ig in range(ib + 1, min(len(diffs), limit)):
                ga = diffs[ig]
                pts = [e + i * al + j * be + l * ga
                       for l in (0, 1) for j in (0, 1) for i in (0, 1)]
                if len(set(pts)) == 8 and all(multiset[p] > 0 for p in pts):
                    return (al, be, ga), pts
    return None


def recover(n: int, lhs, rhs):
    """Return (gs, L, R) or None."""
    pairs = [(b, e) for b, e in lhs] + [(b, e) for b, e in rhs]
    cube_pairs, rep = [], []
    for b, e in pairs:
        k, s = split_base(b)
        (rep if k == 1 else cube_pairs).append((b, e, k, s))
    K = len(cube_pairs) // 8
    if K * 8 != len(cube_pairs):
        return None
    # columns
    cols: dict[int, list[int]] = {}
    for b, e, k, s in cube_pairs:
        cols.setdefault(k, []).append(s)
    cubes = []
    k = 11
    while len(cols):
        k2 = next_rough(k)
        if k not in cols and k2 not in cols:
            if k > max(cols):
                break
            k = next_rough(k2)
            continue
        if k not in cols or k2 not in cols:
            return None
        if Counter(cols[k]) != Counter(cols[k2]):
            return None
        quads = decompose_parallelograms(cols.pop(k))
        cols.pop(k2, None)
        if quads is None:
            return None
        for a_, au, av, auv in quads:
            b = tuple(s * kk for kk in (k, k2) for s in (a_, au, av, auv))
            cubes.append(b)
        k = next_rough(k2)
    if len(cubes) != K:
        return None
    # exponents: run the same deterministic greedy splitter the construction used
    exps = {e for b, e, _, _ in cube_pairs}
    ecubes = exponent_cubes(exps, K)
    if len(ecubes) != K or {p for c in ecubes for p in c} != exps:
        return None
    gs = []
    for b, e in zip(cubes, ecubes):
        try:
            gs.append(cube_params(b, tuple(e)))
        except AssertionError:
            return None
    lhs_left = Counter(map(tuple, lhs))
    L, R = [], []
    for b, e, k, s in rep:
        if lhs_left[(b, e)] > 0:
            lhs_left[(b, e)] -= 1
            L.append((b, e))
        else:
            R.append((b, e))
    return gs, sorted(L), sorted(R)


def process(n: int, out_dir: Path) -> bool:
    path = ROOT / "data" / "cube_solutions" / f"n{n:05d}.json.gz"
    if not path.exists():
        print(f"n={n}: no stored solution", flush=True)
        return False
    with gzip.open(path, "rt") as f:
        d = json.load(f)
    rec = recover(n, d["lhs"], d["rhs"])
    if rec is None:
        print(f"n={n}: recovery FAILED", flush=True)
        return False
    gs, L, R = rec
    emit(n, gs, L, R, out_dir)
    return True


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("ns", type=int, nargs="*")
    ap.add_argument("--range", nargs=2, type=int, default=None)
    ap.add_argument("--out-dir", default=str(ROOT / "Certs"))
    args = ap.parse_args()
    ns = list(args.ns)
    if args.range:
        ns += list(range(args.range[0], args.range[1] + 1))
    ok = failed = 0
    for n in ns:
        if process(n, Path(args.out_dir)):
            ok += 1
        else:
            failed += 1
    print(f"recovered {ok}, failed {failed}")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
