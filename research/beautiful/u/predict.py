#!/usr/bin/env python3
"""Agent U — a prediction of the moment principle, tested on Agent G's construction.

Prediction (UNIFY.md §5, P1): a solution in which EVERY exponent lies in a zero-sum tile of a
column (no loose pair such as 1^z, no square gadget) has equal exponent sums on the two sides,
hence it solves the conjecture for every dilate d·{1..2n} at once:
        prod (d·a)^(d·b) [left]  =  prod (d·a)^(d·b) [right]        for every d >= 1.
In Agent G's Tiling v3 this is the class n = 2 (mod 8) (the number 1 sits inside the tile
{1, v | v+1}); in every other class a loose piece carries a non-zero exponent, so the prediction
is that the solution is NOT balanced there.

Usage: python predict.py GDIR LO HI [STEP]
  GDIR = a directory holding Agent G's tiling3.py and lite.py, e.g. produced by
     git show origin/exp/beauty-g:research/beautiful/g/tiling3.py > GDIR/tiling3.py
     git show origin/exp/beauty-g:research/beautiful/g/lite.py    > GDIR/lite.py
"""
import sys

gdir, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
step = int(sys.argv[4]) if len(sys.argv) > 4 else 1
sys.path.insert(0, gdir)
import tiling3  # noqa: E402  (Agent G's builder; untrusted, every output is re-checked here)


def spf_table(m):
    spf = list(range(m + 1))
    for i in range(2, int(m ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, m + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def factor(x, spf):
    out = {}
    while x > 1:
        q = spf[x]
        out[q] = out.get(q, 0) + 1
        x //= q
    return out


def balanced_for_dilate(n, f, d, spf):
    """exact: for every prime, sum of signed exponent * v_p(d * base) = 0"""
    bal = {}
    fd = factor(d, spf) if d <= len(spf) - 1 else {d: 1}
    for b, e in f.items():
        fb = factor(b, spf)
        for q in set(fb) | set(fd):
            bal[q] = bal.get(q, 0) + e * (fb.get(q, 0) + fd.get(q, 0))
    return all(v == 0 for v in bal.values())


stats = {}
for n in range(lo, hi + 1, step):
    try:
        f, info = tiling3.build(n)
    except Exception as ex:  # builder failure (not our subject)
        stats.setdefault((n % 8, "build-fail"), []).append(n)
        continue
    N = 2 * n
    spf = spf_table(max(N, 1100))
    assert sorted(list(f) + [abs(v) for v in f.values()]) == list(range(1, N + 1))
    assert balanced_for_dilate(n, f, 1, spf), n
    tot = sum(f.values())
    dil = all(balanced_for_dilate(n, f, d, spf) for d in (2, 3, 5, 6, 7, 1009))
    assert dil == (tot == 0)
    stats.setdefault((n % 8, "balanced" if tot == 0 else "unbalanced"), []).append(n)

for key in sorted(stats):
    v = stats[key]
    print(f"n mod 8 = {key[0]}: {key[1]:11s} {len(v):5d} values (first {v[:3]})")
