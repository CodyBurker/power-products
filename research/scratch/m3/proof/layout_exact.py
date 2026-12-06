"""Exact gadget counts for the M3 layout facts (research/m3_proof.md §3).

Python replica of Lean `tileOf` (PowerProducts/Tiling.lean): inFixed v <=> val(t0Base v) <= 1000;
then the fixed tile containing v (else the T0 tile of t0Base v).
  gadgetCount(A) = #{x <= A : x top cell} = sum over tops v <= A of Phi(A / v)
  gcount(r, A)   = gadgetCount(A) - coreT(r)          (A >= 20; the core tops are <= 20)
  hi = N - coreJ = |coreSmall r| + 8 gcount = 8 gadgetCount(A) - 4 coreT(r)
Checked against m3_layout.layout(n) by `python3 layout_exact.py check`.
"""
import os
import sys
from functools import lru_cache
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE]
from facts import TILES, val  # noqa: E402

ROUGHTAB = [0] * 211
for _r in range(1, 211):
    ROUGHTAB[_r] = ROUGHTAB[_r - 1] + (1 if gcd(_r, 210) == 1 else 0)


def Phi(x):
    """roughCount x = #{1 <= k <= x : gcd(k, 210) = 1} (Lean roughCountFast)."""
    if x <= 0:
        return 0
    return 48 * (x // 210) + ROUGHTAB[x % 210]


def t0base(v):
    return (2 * (v[0] // 2), 2 * (v[1] // 2), v[2], v[3])


def t0tile(b):
    return (b, (b[0] + 1,) + b[1:], (b[0], b[1] + 1) + b[2:], (b[0] + 1, b[1] + 1) + b[2:])


def tileOf(v):
    if val(t0base(v)) <= 1000:
        for t in TILES:
            if v in t:
                return t
    return t0tile(t0base(v))


def smooth_vecs(X):
    out = []
    a = 0
    while 2 ** a <= X:
        b = 0
        while 2 ** a * 3 ** b <= X:
            c = 0
            while 2 ** a * 3 ** b * 5 ** c <= X:
                d = 0
                while val((a, b, c, d)) <= X:
                    out.append((a, b, c, d))
                    d += 1
                c += 1
            b += 1
        a += 1
    return sorted(out, key=val)


@lru_cache(maxsize=None)
def tops_upto(X):
    return [val(v) for v in smooth_vecs(X) if tileOf(v)[3] == v]


def gadget_count(A, tops=None):
    T = tops if tops is not None else tops_upto(A)
    return sum(Phi(A // v) for v in T if v <= A)


FIXED_TOPS = sorted(val(t[3]) for t in TILES)
CORET = {0: None}


def mtop(v):
    return val(tileOf(v)[3])


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'check':
        sys.path[:0] = [os.path.join(HERE, '..')]
        from m3_layout import layout
        for n in list(range(5000, 5040)) + [8909, 9000, 12345, 20000, 33333, 41820, 60001]:
            L = layout(n)
            A, hi = L['A'], L['hi']
            gc = gadget_count(A)
            ok = hi in (8 * gc - 8, 8 * gc - 12, 8 * gc - 16)
            assert ok, (n, A, hi, gc)
        print('hi = 8 gadgetCount(A) - 4 coreT: OK on the sample')
    print('tops <= 60000:', len(tops_upto(60000)), 'of which fixed:',
          sum(1 for v in tops_upto(60000) if v in FIXED_TOPS))
