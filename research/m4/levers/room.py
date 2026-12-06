"""Room (R) variants below A0 (research/m4/levers/report.md, levers c).

Designed region of M3 with free length L = F + P (F filler integers, P patch integers):
core c0 = 56 + L, S0 = 419, nsq0 = 14 (rung 0, (2,1), (4,2), (12,6), (84,4) with its gap filled by
free integers, needs L >= 76), then the M3 nest rule (ladder.py).  M3 itself: F = 200, P = 108.
Room condition (worst case over n with this A): hi_lo - Atop >= D, hi_lo = 8 gc(A) - 16.
Atop options:
  'w100' : Atop <= A + 100 and P = 108 (M3 / Lean RoomOK)
  'split': swap tile tau' fixed by A (tileOf(sv A) parity, m3_layout.py); tauA: Atop <= A + 60, P = 108;
           tauB: Atop <= A + 100, P = 68 (no gap > 10, facts: worst patch without big gap = 68);
           no swap: Atop = A, P = 68.  (constants only, no per-A Atop)
  'exact': as 'split' but with the exact A' = m k' (k' least rough > A/m) per A.
Usage: room.py lo hi F  -> largest failing A per option (and n0)
"""
import sys
from math import gcd
from common import cdiv, gc, Phi
from cmap import n0_of_A


def lad(NEED, L):
    c, S, nsq = 56 + L, 419, 14
    while S < NEED:
        jmax = (S + 1 - c) // 2
        assert jmax >= 1
        if S + jmax * (c + 2 * jmax) >= NEED:
            j = 1
            while S + j * (c + 2 * j) < NEED:
                j += 1
        else:
            j = jmax
        S += (c + 2 * j) * j
        c += 4 * j
        nsq += j
    return c, nsq


def rough(k):
    return gcd(k, 210) == 1


def next_rough_above(x):
    """least rough k > x (x rational given as (num, den))."""
    num, den = x
    k = num // den + 1
    while not rough(k) or k == 1:
        k += 1
    return k


_SV_TILE = {}


def tau_of_A(A):
    """'A' if the swap (if any) uses tile {1,2,3,6}, 'B' if {4,5,8,10} (m3_layout.py: the swap
    tile has the opposite tile-parity of the last gadget, whose top is A)."""
    sys.path[:0] = []
    from layout_exact import tileOf
    from facts import val
    v = [0, 0, 0, 0]
    x = A
    for i, p in enumerate((2, 3, 5, 7)):
        while x % p == 0:
            x //= p
            v[i] += 1
    t = tileOf(tuple(v))
    oddt = sum(val(c) % 2 for c in t) % 2
    return 'B' if oddt == 0 else 'A'


def margin(A, F, opt):
    g = gc(A)
    hlo, hhi = 8 * g - 16, 8 * g - 8
    NEED = hhi - cdiv(A, 6)
    if opt == 'w100':
        return hlo - (A + 100) - lad(NEED, F + 108)[0]
    tau = tau_of_A(A)
    no_swap = hlo - A - lad(NEED, F + 68)[0]
    if opt == 'split':
        sw = hlo - (A + 60) - lad(NEED, F + 108)[0] if tau == 'A' else hlo - (A + 100) - lad(NEED, F + 68)[0]
    else:
        if tau == 'A':
            Ap = 6 * next_rough_above((A, 6))
            sw = hlo - Ap - lad(NEED, F + 108)[0]
        else:
            Ap = 10 * next_rough_above((A, 10))
            sw = hlo - Ap - lad(NEED, F + 68)[0]
    return min(no_swap, sw)


def grid(a0, a1, F=200, opt='w100'):
    """Greedy interval certificate on [a0, a1]: [a, b] is OK if for the worst A in it
    hlo(a) - Atop_max(b) - D(NEED_max(b)) >= 0, NEED_max(b) = 8 gc(b) - 8 - ceil(a/6)
    (gc, k' monotone in A).  opt 'w100': Atop <= b + 100, P = 108 (Lean RoomOK);
    'split': both swap cases with constants (tauA: +60, P 108; tauB: +100, P 68; no swap P 68);
    'exact': both swap cases with A' = m * (least rough > b/m)."""
    out, a = [], a0
    while a <= a1:
        b, good = a, None
        while b <= a1:
            hlo = 8 * gc(a) - 16
            NEED = 8 * gc(b) - 8 - cdiv(a, 6)
            if opt == 'w100':
                ok = hlo - (b + 100) - lad(NEED, F + 108)[0] >= 0
            else:
                DA, DB = lad(NEED, F + 108)[0], lad(NEED, F + 68)[0]
                if opt == 'split':
                    ApA, ApB = b + 60, b + 100
                else:
                    ApA, ApB = 6 * next_rough_above((b, 6)), 10 * next_rough_above((b, 10))
                ok = min(hlo - b - DB, hlo - ApA - DA, hlo - ApB - DB) >= 0
            if not ok:
                break
            good = b
            b += 1
        if good is None:
            return out, a          # failure at a
        out.append((a, good))
        a = good + 1
    return out, None


if __name__ == '__main__' and sys.argv[1] == 'grid':
    for a0, opt in ((12810, 'w100'), (11736, 'split'), (10810, 'exact')):
        iv, f = grid(a0, 16200, 200, opt)
        print(opt, a0, 'intervals', len(iv), 'fails at', f, iv[:4], iv[-2:])
    sys.exit()

if __name__ == '__main__':
    lo, hi, F = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    for opt in ('w100', 'split', 'exact'):
        bad = [A for A in range(lo, hi + 1) if margin(A, F, opt) < 0]
        last = max(bad) if bad else None
        print(f"F={F} {opt:6s} largest failing A = {last}  n0 = {n0_of_A(last + 1) if last else None}")
