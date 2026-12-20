"""Thresholds of the linear Position6 fields from their exact slack forms
   slack_f = alpha_f*n + (linear in E, E_F, E_H) + gamma_f(n mod 8)
(E = 12m - 2n, E_F = 60F - 2n, E_H = 120H - 2n; TESTED identities, scripts/slack.py and the
gamma table), when the deviations are bounded
  (a) by Lean's CountSpec / PosBase.lin (C3: O(log N) two-sided),
  (b) by the intrinsic range of the deviations over all N with the same bit length (exact
      binary-digit formula; computed by enumerating that bit length),
  (c) exactly (the true value at n): last failure from data/classify.
Also the square field sq with the Lean-style estimate n - p^2 <= 4p + 3."""
from fractions import Fraction as Fr
from math import isqrt
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from f6 import params

G = {  # gamma_f(n mod 8), from scripts/slack.py + const table (n >= 200 data; h = [n%8 < 4])
 'c_pos': [-4, Fr(-9, 2), -7, Fr(-7, 2), -2, Fr(-5, 2), -3, Fr(-3, 2)],
 'F_lt_a': [0, Fr(1, 2), 1, Fr(-1, 2), -2, Fr(-3, 2), -1, Fr(-5, 2)],
 'r23': [4, Fr(15, 2), 11, Fr(5, 2), 0, Fr(7, 2), 5, Fr(-3, 2)],
 'r4': [-8, Fr(-19, 2), -15, Fr(-17, 2), -6, Fr(-7, 2), -9, Fr(-13, 2)],
 'w': [-3, Fr(-9, 4), Fr(-5, 2), Fr(-11, 4), -2, Fr(-13, 4), Fr(-5, 2), Fr(-7, 4)],
}

def slack(f, n, E, EF, EH):
    r = n % 8
    if f == 'c_pos': return Fr(n, 6) - Fr(E, 6) + G[f][r]
    if f == 'F_lt_a': return Fr(n, 10) + Fr(E, 3) - Fr(EF, 30) + G[f][r]
    if f == 'r23': return Fr(n, 6) + Fr(5 * E, 6) + G[f][r]
    if f == 'r4': return Fr(n, 6) - Fr(2 * E, 3) + G[f][r]
    if f == 'w': return Fr(n, 20) - Fr(E, 12) - Fr(EH, 60) + G[f][r]

def c3_ranges(n):
    tl = (2 * n).bit_length() - 1
    # PosBase.lin: 12m in [2n-6tl-54, 2n+6tl+30], 60F in [2n-15tl-183, 2n+15tl+120],
    #              120H in [2n-30tl-337, 2n+30tl+210]
    return (-6 * tl - 54, 6 * tl + 30), (-15 * tl - 183, 15 * tl + 120), (-30 * tl - 337, 30 * tl + 210)

INTR = {}
def intrinsic_ranges(n):
    tl = (2 * n).bit_length() - 1
    if tl not in INTR:
        lo_n, hi_n = max(3, 2 ** tl // 2), 2 ** (tl + 1) // 2 - 1
        rng = [[0, 0], [0, 0], [0, 0]]
        first = True
        for k in range(lo_n, hi_n + 1):
            p = params(k)
            vals = (12 * p.m - 2 * k, 60 * p.F - 2 * k, 120 * p.H - 2 * k)
            for i, v in enumerate(vals):
                if first: rng[i] = [v, v]
                else: rng[i] = [min(rng[i][0], v), max(rng[i][1], v)]
            first = False
        INTR[tl] = tuple(tuple(x) for x in rng)
    return INTR[tl]

def worst(f, n, rng):
    (e0, e1), (f0, f1), (h0, h1) = rng
    return min(slack(f, n, E, EF, EH) for E in (e0, e1) for EF in (f0, f1) for EH in (h0, h1))

def sq_worst(n, rng):
    if n % 4 != 1: return 1
    p = isqrt(n); p -= (p % 2 == 0)
    # Lean-style: only n < p^2 + 4p + 4 known, i.e. p^2 >= n - 4p - 3 (p ~ sqrt n)
    e1 = rng[0][1]
    return (n - 4 * p - 3) - Fr(5 * n, 6) - Fr(e1, 6) - Fr(5, 2)

if __name__ == '__main__':
    hi = int(sys.argv[1])
    last = {}
    for n in range(20, hi + 1):
        for name, rng in (('C3', c3_ranges(n)), ('intrinsic', intrinsic_ranges(n) if n < 2 ** 14 else None)):
            if rng is None: continue
            for f in G:
                if worst(f, n, rng) < 0: last[(f, name)] = n
            if sq_worst(n, rng) < 0: last[('sq(4p+3)', name)] = n
    for k in sorted(last): print(k, last[k])
