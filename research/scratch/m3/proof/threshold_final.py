"""Worst-case numeric conditions of construction M3, exactly as listed in research/m3_proof.md §4.

For every integer A in a range (step 1: this covers every A, the conditions being stated per A) it
evaluates, with the layout-fact option given on the command line:

  span   = A + 101 - ceil(A/6)                  (E-region [ceil(A/6), Atop], Atop <= A + 100)
  supply = sum_{v=6,10,18} (Phi(A div v) - 2)    (AB gadgets, Lean gads_tile_count)
  B_tw   = sum_{g=1..10} K_g(span) + 19         (twinless squares, Lemma 9)
  NEED   <= hi_hi(A) - ceil(A/6),  D, nsq = ladder(NEED)   (Lemma 5)
  (T)  B_tw + nsq + 3 <= supply
  (R)  D(NEED_hi) <= hi_lo(A) - A - 100
  (Tg) T_e2 <= Phi(A div 6) - 2, T_d5 <= Phi(A div 10) - 2, T_d7 <= Phi(A div 18) - 2, T_e1 <= NEED
  (O)  nsq - 1 >= 19 + 9 + 9
Layout options for hi_lo / hi_hi (hi = N - coreJ = 8 gadgetCount(A) - 4 coreT(r)):
  lean : hi >= 1.04 A - 804 (gcount_linear + gadgetCount_le_gcount), hi <= 2A + 26 (layout)
  tiles: hi >= (64/35) A sum_{49 fixed tops} 1/v - 8*49*61/35 - 16 (exact rational slope),
         hi <= nonbase bound with linear Phi bounds (Lemma L3)
  exact: hi_lo = 8 * sum_{fixed tops} Phi(A div v) - 16 and hi_hi = 8 gadgetCount(A) - 8 (all
         tops), i.e. the values a monotone grid check would certify (§3.4)
K_g(s) is the exact greedy maximum (CHECKED); `closed` mode uses the closed form of Lemma 9(c).
Usage: threshold_final.py scan OPTION lo hi [closed]    -> largest failing A in [lo, hi]
       threshold_final.py table                         -> summary table of all options
"""
import os
import sys
from fractions import Fraction
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE]
from facts import D_set, lag, target_table  # noqa: E402
from layout_exact import Phi, FIXED_TOPS, tops_upto, mtop, smooth_vecs  # noqa: E402
from facts import val  # noqa: E402
from ladder import ladder  # noqa: E402

J = 4
ALLTOPS = tops_upto(400000)
TB, _ = target_table()          # [310, 221, 105, 93]
DG = {g: set(D_set(g)) for g in range(1, 11)}
DSZ = {g: len(DG[g]) for g in DG}
LAG = {g: lag(g)[0] for g in DG}
C_EXTRA = 19                    # 2 straddle + 1 swap cell + 10 patch + 5 window shapes + 1 block


_PREF = {}


def _prefix(g, smax=4 * 10 ** 6):
    """Cumulative minimal sums sum_{i<k} (a_i + g + 1) over the admissible q (a_i increasing)."""
    if g not in _PREF:
        pre, tot, q = [0], 0, g + 1
        while tot <= smax:
            if q % 210 in DG[g]:
                tot += q + g + 1
                pre.append(tot)
            q += 1
        _PREF[g] = pre
    return _PREF[g]


def K_exact(g, s):
    """Max number of distinct q >= g + 1, q mod 210 in D_g, with sum (q + g + 1) <= s."""
    from bisect import bisect_right
    pre = _prefix(g)
    assert s < pre[-1]
    return bisect_right(pre, s) - 1


def beta(g):
    return 105 + LAG[g] - DSZ[g] * (2 * g + 2)


def K_closed(g, s):
    """Lemma 9(c): 105 k^2 - beta k <= d s, so k <= (beta + sqrt(beta^2 + 420 d s)) / 210."""
    d, b = DSZ[g], beta(g)
    k = 0
    while 105 * (k + 1) ** 2 - b * (k + 1) <= d * s:
        k += 1
    return k


SMALLS = [v for v in smooth_vecs(400)]          # s <= 400 for the nonbase upper bound


def cdiv(a, b):
    return -(-a // b)


def hi_bounds(A, opt):
    if opt == 'lean':
        return cdiv(104 * A - 81200, 100) + 8 - 0, 2 * A + 26
    if opt == 'tiles':
        slope = Fraction(64, 35) * sum(Fraction(1, v) for v in FIXED_TOPS)
        lo = int(slope * A - Fraction(8 * 49 * 61, 35) - 16)
        # 4 gcount <= A - sum_S (Phi(A/s) - Phi(A/m_s)) with 35 Phi(x) >= 8x - 53, 35 Phi(x) <= 8x + 53
        nb = Fraction(0)
        for v in SMALLS:
            s, m = val(v), mtop(v)
            term = Fraction(8 * (A // s) - 53, 35) - Fraction(8 * (A // m) + 53, 35)
            if term > 0:
                nb += term
        hi_hi = int(2 * (A - nb) + 16)
        return lo, min(hi_hi, 2 * A + 26)
    if opt == 'exact':
        lo = 8 * sum(Phi(A // v) for v in FIXED_TOPS) - 16
        gc = sum(Phi(A // v) for v in ALLTOPS if v <= A)
        return lo, 8 * gc - 8
    raise ValueError(opt)


def conditions(A, opt, closed=False):
    hi_lo, hi_hi = hi_bounds(A, opt)
    a6 = cdiv(A, 6)
    span = A + 101 - a6
    Kf = K_closed if closed else K_exact
    btw = sum(Kf(g, span) for g in range(1, 11)) + C_EXTRA
    NEED = hi_hi - a6
    D, nsq, S, _ = ladder(NEED, J)
    sup = sum(Phi(A // v) - 2 for v in (6, 10, 18))
    m = dict(A=A, hi_lo=hi_lo, hi_hi=hi_hi, span=span, Btw=btw, nsq=nsq, D=D, supply=sup,
             T=sup - btw - nsq - 3, R=hi_lo - A - 100 - D,
             Tg=min(Phi(A // 6) - 2 - TB[1], Phi(A // 10) - 2 - TB[2], Phi(A // 18) - 2 - TB[3],
                    NEED - TB[0]),
             O=nsq - 1 - 37)
    m['ok'] = all(m[k] >= 0 for k in ('T', 'R', 'Tg', 'O'))
    return m


def scan(opt, lo, hi, closed=False):
    last = None
    for A in range(lo, hi + 1):
        c = conditions(A, opt, closed)
        if not c['ok']:
            last = c
    return last


if __name__ == '__main__':
    if sys.argv[1] == 'scan':
        opt, lo, hi = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
        closed = len(sys.argv) > 5
        c = scan(opt, lo, hi, closed)
        print(opt, 'closed' if closed else 'exactK', 'scan', lo, hi, 'largest failing A:',
              c and c['A'], c and [k for k in ('T', 'R', 'Tg', 'O') if c[k] < 0], c)
    elif sys.argv[1] == 'at':
        for A in map(int, sys.argv[3:]):
            print(conditions(A, sys.argv[2]), conditions(A, sys.argv[2], True)['T'])
