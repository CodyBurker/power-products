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
  (O)  nsq - 1 >= 3 * 11  (C1 = 11 ones per non-e1 direction, Lemma 11)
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


SMALLS = [(val(v), mtop(v)) for v in smooth_vecs(400)]
# the fixed list S of Lemma L3: smooth s <= 400 with (1/s - 1/m_s) > 14.25/16000 (pays at A >= 16000)
S_L3 = [(s_, m_) for s_, m_ in SMALLS if Fraction(1, s_) - Fraction(1, m_) > Fraction(1425, 1600000)]
HI_SLOPE = 2 - Fraction(16, 35) * sum(Fraction(1, s_) - Fraction(1, m_) for s_, m_ in S_L3)
HI_ICPT = 16 + Fraction(228, 35) * len(S_L3)


def cdiv(a, b):
    return -(-a // b)


def hi_bounds(A, opt):
    if opt == 'lean':
        return cdiv(104 * A - 81200, 100) + 8 - 0, 2 * A + 26
    if opt == 'tiles':
        slope = Fraction(64, 35) * sum(Fraction(1, v) for v in FIXED_TOPS)
        lo = int(slope * A - Fraction(8 * 49 * 61, 35) - 16)
        # Lemma L3: 4 gcount <= A - sum_{s in S} (Phi(A div s) - Phi(A div m_s)); with
        # 35 Phi(A div s) >= 8A/s - 61 and 35 Phi(A div m) <= 8A/m + 53 this is linear in A:
        # hi = 4 coreT + 8 gcount <= 16 + 2A - 2 sum_S ((8A/35)(1/s - 1/m_s) - 114/35)
        hi_hi = int(HI_SLOPE * A + HI_ICPT)
        return lo, min(hi_hi, 2 * A + 26)
    if opt == 'exact':
        lo = 8 * sum(Phi(A // v) for v in FIXED_TOPS) - 16
        gc = sum(Phi(A // v) for v in ALLTOPS if v <= A)
        return lo, 8 * gc - 8
    raise ValueError(opt)


# ---------------------------------------------------------------- closed forms (Lemma 9(d), Lemma 5(c))
from math import sqrt  # noqa: E402
S0_CLOSED = 13000        # closed form of K_g used for span >= S0_CLOSED (i.e. A >= 15500)
KAPPA = Fraction(10078, 1000)       # >= sum_g sqrt(d_g / 105) (checked below)
GAMMA_G = {}
for _g in range(1, 11):
    _d, _b = DSZ[_g], beta(_g)
    GAMMA_G[_g] = (_b + _b * _b / (2 * sqrt(420 * _d * S0_CLOSED))) / 210
GAMMA = Fraction(int(sum(GAMMA_G.values()) * 1000) + 1, 1000)   # rounded up
assert float(KAPPA) >= sum(sqrt(DSZ[g] / 105) for g in DSZ)
REGIMES = [(0, 364, 419, 14), (12179, 476, 12179, 42), (71289539, 23884, 71289539, 5894),
           (2540247988308659, 142555196, 2540247988308659, 35638722)]


def btw_closed(span):
    """B_tw <= floor(KAPPA (rho + 1) / 100 + GAMMA) + 19, rho = isqrt(10^4 span)."""
    assert span >= S0_CLOSED
    rho = isqrt(10 ** 4 * span)
    return int(KAPPA * (rho + 1) / 100 + GAMMA) + C_EXTRA


def ladder_closed(NEED):
    """(D, nsq) upper bounds: in regime k (S_k < NEED <= next S), the least rung has
    j <= ceil((NEED - S_k) / c_k) (Lemma 5(c)); regime 0 is bounded by its max rung."""
    if NEED <= 12179:
        return 476, 42
    for lo, c, S, nsq in reversed(REGIMES):
        if NEED > lo:
            j = cdiv(NEED - S, c)
            return c + 4 * j, nsq + j


def supply_lo(A):
    """sum_v (Phi(A div v) - 2) with 35 Phi(x) >= 8x - 53 (roughCount_bound)."""
    return sum(cdiv(8 * (A // v) - 53, 35) - 2 for v in (6, 10, 18))


def conditions_form(A, opt):
    """The conditions exactly as the Lean closed forms state them (one isqrt)."""
    hi_lo, hi_hi = hi_bounds(A, opt)
    a6 = cdiv(A, 6)
    span = A + 101 - a6
    NEED = hi_hi - a6
    D, nsq = ladder_closed(NEED)
    btw = btw_closed(span)
    sup = supply_lo(A)
    m = dict(A=A, hi_lo=hi_lo, hi_hi=hi_hi, Btw=btw, nsq=nsq, D=D, supply=sup,
             T=sup - btw - nsq - 3, R=hi_lo - A - 100 - D,
             Tg=min(cdiv(8 * (A // 6) - 53, 35) - 2 - TB[1], cdiv(8 * (A // 10) - 53, 35) - 2 - TB[2],
                    cdiv(8 * (A // 18) - 53, 35) - 2 - TB[3], NEED - TB[0]),
             O=nsq - 1 - 33 if NEED > 12179 else -1)
    m['ok'] = all(m[k] >= 0 for k in ('T', 'R', 'Tg', 'O'))
    return m


def conditions(A, opt, closed=False):
    if closed:
        return conditions_form(A, opt)
    hi_lo, hi_hi = hi_bounds(A, opt)
    a6 = cdiv(A, 6)
    span = A + 101 - a6
    btw = sum(K_exact(g, span) for g in range(1, 11)) + C_EXTRA
    NEED = hi_hi - a6
    D, nsq, S, _ = ladder(NEED, J)
    sup = sum(Phi(A // v) - 2 for v in (6, 10, 18))
    m = dict(A=A, hi_lo=hi_lo, hi_hi=hi_hi, span=span, Btw=btw, nsq=nsq, D=D, supply=sup,
             T=sup - btw - nsq - 3, R=hi_lo - A - 100 - D,
             Tg=min(Phi(A // 6) - 2 - TB[1], Phi(A // 10) - 2 - TB[2], Phi(A // 18) - 2 - TB[3],
                    NEED - TB[0]),
             O=nsq - 1 - 33)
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


def final(A0=16122, AT=16818, AR=39576, AMAX=400000):
    """The recommended certificate (m3_proof.md §4.4):
    (T),(Tg),(O): exactK on [A0, AT) (4-interval grid, grid.py T), closed form on [AT, AMAX];
    (R): grid.py R on [A0, AR] (112 tops, -16 core lemma), V2 closed form on [AR, AMAX];
    above AMAX: the asymptotic argument of §4.3 (paper)."""
    import grid as G
    G.room_lo = lambda a: 8 * sum(G.Phi(a // v) for v in G.GRID_TOPS) - 120
    out = {}
    bad = [A for A in range(A0, AT) if min(conditions(A, 'tiles')[k] for k in ('T', 'Tg', 'O')) < 0]
    out['T exactK on [A0,AT)'] = bad[:3]
    ptsT, fT = G.grid('T', A0, AT - 1, 'tiles')
    out['T grid intervals'] = (len(ptsT), fT)
    lean_lo = lambda A: cdiv(104 * A - 81200, 100) + 8
    margins = {'T': None, 'Tg': None, 'O': None, 'R': None}
    badc = []
    for A in range(AT, AMAX + 1):
        c = conditions_form(A, 'tiles')
        hl, hh = lean_lo(A), hi_bounds(A, 'tiles')[1]
        R = hl - A - 100 - ladder_closed(hh - cdiv(A, 6))[0]
        for k, v in (('T', c['T']), ('Tg', c['Tg']), ('O', c['O'])):
            margins[k] = v if margins[k] is None else min(margins[k], v)
        if A >= AR:
            margins['R'] = R if margins['R'] is None else min(margins['R'], R)
        if min(c['T'], c['Tg'], c['O']) < 0 or (A >= AR and R < 0):
            badc.append(A)
    out['closed-form failures on [AT, AMAX]'] = badc[:3]
    out['closed-form minimal margins'] = margins
    ptsR, fR = G.grid('R', A0, AR, 'tiles')
    out['R grid intervals'] = (len(ptsR), fR)
    out['at A0 (exactK, exact layout)'] = conditions(A0, 'exact')
    out['at A0 (exactK, L3 upper)'] = conditions(A0, 'tiles')
    return out


if __name__ == '__main__' and sys.argv[1] == 'final':
    for k, v in final().items():
        print(k, ':', v)
