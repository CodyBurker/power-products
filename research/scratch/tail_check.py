"""Analytic tail: the lemmas (E1), (H), (Z) for every A >= A0 = 10^12 (beyond grid_check.py).

Method.  Every quantity used by grid_check.check_interval is bounded as
    lower = A (kappa - eps(A)),   upper = A (kappa + eps(A)),
with kappa a constant and eps(A) a sum of terms c * P(ln A) / A, c * H(A / 10500), c / A, where
    P(u) = (u + ln 210)^4 / (24 ln2 ln3 ln5 ln7)  >= Psi(e^u, 7)      (unit cubes in a simplex),
    H(Y) = sum_{7-smooth s > Y} 1/s <= int_Y^oo Psi(t) / t^2 dt <= Q(Y) (closed form below).
All eps terms are decreasing in A for A >= A0 (P(ln A)/A decreases once ln A > 4; Q decreasing).
Every condition is monotone in the eps terms (larger errors only hurt), so it holds for all
A >= A0 if it holds with every eps replaced by its value at A0.  This script evaluates the
conditions in that worst case.  The A-independent inputs:
  * c_inf = sum over ALL tiles of 1/max tile (exact: finite list + T0 geometric series);
  * w_tau(A0) = sum over tiles of type tau with max <= A0 (lower bound for every A >= A0);
  * |Phi(x) - 8x/35| <= 1.6, #tiles(A) <= 49 + P(ln A);
  * T0-min gaps: consecutive same-parity T0-mins have ratio <= 1.1023, two-step <= 1.2003, for
    every x >= 10^5 (finite check on [10^5, 9*10^5] / [10^5, 5*10^5], closed under x9, x4), so
    D <= 2 g with g <= max(0.2003 A, 1.2003 A/5 - A/6, A - A/1.2003 + 12) <= 0.2004 A
    (t0_ratio_check.py proves the ratio claims exactly).
Usage: python3 research/scratch/tail_check.py
"""
import math
import sys
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, 'research/scratch')
import capacity_check as cc  # noqa: E402
import z_check as z  # noqa: E402

A0 = 10 ** 12
LOGC = math.log(2) * math.log(3) * math.log(5) * math.log(7) * 24
L210 = math.log(210)


def P(u):
    return (u + L210) ** 4 / LOGC


def Q(Y):
    """int_Y^oo P(ln t)/t^2 dt = (v^4 + 4v^3 + 12v^2 + 24v + 24) / (LOGC * Y), v = ln Y + ln 210."""
    v = math.log(Y) + L210
    return (v ** 4 + 4 * v ** 3 + 12 * v ** 2 + 24 * v + 24) / (LOGC * Y)


def main():
    B = z.B
    E1, E2, D5, D7 = B
    # c_inf: finite tiles + T0 tiles {s,2s,3s,6s}, s = 4^a 9^b 5^c 7^d > S0, max 6s
    fin = sum(Fraction(1, t[3]) for t in cc.FIN)
    allT0 = Fraction(4, 3) * Fraction(9, 8) * Fraction(5, 4) * Fraction(7, 6)
    small = sum(Fraction(1, s) for s in cc.t0_mins(cc.S0) if s <= cc.S0)
    c_inf = float(fin + (allT0 - small) / 6)
    types = z.tile_types(A0)
    w = defaultdict(float)
    for m, k in types:
        w[k] += 1 / m
    K = len(w)
    AB = [k for k in w if k[0] in B and k[1] in B]
    names = {'T0': {E1, E2}, 'd5e1': {D5, E1}, 'd7e1': {D7, E1}}
    route = [k for k in AB if any(set(k) == names[r] for r in z.CFG['route'])]
    # relative error terms at A0 (all decreasing in A)
    p = P(math.log(A0)) / A0                      # Psi(A)/A, #tiles(A)/A (up to 49/A)
    S = 3 * p + 210 / A0                          # |S| / A  (3 Psi + 3 + 198)
    eps_cap = 1.6 * (p + 49 / A0) + 3 / A0        # per type: Phi errors and core / swap slack
    k8 = 8 / 35
    G_hi = k8 * c_inf + 1.6 * (p + 49 / A0) + 8 / A0          # G / A upper
    G_lo = k8 * sum(w.values()) - 1.6 * (p + 49 / A0) - 8 / A0
    N_hi = 8 * G_hi + 40 / A0
    N_lo = 8 * G_lo - 40 / A0
    X_lo, X_hi = N_lo / 50, N_hi / 50 + 1 / A0
    print(f"c_inf = {c_inf:.6f}, w(A0) total = {sum(w.values()):.6f}, A/N in "
          f"[{1 / N_hi:.4f}, {1 / N_lo:.4f}], Psi(A0)/A0 <= {p:.2e}")
    bad = []
    # (E1): 15 floor((A - A/6 - D)/210) - 12 ((|S| + 3)/2 + 1) - 24 > 0, D <= 0.4008 A
    e1 = 15 * ((1 - 1 / 6 - 0.4008) / 210) - 6 * S - (15 + 12 * 2.5 + 24) / A0
    print(f"(E1) margin / A >= {e1:.4e}")
    if e1 <= 0:
        bad.append('E1')
    # (H): |I| >= N - A - 10 >= 26*70 + 430
    I_lo = N_lo - 1 - 10 / A0
    if I_lo * A0 < 26 * 70 + 430 + 12 or (I_lo * A0 - 12 - 7 * 70) / 4 - 1 < 8 + 210 * len(AB):
        bad.append('H / blocks')
    # (Z)
    cap = {k: k8 * w[k] - eps_cap for k in w}
    W = (2 / 21 - 1.5 * S - 80 / A0) / 2 - 1 / 211 - 2 / A0    # 1.5 per removed rough cell
    # big squares: classes s > X/210 >= A N_lo / (50 * 210): all their pairs (both phases),
    # elements <= (8/35) A / s + 1.6 per class; plus last pairs (10 per class), 40, partners,
    # rough lo-gaps (2 A / X + 2), T and straddle squares
    Y = N_lo / (50 * 210) * A0
    nb = 2 * k8 * Q(Y) + 2 * 1.6 * p + 10 * p + S / 2 + (2 / X_lo + 161) / A0
    pref = {k: ((210 if k in AB else 0) + 2) / A0 for k in w}
    R = sum(cap[k] - pref[k] for k in route)
    print(f"(Z) nbig/A <= {nb:.3e}, routed room/A >= {R:.4f}, W/A >= {W:.5f}")
    if nb > R:
        bad.append('Zr')
    s210 = {}
    for which in (0, 1):
        nbig = nb if which else 0.0
        got = defaultdict(float)
        tot = G_hi - sum(pref.values()) - nbig * 0 + 4 * K / A0
        for k in w:
            back = (nbig * (cap[k] - pref[k] + 6 / A0) / R + 2 / A0) if k in route else 0
            capd = cap[k] - pref[k] - back
            c = capd * (W - K / A0) / tot - 2 / A0           # share per A (floor slack 1)
            for d, x in orient(k, c, B).items():
                got[d] += x
        for d in set(d for k in w for d in k):
            v = 210 * got[d] - 420 / A0
            s210[d] = min(s210.get(d, 1e18), v)
    big_dirs = {d for k in route for d in k}
    for b in B:
        need = N_hi if b in big_dirs else X_hi
        print(f"   s210({b}) / A >= {s210[b]:.4f}  (need {need:.4f})  ratio {s210[b] / need:.3f}")
        if s210[b] < need:
            bad.append(f"Z1 {b}")
    rho = {d: (210 / A0 if s210[d] >= X_hi else X_hi) + 1 / A0 for d in s210 if d not in B}
    for b in B:
        lam = sum(abs(z.coords(d)[b]) * rho[d] for d in rho) + 8 / A0
        print(f"   Z3 {b}: targets/A <= {lam:.4f} <= s210/A {s210[b]:.4f}")
        if lam > s210[b]:
            bad.append(f"Z3 {b}")
    print("TAIL OK for all A >= 1e12" if not bad else f"TAIL FAILS: {bad}")


def orient(k, c, B):
    """Real-valued version of z_check.orient_share (floors are absorbed in the -2/A0 slack)."""
    E1, E2, D5, D7 = B
    u, v = k
    if {u, v} == {D7, E1}:
        return {D7: c}
    if {u, v} == {E1, E2}:
        return {E2: 2 * c / 3 - 1 / A0, E1: c / 3 - 1 / A0}
    if u in B and v in B:
        return {u: c / 2 - 1 / A0, v: c / 2 - 1 / A0}
    if u in B:
        return {u: c}
    if v in B:
        return {v: c}
    return {u: c / 2 - 1 / A0, v: c / 2 - 1 / A0}


if __name__ == '__main__':
    main()
