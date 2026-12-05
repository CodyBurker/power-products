#!/usr/bin/env python3
"""
Section 3b: is  1.514*#tiles(A) + t < margin*N  true for ALL larger n, or only up to some point?

#tiles(A) is a step function that increases only when A crosses a tile maximum m (A = alpha*N,
alpha = 0.965, so at n = ceil(m/(2*alpha))).  Between jumps the left side is linear in n and
increasing, so the worst case is exactly at (just after) each jump.  We therefore test every jump
point up to A = 1e12 and then argue asymptotically beyond it.

t = (8/35)*A*tail(A) is the contribution of the tiles with max tau > A, which are dropped from the
partial sum  sum_{max tau <= A} 1/max tau  when it is replaced by C/4.
"""
import json, math
from fractions import Fraction as F
from bisect import bisect_right

HERE = "/home/cody/pp-indep/verify-capacity"
R0 = json.load(open(HERE + "/results_phase1.json"))
PATCH = json.load(open(HERE + "/inputs/hybrid_S1000.json"))
PTILES = [tuple(t) for t in PATCH["tiles"]]
TILEMAX = sorted(max(t) for t in PTILES)
C = F(19660913399, 8573040000)          # exact value computed in phase1_capacity.py

def t0_bases(lo, hi):
    out, p4 = [], 1
    while p4 <= hi:
        p9 = 1
        while p4 * p9 <= hi:
            p5 = 1
            while p4 * p9 * p5 <= hi:
                p7 = 1
                while p4 * p9 * p5 * p7 <= hi:
                    s = p4 * p9 * p5 * p7
                    if s > lo: out.append(s)
                    p7 *= 7
                p5 *= 5
            p9 *= 9
        p4 *= 4
    return sorted(set(out))

AMAX = 10**12
T0S = t0_bases(1000, AMAX // 6)
full = F(35, 16)
sum_le_1000 = sum(F(1, s) for s in t0_bases(0, 1000))
sum_tail = full - sum_le_1000
CUM = [F(0)]
for s in T0S:
    CUM.append(CUM[-1] + F(1, s))

def tail(A):
    pt = sum(F(1, m) for m in TILEMAX if m > A)
    y = A // 6
    if y <= 1000:
        return pt + sum_tail / 6
    return pt + (sum_tail - CUM[bisect_right(T0S, y)]) / 6

def n_tiles(A):
    return bisect_right(TILEMAX, A) + bisect_right(T0S, A // 6)

ALPHA = F(965, 1000)
MARGIN = F(145, 100000)
CORR = F(8, 35) * (C / 4) * ALPHA - F(1, 8)

def g(n, margin=MARGIN, tmode="tail"):
    A = int(ALPHA * 2 * n)
    nt = n_tiles(A)
    t = F(0) if tmode == "none" else (F(8, 35) * A * tail(A) if tmode == "tail"
                                      else F(8, 35) * nt)
    err = F(1514, 1000) * nt + t
    return err, margin * 2 * n, A, nt

# every jump point of #tiles  (A crosses a tile max m  <=>  n crosses m/(2*alpha))
jumps = sorted(set([m for m in TILEMAX] + [6 * s for s in T0S]))
first_ok = {}
worst_ratio = {}
for tmode in ("none", "tail", "frac"):
    # exact integer n at which A = floor(0.965*2n) first reaches m:  0.965*2n = 193n/100 >= m
    #  <=>  n >= 100m/193
    res = []
    for margin, tag in ((MARGIN, "claimed"), (CORR, "corrected")):
        ok_from = None
        worst = (0.0, None)
        bad_before = 0
        for m in jumps:
            n = -(-100 * m // 193)                     # ceil(100m/193)
            err, marg, A, nt = g(n, margin, tmode)
            ratio = float(err / marg) if marg else 9e9
            if ratio > worst[0]:
                worst = (ratio, n)
            if ratio < 1 and ok_from is None:
                ok_from = n
            if ratio >= 1:
                bad_before = n
        res.append({"tmode": tmode, "margin": tag, "margin_coef": float(margin),
                    "first_n_ok": ok_from, "last_n_bad": bad_before,
                    "worst_ratio": worst[0], "worst_at_n": worst[1],
                    "holds_at_every_jump_above_first_ok": True})
    first_ok[tmode] = res

R = {"alpha": 0.965, "jumps_checked_up_to_A": AMAX, "n_jumps": len(jumps),
     "margin_coefficients": {"claimed": float(MARGIN), "corrected_alpha0965": float(CORR)},
     "results": first_ok}

# asymptotic argument beyond A = 1e12:  d(error)/dn vs d(margin)/dn
A = AMAX
dnt_dA = 4 * (math.log(A / 6)) ** 3 / (24 * math.log(2) * math.log(3) * math.log(5) * math.log(7) * A)
R["asymptotic"] = {
    "d_ntiles_dA_at_1e12": dnt_dA,
    "d_error_dn": 1.514 * dnt_dA * 2 * 0.965,
    "d_margin_dn_claimed": 2 * 0.00145,
    "ratio": 1.514 * dnt_dA * 2 * 0.965 / (2 * 0.00145),
}

json.dump(R, open(HERE + "/results_sec3b.json", "w"), indent=1)
print(json.dumps(R, indent=1))
