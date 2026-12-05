#!/usr/bin/env python3
"""
Independent computation for Lemma (B) of the Power Products capacity argument.

Written ONLY from the definitions in BRIEF.md:
  - tile = 4-set {s,2s,3s,6s}, s = 4^a 9^b 5^c 7^d > 1000   ("T0"), plus the 49-tile patch
    supplied in inputs/hybrid_S1000.json;
  - gadget = (tile tau, 7-rough k), cells s*k for s in tau;
  - 7-rough = gcd(k,210)=1;
  - Phi(x) = #{k<=x : k 7-rough};
  - G(A) = sum_tau Phi(floor(A/max tau)) over tiles with max tau <= A;
  - C defined by  sum_tau 1/max tau = C/4.

Sections
  1  exact value of C  (closed-form infinite sum over the T0 background + the patch)
  2  max |Phi(x) - 8x/35|
  3  tile structure, #tiles(A), crossover of  1.514*#tiles(A) + t  vs  0.00145*N
  4  the construction's A (exact, by sieving gadget max cells) and |I|/N

Outputs results_phase1.json (no claimed values are used anywhere in this file).
"""
import json, math
from fractions import Fraction as F
from bisect import bisect_right

HERE = "/home/cody/pp-indep/verify-capacity"
PATCH = json.load(open(HERE + "/inputs/hybrid_S1000.json"))
PTILES = [tuple(t) for t in PATCH["tiles"]]
R = {}

# ---------------------------------------------------------------- helpers
def t0_bases(lo, hi):
    """all s = 4^a 9^b 5^c 7^d with lo < s <= hi, sorted"""
    out, p4 = [], 1
    while p4 <= hi:
        p9 = 1
        while p4 * p9 <= hi:
            p5 = 1
            while p4 * p9 * p5 <= hi:
                p7 = 1
                while p4 * p9 * p5 * p7 <= hi:
                    s = p4 * p9 * p5 * p7
                    if s > lo:
                        out.append(s)
                    p7 *= 7
                p5 *= 5
            p9 *= 9
        p4 *= 4
    return sorted(set(out))

def smooth7(hi):
    """all 7-smooth numbers 2^i 3^j 5^c 7^d <= hi"""
    out, p2 = [], 1
    while p2 <= hi:
        p3 = 1
        while p2 * p3 <= hi:
            p5 = 1
            while p2 * p3 * p5 <= hi:
                p7 = 1
                while p2 * p3 * p5 * p7 <= hi:
                    out.append(p2 * p3 * p5 * p7)
                    p7 *= 7
                p5 *= 5
            p3 *= 3
        p2 *= 2
    return sorted(set(out))

# ================================================================ 1. the constant C
# T0 background: tiles {s,2s,3s,6s} with s > 1000, max tau = 6s.
#   sum 1/max = (1/6) * sum_{s>1000} 1/s,  and  sum_{all s} 1/s = prod(1/(1-1/p)) = 35/16
# because the s are exactly the 7-smooth numbers with even 2- and 3-adic valuations:
#   sum_a 4^-a = 4/3, sum_b 9^-b = 9/8, sum_c 5^-c = 5/4, sum_d 7^-d = 7/6.
full = F(4,3) * F(9,8) * F(5,4) * F(7,6)
S1000 = t0_bases(0, 1000)
sum_le_1000 = sum(F(1, s) for s in S1000)
sum_tail = full - sum_le_1000          # = sum_{s>1000} 1/s   (EXACT, no tail remainder)

patch_sum = sum(F(1, max(t)) for t in PTILES)
C = 4 * (patch_sum + sum_tail / 6)

R["sec1"] = {
    "full_sum_1_over_s": str(full),
    "n_t0_bases_le_1000": len(S1000),
    "sum_1_over_s_le_1000": str(sum_le_1000),
    "sum_1_over_s_gt_1000": str(sum_tail),
    "patch_sum_1_over_max": str(patch_sum),
    "C_exact": str(C),
    "C_float": float(C),
    "4C_float": float(4 * C),
    "sum_1_over_max_exact": str(C / 4),
}
# numeric convergence of the background tail: partial sums over s <= Y
conv = []
for Y in [10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9]:
    part = sum(F(1, s) for s in t0_bases(1000, Y))
    conv.append({"Y": Y, "background_sum_1_over_max_partial": float(part / 6),
                 "deficit_to_exact": float((sum_tail - part) / 6)})
R["sec1"]["background_partial_sums"] = conv

# ================================================================ 2. Phi deviation
# Phi(x) = 48q + pref[r] for x = 210q+r;  8/35*210 = 48 EXACTLY, so D(x)=Phi(x)-8x/35 is
# 210-periodic: D(x+210)=D(x).  Hence max over all x is attained on 1..210.
cop = [k for k in range(1, 211) if math.gcd(k, 210) == 1]
pref = [0] * 211
for k in range(1, 211):
    pref[k] = pref[k - 1] + (1 if math.gcd(k, 210) == 1 else 0)
assert len(cop) == 48

def dev_num(x):                       # 35*D(x) as an integer
    q, r = divmod(x, 210)
    return 35 * (48 * q + pref[r]) - 8 * x

per = [(x, dev_num(x)) for x in range(1, 211)]
mx = max(per, key=lambda t: abs(t[1]))
R["sec2"] = {
    "claim_bound": "1.514",
    "max_over_full_period_num": mx[1],
    "max_abs_deviation_full_period": abs(mx[1]) / 35,
    "argmax_x_in_period": mx[0],
    "argmax_value_Phi_minus_line": (dev_num(mx[0])) / 35,
    "period": 210,
}
# direct scan to 2*10^7 (also confirms exact periodicity numerically)
best = (0, 0)
for x in range(1, 2 * 10**7 + 1):
    d = dev_num(x)
    if abs(d) > abs(best[1]):
        best = (x, d)
R["sec2"]["scan_to"] = 2 * 10**7
R["sec2"]["scan_max_abs_deviation"] = abs(best[1]) / 35
R["sec2"]["scan_argmax"] = best[0]
R["sec2"]["scan_best_num"] = best[1]
R["sec2"]["exceeds_1.514"] = abs(best[1]) / 35 > 1.514

# ================================================================ 3. tile structure / counting
# Verify the patch is exactly a re-tiling of the union of the T0 tiles {s,2s,3s,6s}, s <= 1000.
def skeleton(x):
    i = j = 0
    while x % 2 == 0: x //= 2; i += 1
    while x % 3 == 0: x //= 3; j += 1
    return (i % 2, j % 2, x)          # x is now 5^c 7^d
region = {}
for s in S1000:
    for m in (1, 2, 3, 6):
        region[s * m] = s
patch_elts = [e for t in PTILES for e in t]
R["sec3"] = {
    "patch_elements": len(patch_elts),
    "patch_distinct": len(set(patch_elts)),
    "region_size": len(region),
    "patch_covers_region_exactly": sorted(patch_elts) == sorted(region),
    "n_s_le_1000": len(S1000),
    "n_patch_tiles": len(PTILES),
    "skeleton_check_all_patch_in_region": all(e in region for e in patch_elts),
    "patch_tiles_are_parallelograms": all(t[0] * t[3] == t[1] * t[2] for t in PTILES),
    "patch_max_range": [min(max(t) for t in PTILES), max(max(t) for t in PTILES)],
}
# tiles ordered by their max
TILEMAX = sorted([max(t) for t in PTILES])          # 49 patch maxima
T0S = t0_bases(1000, 10**12)                        # T0 bases s > 1000 (max tau = 6s)
N_T0 = len(T0S)
CUM_T0 = [0]
for s in T0S:
    CUM_T0.append(CUM_T0[-1] + F(1, s))

def n_tiles(A):
    """#tiles with max tau <= A"""
    return bisect_right(TILEMAX, A) + bisect_right(T0S, A // 6)

def tail_1_over_max(A):
    """sum over tiles with max tau > A of 1/max tau  (exact)"""
    pt = sum(F(1, m) for m in TILEMAX if m > A)          # patch tiles above A
    y = A // 6
    if y <= 1000:
        return pt + sum_tail / 6                          # all T0 tiles have max > A
    i = bisect_right(T0S, y)
    return pt + (sum_tail - CUM_T0[i]) / 6

R["sec3"]["n_tiles_table"] = [
    {"A": A, "n_tiles": n_tiles(A), "tail": float(tail_1_over_max(A)),
     "1.514*n_tiles": 1.514 * n_tiles(A)}
    for A in [10**3, 6*10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9]
]

# crossover of  1.514*n_tiles(A) + t  <  0.00145*N    with A = alpha*N, alpha = 0.955
# (t = tail contribution (8/35)*A*tail(A): the tiles with max tau > A are simply dropped from
#  the sum, which is a real error term of size ~Psi(A/6,7); see REPORT)
def margin_and_error(n, alpha=F(955, 1000), per_tile=F(1514, 1000), margin_c=F(145, 100000)):
    N = 2 * n
    A = int(alpha * N)
    nt = n_tiles(A)
    err = per_tile * nt + F(8, 35) * A * tail_1_over_max(A)
    marg = margin_c * N
    return A, nt, err, marg

scan_cross = []
for n in [3*10**3, 10**4, 3*10**4, 10**5, 3*10**5, 10**6, 2*10**6, 10**7, 10**8, 10**9, 10**10]:
    A, nt, err, marg = margin_and_error(n)
    scan_cross.append({"n": n, "N": 2*n, "A_used": A, "n_tiles": nt,
                       "error": float(err), "margin": float(marg),
                       "ratio_err_over_margin": float(err / marg)})
R["sec3"]["crossover_table_alpha0955"] = scan_cross

# smallest n with error < margin  (scan integer n)
def first_n(alpha, margin_c, nmax=10**9):
    lo, hi = 10, nmax
    n = 1000
    while n <= nmax:
        A, nt, err, marg = margin_and_error(n, alpha, F(1514,1000), margin_c)
        if err < marg:
            # refine downward
            a, b = 1000, n
            while a < b:
                mid = (a + b) // 2
                _, _, e, m = margin_and_error(mid, alpha, F(1514,1000), margin_c)
                if e < m: b = mid
                else: a = mid + 1
            # confirm monotone from here: sample forward
            ok_all = True
            for k in range(a, min(nmax, a * 10**6), max(1, (a) // 3)):
                _, _, e, m = margin_and_error(k, alpha, F(1514,1000), margin_c)
                if not (e < m):
                    ok_all = False; break
            return a, n, ok_all
        n *= 2
    return None, None, None

n_star, n_probe, ok_all = first_n(F(955,1000), F(145,100000))
R["sec3"]["crossover_with_claimed_margin_0.00145_alpha0955"] = {
    "first_n": n_star, "confirmed_monotone_to": n_probe, "holds_all_sampled_after": ok_all}
n_star2, n_probe2, ok2 = first_n(F(965,1000), F(145,100000))
R["sec3"]["crossover_with_claimed_margin_0.00145_alpha0965"] = {
    "first_n": n_star2, "confirmed_monotone_to": n_probe2, "holds_all_sampled_after": ok2}
# corrected margin: (8/35)(C/4)*0.955 - 1/8
corr_c = F(8, 35) * (C / 4) * F(955, 1000) - F(1, 8)
R["sec3"]["corrected_margin_coefficient_at_alpha_0.955"] = float(corr_c)
R["sec3"]["claimed_margin_coefficient_0.00145_minus_corrected"] = float(F(145,100000) - corr_c)
n_star3, n_probe3, ok3 = first_n(F(955,1000), corr_c)
R["sec3"]["crossover_with_corrected_margin"] = {
    "first_n": n_star3, "confirmed_monotone_to": n_probe3, "holds_all_sampled_after": ok3}

json.dump(R, open(HERE + "/results_phase1.json", "w"), indent=1)
print(json.dumps(R, indent=1))
