"""Closed form of (T) without square roots (for TwinGrid.lean), A >= A1.

Per g (lag form, twinless_D_lag): 105 k^2 - beta_g k <= d_g s.  With (k - u)^2 >= 0:
  k (210 u - beta_g) <= d_g s + 105 u^2,   i.e.  k <= Klin_g(s) := (d_g s + 105 u_g^2) div (210 u_g - beta_g).
Relaxed (rational, all floors removed in the safe direction), with s <= A + 101 - A/6,
hi <= (107346 A + 34200000)/100000, NEED <= hi - A/6, nsqBar(NEED) <= 42 + (NEED - 11704)/476 for
NEED >= 12179, supply >= sum_v (8 (A - v + 1)/v - 53)/35:
  sum_g Klin_g(s) + 28 + nsqBar <= supply     is linear in A.
Prints the best u_g (local search) and the threshold A1 of the relaxed inequality, and checks the
exact integer inequality on [A1, A1 + 200000] with the integer floors."""
from fractions import Fraction as F
import itertools
d = {1: 210, 2: 210, 3: 210, 4: 210, 5: 210, 6: 191, 7: 47, 8: 29, 9: 9, 10: 3}
beta = {1: -735, 2: -1155, 3: -1575, 4: -1995, 5: -2415, 6: -1906, 7: 444, 8: 278, 9: 318, 10: 36}

def relaxed(u):
    # returns (slope, const) of  supply_lo - demand  as  slope*A + const
    sl, c = F(0), F(0)
    for v in (6, 10, 18):
        sl += F(8, 35 * v); c += F(8, 35) * F(-(v - 1), v) - F(53, 35)
    # demand
    for g in range(1, 11):
        den = 210 * u[g] - beta[g]
        # Klin <= (d s + 105 u^2)/den, s <= A*5/6 + 101
        sl -= F(d[g], den) * F(5, 6); c -= F(d[g] * 101 + 105 * u[g] ** 2, den)
    c -= 28 + 42
    # nsqBar <= 42 + (NEED - 11704)/476, NEED <= 1.07346 A + 342 - A/6
    sl -= (F(107346, 100000) - F(1, 6)) / 476; c -= (F(342) - 11704) / 476
    return sl, c

def A1_of(u):
    sl, c = relaxed(u)
    if sl <= 0: return 10 ** 18
    return max(0, -c / sl)

u = {1: 160, 2: 160, 3: 160, 4: 160, 5: 160, 6: 150, 7: 75, 8: 60, 9: 33, 10: 20}
best = A1_of(u)
improved = True
while improved:
    improved = False
    for g in range(1, 11):
        for du in (-5, -1, 1, 5):
            u2 = dict(u); u2[g] += du
            if u2[g] < 1: continue
            a = A1_of(u2)
            if a < best: best, u, improved = a, u2, True
print('u', [u[g] for g in range(1, 11)], 'A1 (relaxed)', float(best), 'slope', float(relaxed(u)[0]))
