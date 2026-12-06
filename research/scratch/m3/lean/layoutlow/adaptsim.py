"""Simulate the kernel checker with an adaptive step rule (no stored table).
From A with f = F(A): Ra = (a0*(8f-16))//a1 (largest R allowed by (a));
Rc: from (c) with predicted F(R) <= f + (R-A)*p, p = 135/1000:
   1899*(4*(f + (R-A)*135/1000) - 3) <= 1000*A + C  ->  R-A <= (1000A + C + 5697 - 7596 f)*1000/(7596*135)
Rb similar.  R = min(Ra, Rc, Rb), at least A+1; then check ok(A,R); if it fails, R := A + (R-A)//2 (repeat).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyze import gadget_counts, smooth_upto, top_of
import bisect
A0, A1, C = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
P = int(sys.argv[4]) if len(sys.argv) > 4 else 135
F = gadget_counts(2 * A1)
tops = [x for x in smooth_upto(A1 + 10) if top_of(x) == x]


def ok(L, R):
    return (1045 * R <= 1000 * (8 * F[L] - 16) and 100 * (8 * F[R] - 8) <= 106 * L
            and 1899 * (4 * F[R] - 3) <= 1000 * L + C)


A = A0; evals = 0; pts = 0; fails = 0; phis = 0
while A < A1:
    f = F[A]
    Ra = (1000 * (8 * f - 16)) // 1045
    sc = (1000 * A + C + 5697 - 7596 * f) * 1000 // (7596 * P)
    sb = (106 * A - 800 * f + 800) * 1000 // (800 * P)
    R = max(A + 1, min(Ra, A + sc, A + sb))
    while True:
        evals += 1; phis += bisect.bisect_right(tops, R)
        if ok(A, R):
            break
        fails += 1
        if R == A + 1:
            print('FAIL', A); sys.exit()
        R = A + (R - A) // 2
    A = R; pts += 1
print('points', pts, 'F evals', evals, 'fails', fails, 'phis', phis)
