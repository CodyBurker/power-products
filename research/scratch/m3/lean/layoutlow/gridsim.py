"""Greedy grid simulation for LayoutLow: F(A) = gadgetCount(A) (exact), checks per interval
[A_i, A_{i+1}]:  (a) a1*A_{i+1} <= a0*(8 F(A_i) - 16)
                 (b) 100*(8 F(A_{i+1}) - 8) <= 106*A_i
                 (c) 1899*(4 F(A_{i+1}) - 3) <= 1000*A_i + C
usage: gridsim.py A_start A_end C [a1 a0]"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyze import gadget_counts, smooth_upto, top_of

A0, A1, C = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
a1, a0 = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (1045, 1000)
F = gadget_counts(A1 + 10)
sm = smooth_upto(A1 + 10)
tops = [x for x in sm if top_of(x) == x]
import bisect


def ok(L, R):
    return (a1 * R <= a0 * (8 * F[L] - 16) and 100 * (8 * F[R] - 8) <= 106 * L
            and 1899 * (4 * F[R] - 3) <= 1000 * L + C)


pts = [A0]
cost = 0
A = A0
while A < A1:
    # largest R with ok(A, R)
    lo, hi = A, A1
    if not ok(A, A + 1):
        print('FAIL at', A); break
    step = 1
    while A + 2 * step <= A1 and ok(A, A + 2 * step):
        step *= 2
    lo, hi = A + step, min(A1, A + 2 * step)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if ok(A, m):
            lo = m
        else:
            hi = m
    if hi == A1 and ok(A, A1):
        lo = A1
    A = lo
    pts.append(A)
    cost += bisect.bisect_right(tops, A)
print('points', len(pts), 'phi evals', cost, 'first', pts[:8], 'last', pts[-3:])
