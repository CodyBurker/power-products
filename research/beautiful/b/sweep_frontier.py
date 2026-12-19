"""TESTED sweep of the frontier theorem (frontier.check) and of the polygon theorem (region)."""
import sys, time
from frontier import check
from region import feasible, polygon_points
from columns import M
lo, hi, step = map(int, sys.argv[1:4])
t = time.time(); bad = []
for N in range(lo, hi + 1, step):
    ok, _, d = check(N)
    Mc = M(N); F, S = feasible(Mc); P, _ = polygon_points(Mc, F.shape, S)
    if not ok or not (F == P).all():
        bad.append(N)
print("N in [%d,%d] step %d: frontier/polygon failures %s (%.0fs)" % (lo, hi, step, bad, time.time() - t))
