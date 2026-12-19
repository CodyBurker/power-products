"""Pointwise thresholds with g = gadgetCount(A) (exact), uniform in r (hi >= 8g - 16, n <= 4g - 3):
  weak : 103 A <= 100 (8g - 16)  and  A + 200 < 8g - 16
  (a)  : 1045 A <= 1000 (8g - 16)
  (b)  : 100 (8g - 8) <= 106 A
  (c)  : 1899 (4g - 3) <= 1000 A + C
For each: the largest failing A below M; then the least n such that selA >= that A + 1 for all n' >= n."""
import sys, os, bisect
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyze import gadget_counts, CORE
M = int(sys.argv[1]); C = int(sys.argv[2])
g = gadget_counts(M)
tests = {
    'weak': lambda A, x: 103 * A <= 100 * (8 * x - 16) and A + 200 < 8 * x - 16,
    'a': lambda A, x: 1045 * A <= 1000 * (8 * x - 16),
    'b': lambda A, x: 100 * (8 * x - 8) <= 106 * A,
    'c': lambda A, x: 1899 * (4 * x - 3) <= 1000 * A + C,
}
for k, f in tests.items():
    last = max((A for A in range(30, M) if not f(A, g[A])), default=None)
    # least n0 with selA(n) > last for all n >= n0
    n0 = None
    if last is not None:
        bad = 0
        for n in range(10, M // 2 - 100):
            r = n % 4; c, j, t = CORE[r]; G = (n - c) // 4
            A = bisect.bisect_left(g, G + t)
            if A <= last:
                bad = n
        n0 = bad + 1
    print(k, 'largest failing A', last, ' n from', n0)
