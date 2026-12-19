"""Room grid for LayoutLow.lean (exact gadgetCount F on both ends, uniform in r):
interval [a, b] is good iff  Dbar(8F(b) - 8 - ceil(a/6)) + b + 100 <= 8F(a) - 16,
Dbar(x) = 476 + 4*((x - 12179 + 475) // 476) (x - 12179 truncated at 0; regime-1 ladder bound of
research/m3_proof.md Lemma 5(c)).  Prints the greedy interval list on [lo, hi], and the last
A < lo at which the pointwise check fails."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyze import gadget_counts
lo, hi = int(sys.argv[1]), int(sys.argv[2])
F = gadget_counts(hi + 10)
D = lambda x: 476 + 4 * ((max(x - 12179, 0) + 475) // 476)
good = lambda a, b: D(8 * F[b] - 8 - (a + 5) // 6) + b + 100 <= 8 * F[a] - 16
last = max(A for A in range(1000, lo) if not good(A, A))
print('pointwise (uniform r) room fails last at', last)
pts = []; a = lo
while a <= hi:
    assert good(a, a), a
    b = a
    while b + 1 <= hi and good(a, b + 1):
        b += 1
    pts.append(a); a = b + 1
print(len(pts), 'intervals; starts:', pts)
