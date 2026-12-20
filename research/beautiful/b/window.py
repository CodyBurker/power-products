"""Width of the exact window for the frame heights H(N) (column 1 as a column of height t).
For the balanced minimal-charge packing (sim_exact.base): lam + rho = flex = number of extra odd
tiles (in 3+5 pairs) the packing can absorb, pools up/dn of switchable columns, and the canonical
inventory (p*, q*).  Also: fraction of exact F covered by the staircase window (N <= 4096, DP)."""
import sys
from collections import Counter
import sim_exact as S
S.BAL = True
for e in range(10, 21):
    N = 2 ** e
    cnt, p, q = S.base(N)
    lam, rho, up, dn = S.margins(cnt, p, q, S.frameH(N))
    print("N=2^%d  p*=%d (%.4fN) q*=%d (%.4fN)  flex=lam+rho=%d (N/%.0f)  pools up=%d dn=%d"
          % (e, p, p / N, q, q / N, lam + rho, N / (lam + rho), up, dn))
