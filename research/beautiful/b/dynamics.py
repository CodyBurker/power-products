"""Inventory dynamics under doubling, alphabet {3,4,5}.

State: the set R(N) of inventories (a, c) = (#3, #5) reachable at N.  Transition N -> 2N
(geometrically identical to N -> 2N+2, since M(2N) = M(2N+2) for N even):
  strict : w = 2v exactly must lie in F(2N)  (only possible when the cell count allows;
           cells(2N) = 2 cells(N) + m, m = floor(log2 N); the m new cells come as 4-tiles)
  loose  : any w in F(2N) with w <= 2v componentwise (odd tiles may be dissolved into 4-tiles,
           H2) -- the most generous arithmetic interface.
Reports, along doubling chains, whether R stays non-empty and the margin of 2v above the
lower-left frontier.
"""
import sys
import numpy as np
from columns import M
from region import feasible


def Fset(N):
    F, S = feasible(M(N))
    return {(int(a), int(c)) for a, c in zip(*np.nonzero(F))}, S


def step(R, N2, mode):
    F2, S2 = Fset(N2)
    out = set()
    for (a, c) in R:
        if mode == "strict":
            if (2 * a, 2 * c) in F2:
                out.add((2 * a, 2 * c))
        else:
            for (x, y) in F2:
                if x <= 2 * a and y <= 2 * c:
                    out.add((x, y))
    return out, F2


if __name__ == "__main__":
    N0 = int(sys.argv[1])
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    mode = sys.argv[3] if len(sys.argv) > 3 else "loose"
    plus = sys.argv[4] if len(sys.argv) > 4 else "0" * steps  # '1' = use 2N+2
    R, S = Fset(N0)
    N = N0
    print("N=%d |F|=%d" % (N, len(R)))
    for i in range(steps):
        N2 = 2 * N + (2 if plus[i] == "1" else 0)
        R, F2 = step(R, N2, mode)
        print("N=%d (%s) |F|=%d |reachable|=%d sample=%s" % (N2, bin(N2), len(F2), len(R), sorted(R)[:4]))
        N = N2
        if not R:
            break
