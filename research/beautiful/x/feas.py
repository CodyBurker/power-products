"""Feasible exact inventories (p, q) at N (Theorem E), and distance of an inventory to them."""
import sys
from engine import *

def feasible_set(N, gp=None, prange=None):
    H = heights(N, gp)
    S = sum(L * c for L, c in H.items())
    out = []
    for p in range(0, S // 3 + 1):
        for q in range(0, (S - 3 * p) // 5 + 1):
            r4 = S - 3 * p - 5 * q
            if r4 % 4 == 0 and theorem_E(H, p, r4 // 4, q):
                out.append((p, q))
    return out

if __name__ == '__main__':
    for N in map(int, sys.argv[1:]):
        fs = feasible_set(N)
        ps = [p for p, q in fs]
        print(N, len(fs), 'p range', min(ps), max(ps), 'q range', min(q for p, q in fs), max(q for p, q in fs), fs[:12])
