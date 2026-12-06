"""Cross-check / generator for TwinGrid.lean: condition (T) on [16122, 16817] with exact K_g.

Lean form per interval [a, b] (all A in [a, b], every r, every hi with hi + 8 <= 8 gadgetCount A):
  K_g := exact greedy K_g(span b), certificate  span(b) < (K_g+1)(2g+2) + exc_g(K_g+1, N = span b)
  sum_g K_g + 19 + nsqBar(8 gcF(b) - 8 - ceil(a/6)) + 3 + 6 <= Phi(a//6) + Phi(a//10) + Phi(a//18)
span(A) = A + 101 - ceil(A/6) (non-decreasing), gcF as in PowerProducts/LayoutLow.lean (gcF = gadgetCount
for A <= 40000), nsqBar(x) = 42 + (x - 12179 + 475)//476 (truncated subtraction).
Usage: twin_grid.py [lo hi]   prints the greedy interval list and the per-interval data.
"""
import re, sys, os
from math import gcd
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), *(['..'] * 5)))
src = open(os.path.join(ROOT, 'PowerProducts', 'LayoutLow.lean')).read()
TOPS = [int(x) for x in re.search(r'def topsNat : List ℕ := \[([^\]]*)\]', src).group(1).split(',')]

def rough(x): return gcd(x, 210) == 1
def Phi(x): return sum(1 for k in range(1, x % 210 + 1) if rough(k)) + 48 * (x // 210)
def gcF(A): return sum(Phi(A // t) for t in TOPS)
def inR(g, r): return all(not rough((r + t) % 210) for t in range(1, g))
DG = {g: {d for d in range(210) if any(inR(g, a) and inR(g, (a + d) % 210) for a in range(210))}
      for g in range(1, 11)}
assert [len(DG[g]) for g in range(1, 11)] == [210] * 5 + [191, 47, 29, 9, 3]

def span(A): return A + 101 - (A + 5) // 6
def tsub(a, b): return max(a - b, 0)
def nsqBar(x): return 42 + (tsub(x, 12179) + 475) // 476

def K_exact(g, s):
    k, tot, q = 0, 0, g + 1
    while True:
        while q % 210 not in DG[g]: q += 1
        if tot + q + g + 1 > s: return k
        tot += q + g + 1; k += 1; q += 1

def exc(g, k, N):
    """Lean excAux p (g+1) k N 0 0 = sum_{L<N} (k - cnt(g+1, L+1))^+."""
    m, c, tot = g + 1, 0, 0
    for L in range(N):
        if (m + L) % 210 in DG[g]: c += 1
        tot += tsub(k, c)
    return tot

def interval(a, b):
    s = span(b)
    K = [K_exact(g, s) for g in range(1, 11)]
    for g, k in zip(range(1, 11), K):
        assert s < (k + 1) * (2 * g + 2) + exc(g, k + 1, s), (g, k)
    nb = nsqBar(8 * gcF(b) - 8 - (a + 5) // 6)
    sup = Phi(a // 6) + Phi(a // 10) + Phi(a // 18)
    return K, nb, sup, sup - (sum(K) + 19 + nb + 3 + 6)

def ok(a, b):
    s = span(b)
    K = [K_exact(g, s) for g in range(1, 11)]
    nb = nsqBar(8 * gcF(b) - 8 - (a + 5) // 6)
    return Phi(a // 6) + Phi(a // 10) + Phi(a // 18) - (sum(K) + 19 + nb + 3 + 6) >= 0

if __name__ == '__main__':
    lo, hi = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (16122, 16817)
    pts, a = [], lo
    while a <= hi:
        b = a
        assert ok(a, a), ('fails at single point', a, interval(a, a))
        while b < hi and ok(a, b + 1): b += 1
        pts.append((a, b)); a = b + 1
    for a, b in pts:
        print(a, b, span(b), interval(a, b))
    print('intervals', len(pts))
