"""Lemma (B) — exact and analytic control of A(n) and the top interval |I| = N - A.

G(A) = #{gadgets (tau, k): max(tau) * k <= A} - #{core tiles}  (k = 1 excluded for core tiles)
     = sum_tau Phi(A // max(tau)) - c,     Phi(x) = #{1 <= k <= x : gcd(k, 210) = 1}.
Phi is computed exactly from one period table, so G(A) costs O(#tiles) and A(n) (the least A
with G(A) >= (n - #core bases) / 4) costs O(#tiles log N): every n up to 10^6 is cheap.
Analytic form: |Phi(x) - 8x/35| <= E_PHI for all x >= 0, hence
    | G(A) - (8/35) A sum_{max tau <= A} 1/max(tau) | <= E_PHI * #tiles(A) + c.
Usage: python3 research/scratch/capacity_check.py N_lo N_hi [step]   (prints min |I|/N)
"""
import json
import sys
from fractions import Fraction
from math import gcd

sys.path.insert(0, 'research/scratch')
from hybrid_tiling import t0_mins  # noqa: E402

TAB = [0] * 211
for x in range(1, 211):
    TAB[x] = TAB[x - 1] + (gcd(x, 210) == 1)
# sup over real x >= 0 (Phi is a step function: check each step's two ends), exact = 53/35;
# rounded up so float use is a valid upper bound (audit/capacity, 2026-12-05)
_E = max(max(abs(Fraction(TAB[x]) - Fraction(8 * x, 35)), Fraction(8 * (x + 1), 35) - TAB[x])
         for x in range(210))
assert _E == Fraction(53, 35)
E_PHI = 1.5143
D = json.load(open('data/tilings/hybrid_S1000.json'))
S0, FIN = D['S0'], [tuple(t) for t in D['tiles']]
CORES = json.load(open('data/tilings/cores.json'))


def phi(x):
    q, r = divmod(x, 210)
    return 48 * q + TAB[r]


def tile_maxes(L):
    out = [t[3] for t in FIN if t[3] <= L]
    out += [6 * x for x in t0_mins(L // 6) if x > S0 and 6 * x <= L]
    return sorted(out)


def A_of_n(n, maxes):
    c = CORES[str(n % 4)]
    t, j = c['t'], c['j']
    ncore = len(c['L']) + len(c['R'])
    G = (n - ncore) // 4
    lo, hi = 1, 2 * n

    def g(A):
        return sum(phi(A // m) for m in maxes if m <= A) - t   # k = 1 of the t core tiles
    while lo < hi:
        mid = (lo + hi) // 2
        if g(mid) >= G:
            hi = mid
        else:
            lo = mid + 1
    return lo, j


if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    maxes = tile_maxes(2 * b)
    worst = None
    for n in range(a, b + 1, step):
        A, j = A_of_n(n, maxes)
        frac = (2 * n - A - j) / (2 * n)
        if worst is None or frac < worst[0]:
            worst = (frac, n, A)
    print(f"E_PHI = {E_PHI:.3f}; n in [{a}, {b}] step {step}: min |I|/N = {worst[0]:.5f} at "
          f"n = {worst[1]} (A = {worst[2]})")


def all_n(n_max):
    """Exact A(n) for every n <= n_max via a sieve of gadget max cells (numpy).
    Returns (ns, A, I) arrays, I = N - A - j (size of the top interval)."""
    import numpy as np
    Amax = 2 * n_max
    cnt = np.zeros(Amax + 1, dtype=np.int64)
    rough = np.array([gcd(k, 210) == 1 for k in range(210)])
    for m in tile_maxes(Amax):
        K = Amax // m
        ks = np.arange(1, K + 1)
        ks = ks[rough[ks % 210]]
        np.add.at(cnt, m * ks, 1)
    G = np.cumsum(cnt)
    ns = np.arange(4, n_max + 1)
    out_A = np.zeros(len(ns), dtype=np.int64)
    out_I = np.zeros(len(ns), dtype=np.int64)
    for r in range(4):
        c = CORES[str(r)]
        t, j = c['t'], c['j']
        ncore = len(c['L']) + len(c['R'])
        sel = ns % 4 == r
        target = (ns[sel] - ncore) // 4 + t          # core tiles' k = 1 gadgets are excluded
        A = np.searchsorted(G, target)                # least A with G(A) >= target
        out_A[sel] = A
        out_I[sel] = 2 * ns[sel] - A - j
    return ns, out_A, out_I
