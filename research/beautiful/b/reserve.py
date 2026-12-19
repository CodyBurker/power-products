"""Reserve capacity versus reserve need.

cap(N)  = max over exactly-packable inventories v in F(N) of min_u mu_u(v),
          mu_u(v) = u.v - G_u(N)  (u in U5): the largest uniform odd-tile reserve a design at N
          can carry.
need(N) = 4 popcount(N) + 7: a reserve >= need(N) in every functional is self-sustaining under
          N -> 2N and N -> 2N+2 when the arithmetic boundary costs nothing (K = 0); see PROOF.md.
Also the exact per-chain test: simulate mu along all digit sequences of length T from N with the
starting reserve cap(N) (supply exactly doubles, K = 0) and report whether mu stays >= 0.
"""
import sys
import numpy as np
from columns import M
from region import feasible
from margin import G, U5, e_formula
import margin


def cap(N):
    F, S = feasible(M(N))
    a = np.arange(F.shape[0])[:, None]
    c = np.arange(F.shape[1])[None, :]
    best = None
    for u in U5:
        m = u[0] * a + u[1] * c - G(u, N)
        best = m if best is None else np.minimum(best, m)
    best = np.where(F, best, -10**9)
    i = np.unravel_index(np.argmax(best), best.shape)
    return int(best[i]), (int(i[0]), int(i[1]))


def g0(u, L):
    return 0 if L < 3 else margin.g(u, L)


def e_all(u, N):  # valid for every even N (TESTED N <= 3000)
    top = N.bit_length() - 1
    return sum(g0(u, j) + g0(u, j + 2) - 2 * g0(u, j + 1) for j in range(top) if (N >> j) & 1) + g0(u, top)


def worst_chain(N, mu, T):
    """min over all 2^T digit sequences of the minimum reserve reached (supply doubles exactly)."""
    worst = min(mu.values())
    frontier = [(N, mu)]
    for _ in range(T):
        nxt = []
        for (n, m) in frontier:
            for N2 in (2 * n, 2 * n + 2):
                m2 = {u: 2 * m[u] - e_all(u, n) for u in U5}
                worst = min(worst, min(m2.values()))
                nxt.append((N2, {u: min(v, 10**6) for u, v in m2.items()}))
        frontier = nxt
    return worst


if __name__ == "__main__":
    for N in [int(x) for x in sys.argv[1:]]:
        c, v = cap(N)
        F, S = feasible(M(N))
        mu = {u: u[0] * v[0] + u[1] * v[1] - G(u, N) for u in U5}
        w = worst_chain(N, mu, 8) if c >= 0 else None
        print("N=%6d pc=%2d cap=%4d need=%3d  v*=%s mu=%s  worst over 2^8 chains: %s"
              % (N, bin(N).count("1"), c, 4 * bin(N).count("1") + 7, v, list(mu.values()), w))
