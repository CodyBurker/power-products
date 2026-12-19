"""Odd-demand functionals and their behaviour under doubling.

g_u(L) (min of u.(a,c) over decompositions of a height-L column), u in U5, has the closed form
  (1,1): (0,1,2,1)[L mod 4]           number of odd tiles >= 'distance of L mod 4 from 0'
  (3,1): (0,1,2,3)[L mod 4] (+4 if L = 6)   weight 3 per 3-tile, 1 per 5-tile
  (1,3): (0,3,2,1)[L mod 4]           weight 1 per 3-tile, 3 per 5-tile
  (1,0): 1 if L in {3,7,11}, 2 if L = 6, else 0      (forced threes)
  (0,1): 1 if L = 5, else 0                          (forced fives)
Checks: closed form vs brute force (L <= 200); the doubling defect
  e_u(N) = G_u(2N) - 2 G_u(N) = sum_{set bits j of N, j < top} Δ²g_u(j+1) + g_u(top)
(Δ²g(L) = g(L-1) + g(L+1) - 2 g(L); 'top' = index of the leading bit), N = 0 mod 8.
"""
import sys
from columns import M
from frontier import g as g_brute, U5


def g(u, L):
    r = L % 4
    if u == (1, 1):
        return (0, 1, 2, 1)[r]
    if u == (3, 1):
        return (0, 1, 2, 3)[r] + (4 if L == 6 else 0)
    if u == (1, 3):
        return (0, 3, 2, 1)[r]
    if u == (1, 0):
        return {3: 1, 7: 1, 11: 1, 6: 2}.get(L, 0)
    if u == (0, 1):
        return 1 if L == 5 else 0


def G(u, N):
    return sum(k * g(u, L) for L, k in M(N).items())


def d2(u, L):
    return g(u, L - 1) + g(u, L + 1) - 2 * g(u, L)


def e_formula(u, N):
    top = N.bit_length() - 1
    return sum(d2(u, j + 1) for j in range(top) if (N >> j) & 1) + g(u, top)


if __name__ == "__main__":
    bad = [(u, L) for u in U5 for L in range(3, 201) if g(u, L) != g_brute(u, L)]
    print("closed form of g_u vs brute force, L in [3,200]: mismatches", bad)
    maxN = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    badN = []
    for N in range(16, maxN + 1, 8):
        for u in U5:
            if G(u, 2 * N) - 2 * G(u, N) != e_formula(u, N):
                badN.append((N, u))
    print("e_u formula, N = 0 mod 8 in [16,%d]: mismatches %d %s" % (maxN, len(badN), badN[:5]))
    print("second differences Δ²g_u(L), L = 4..16:")
    for u in U5:
        print(u, [d2(u, L) for L in range(4, 17)])
