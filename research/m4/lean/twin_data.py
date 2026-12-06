"""Data for M4/Twin.lean: (T1) and (T2) on [12810, 16121] by one interval each.
K_g = K_g(span 16121), N_g = a_{K_g} - g (so excAux(K+1, N) is the full excess), Sid'_g(span 16121),
and the two numeric inequalities with the Lean bounds (gcF at 12810, nsqBarI at the L3 upper hi)."""
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'scratch',
                                'm3', 'lean', 'lt'))
from twin_grid import span, K_exact, exc, DG, gcF, Phi, nsqBar  # noqa: E402


def nth_adm(g, i):
    q, c = g + 1, -1
    while True:
        if q % 210 in DG[g]:
            c += 1
            if c == i:
                return q
        q += 1


def sidF(k):
    return sum((i * (i + 1) + 3) // 4 for i in range(k))


def sid(g, s):
    k = 0
    while (k + 1) * (2 * g + 2) + sidF(k + 1) <= s:
        k += 1
    return k


a, b = 12810, 16121
s = span(b)
K = [K_exact(g, s) for g in range(1, 11)]
N = [nth_adm(g, k) - g for g, k in zip(range(1, 11), K)]
for g, k, n in zip(range(1, 11), K, N):
    assert s < (k + 1) * (2 * g + 2) + exc(g, k + 1, n)
SD = [sid(g, s) for g in range(1, 11)]
hiL3 = (107346 * b + 34200000) // 100000
nb = nsqBar(hiL3 - (a + 5) // 6)
G = gcF(a) - 4
PH = Phi(a // 6) + Phi(a // 10) + Phi(a // 18)
print('s', s, 'K', K, 'sum', sum(K), 'N', N)
print('Sid', SD, 'sum', sum(SD), 'nsqbar', nb, 'gcF(a)-4', G, 'Phi sum', PH)
print('T1 margin', G - (sum(K) + 159 + nb), 'T2 margin', PH - (sum(SD) + 28 + nb))
