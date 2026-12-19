"""Data for TwinGrid.lean: per interval [a, b] the K_g = K_g(span b) and the truncation N_g = a_{K_g} - g
(a_K the (K+1)-th admissible q >= g + 1), so that excAux(K+1, N) is the full excess; and the
closed-form constants (u_g, den_g = 210 u_g - beta_g, c_g = 105 u_g^2)."""
from twin_grid import span, K_exact, exc, DG
from twin_grid_l3 import data
def nth_adm(g, i):
    q, c = g + 1, -1
    while True:
        if q % 210 in DG[g]:
            c += 1
            if c == i: return q
        q += 1
for a, b in [(16122, 16183), (16184, 16279), (16280, 16493), (16494, 16817), (16818, 16899)]:
    K, nb, sup, m = data(a, b)
    s = span(b)
    N = [nth_adm(g, k) - g for g, k in zip(range(1, 11), K)]
    for g, k, n in zip(range(1, 11), K, N):
        assert s < (k + 1) * (2 * g + 2) + exc(g, k + 1, n)
    print(f'({a}, {b}, {K}, {N}),  -- margin {m}')
beta = {1: -735, 2: -1155, 3: -1575, 4: -1995, 5: -2415, 6: -1906, 7: 444, 8: 278, 9: 318, 10: 36}
u = [165, 163, 161, 159, 157, 152, 82, 64, 36, 20]
print('den', [210 * u[g - 1] - beta[g] for g in range(1, 11)], 'c', [105 * x * x for x in u])
