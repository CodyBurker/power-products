"""Agent F, T11: even-exponent budget if every length-5 and length-6 column is self-cancelling.
Demand >= c3 + 3 c5 + 2 c6 + sum_{L odd >= 7} c_L ; supply = #(exponents = 2 mod 4) = #odd in (N/4, N/2]."""
def cnt(N):
    c = {}
    for k in range(3, N // 4 + 1, 2):
        L = (N // k).bit_length(); c[L] = c.get(L, 0) + 1
    return c
def demand(N):
    c = cnt(N)
    return c.get(3, 0) + 3 * c.get(5, 0) + 2 * c.get(6, 0) + sum(v for L, v in c.items() if L >= 7 and L % 2)
def supply(N): return (N // 2 + 1) // 2 - (N // 4 + 1) // 2
Ns = [N for N in range(8, 40001, 2) if N % 8 in (0, 6)]
viol = [N for N in Ns if demand(N) > supply(N)]
ok = [N for N in Ns if demand(N) <= supply(N)]
print("Z-exact N (0,6 mod 8) <= 40000 with demand > supply:", len(viol), "of", len(Ns))
print("largest N where the budget still allows it:", max(ok), "; first violation:", viol[0])
print("examples:", [(N, demand(N), supply(N)) for N in (256, 1024, 4096, 40000)])
