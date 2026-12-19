"""Referee check of the parameter lemmas of the paper (Sections 5-6), in closed form.

For every n in [LO, HI] it computes the parameters of Design L from the column-length counts
(no enumeration of 1..2n), and asserts every inequality and identity the paper states with
explicit constants:
  * the count bounds (C1)-(C5) and the inequalities (I1)-(I6),
  * the well-formedness of the three chains (Lemma "chains"),
  * the square gadget (Lemma "root"),
  * the exact count 4(Q_s - Q_d) = C_1 - |J| (Lemma "count") and |J| <= 12,
  * the coin-level bound 8 K_8 + 8 >= 4c (K) with the surplus quads subtracted,
  * the size bound (L_1 + 1) N <= N^2/512 <= 4c(c-1) and 512 L_1 <= N.
Untrusted discovery aid, not a proof.  Usage: python3 params.py LO HI
"""
import sys
from math import isqrt


def G(u):                     # number of odd k with 3 <= k <= u
    return max(0, (u + 1) // 2 - 1)


def params(n):
    N = 2 * n
    eps = 1 if n % 4 == 1 else 0
    zeta = 1 if n % 4 == 2 else 0
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    c = N // 32
    L1 = N.bit_length()            # floor(log2 N) + 1
    # K[j] = number of columns k >= 3 of length j
    K = {}
    j = 3
    while N >> (j - 1) >= 3:
        K[j] = G(N >> (j - 1)) - G(N >> j)
        j += 1
    p = None
    if eps:
        s = isqrt(87 * N // 128)
        p = s if s % 2 else s - 1
    lens = dict(K)                 # multiset of effective lengths L'_k (k >= 3)
    if p:
        Lp = (N // p).bit_length()
        lens[Lp] -= 1
        lens[Lp - 1] = lens.get(Lp - 1, 0) + 1
    m = sum(v for L, v in lens.items() if L % 2)
    F = sum(v for L, v in lens.items() if L % 4 == 1)
    H = sum(v for L, v in lens.items() if L % 4 == 2)
    T = m - F
    t = {0: 0, 1: 5, 2: 6, 3: 3}
    Qd = sum(v * (L - t[L % 4]) // 4 for L, v in lens.items())
    cells = sum(v * L for L, v in lens.items())
    a = m - c
    x0 = 2 * sigma + 4 * a + 4 * eps
    x1 = x0 + 8 * H
    xi = tau + 2 * c + 2
    hole = 3 * sigma + 4 * a - 2 * F - 2
    e = sigma + 2 * a
    return dict(N=N, eps=eps, zeta=zeta, sigma=sigma, tau=tau, c=c, L1=L1, K=K, p=p, m=m, F=F,
                H=H, T=T, Qd=Qd, cells=cells, a=a, x0=x0, x1=x1, xi=xi, hole=hole, e=e)


def check(n):
    P = params(n)
    N, eps, zeta, sigma, tau, c, L1 = (P[k] for k in ("N", "eps", "zeta", "sigma", "tau", "c", "L1"))
    m, F, H, T, a, x0, x1, xi, hole, e, p = (P[k] for k in
                                             ("m", "F", "H", "T", "a", "x0", "x1", "xi", "hole", "e", "p"))
    bad = []

    def need(cond, name):
        if not cond:
            bad.append(name)
    # elementary facts
    need(N < 4 * sigma <= N + 8 and sigma % 2 == 1, "sigma")
    need(N - 2 <= 2 * tau <= N and tau % 2 == 1, "tau")
    need(x0 % 4 == 2, "x0 mod 4")
    # counts (C1)-(C5), in integer form
    need(5 * N - 192 < 64 * m and 128 * m < 11 * N + 384, "C1")
    need(512 * F < 9 * N + 1024, "C2")
    need(1024 * H < 9 * N + 2048, "C3")
    need(16 * T > N - 32, "C4")
    need(N - 32 < 32 * c <= N, "C5")
    # (I1)-(I6)
    need(a >= F, "I1")
    need(16 * a <= N - 20, "I2")          # 4a <= N/4 - 5
    need(8 * a + 16 * c <= N - 12, "I3")  # 2a + 4c <= N/4 - 3
    need(8 * a + 8 * c + 16 * H <= N - 28, "I4")  # 4a+4c+8H <= N/2 - 14
    need(2 * c + 4 * F + 2 <= 4 * a, "I5")
    need(8 * a + 32 * H + 100 <= N, "I6")  # 2a + 8H + 25 <= N/4
    # chains well formed: lo <= hi + step for every line
    S = [(sigma, sigma + 2 * a - 2), (sigma + 2 * a + 2 * eps, tau - 4 * c),
         (tau - 4 * c + 2, tau - 2 * c), (tau - 2 * c + 2, tau)]
    V = [(2 * sigma, 2 * sigma + 4 * a - 4), (x0, x1 - 4), (x1, x1 + 4), (x1 + 8, 2 * tau - 4 * c),
         (2 * tau - 4 * c + 4, 2 * tau)]
    B = [(tau + 2, tau + 2 * c), (xi, xi + 4 * F - 2), (xi + 4 * F, x0 - 3), (x0 - 1, x1 - 3),
         (x1 - 1, x1 + 17), (x1 + 19, 3 * sigma + 2 * a - 4), (3 * sigma + 2 * a - 2, hole - 2),
         (hole + 2, 3 * sigma + 4 * a - 2), (3 * sigma + 4 * a, N - 1)]
    need(all(lo <= hi + 2 for lo, hi in S), "S chain")
    need(all(lo <= hi + 4 for lo, hi in V), "V chain")
    need(all(lo <= hi + 2 for lo, hi in B), "B chain")
    # exact count of exponents: |E0| = 2|S| + |B|
    nS = (tau - sigma) // 2 + 1
    nB = (N - 1 - tau) // 2
    need(2 * nS + nB == n + eps - zeta, "count E0")
    # bases: cells of columns >= 3 (all L_k) + column 1 = N - |E0|
    need(sum(v * L for L, v in P["K"].items()) + L1 == N - (n + eps - zeta), "count bases")
    # square gadget
    if eps:
        need(p % 2 == 1 and p >= 73 and 8 * p <= N and N < 4 * p * p and p * p <= N, "root basic")
        need(81 * N + 2048 <= 128 * p * p <= 87 * N, "root window")
        need(xi + 4 * F <= p * p <= x0 - 3, "p^2 in M'")
        need(128 * (xi + 4 * F) < 81 * N + 1280 and 128 * (x0 - 3) > 88 * N - 1920, "root bounds")
        need((N // p).bit_length() >= 4, "L_p >= 4")
    # runs
    odd_runs = [(sigma + 2 * a + 2 * eps, tau - 4 * c), (tau - 2 * c + 2, tau),
                (3 * sigma + 4 * a, N - 1), (x1 + 19, 3 * sigma + 2 * a - 4)]
    if eps:
        odd_runs += [(xi + 4 * F, p * p - 2), (p * p + 2, x0 - 3)]
    else:
        odd_runs += [(xi + 4 * F, x0 - 3)]
    W = (x1 + 8, 2 * tau - 4 * c)
    junk = 1 + zeta                         # hole and the exponent 1
    quads8 = quads16 = 0
    spare2 = 0
    spare4 = 0
    for lo, hi in odd_runs:
        ell = (hi - lo) // 2 + 1
        quads8 += ell // 4
        spare2 += 1 if ell % 4 >= 2 else 0
        junk += ell % 2
    ellW = (W[1] - W[0]) // 4 + 1
    quads16 = ellW // 4
    spare4 = 1 if ellW % 4 >= 2 else 0
    junk += ellW % 2
    loose = spare2 // 2 + spare4 // 2
    junk += 2 * (spare2 % 2) + 2 * (spare4 % 2)
    Qs = 3 + loose + quads8 + quads16
    C1 = L1 - zeta
    need(junk <= 12, "J <= 12")
    need(C1 >= 13, "C1 >= 13")
    need(4 * (Qs - P["Qd"]) == C1 - junk, "count lemma")
    surplus = (C1 - junk) // 4
    # odd free elements and the (K) bound
    odd_free = sum((hi - lo) // 2 + 1 for lo, hi in odd_runs)
    nSB = nS + nB
    need(odd_free == nSB - (2 * m + 2 * F + 4 * H + 11 + 2 * eps), "odd free count")
    need(8 * nSB >= 3 * N - 4, "|S|+|B| >= 3N/8 - 1/2")
    K8 = quads8 - surplus
    need(8 * K8 + 8 >= 4 * c, "K")
    need(512 * quads8 > 17 * N - 512 * 13, "K > 17N/512 - 13")
    need(256 * odd_free > 34 * N - 256 * 31.5, "O > 17N/128 - 31.5")
    # size bounds
    need(512 * L1 <= N, "512 L1 <= N")
    need(64 * a > 3 * N - 192, "a > 3N/64 - 3")
    need(512 * 4 * c * (c - 1) >= N * N, "4c(c-1) >= N^2/512")
    need(15 * 512 <= N, "15N <= N^2/512")
    # switched C-triple size odd
    need((3 * tau - 8 * c + 6) % 2 == 1 and 3 * tau - 8 * c + 6 <= 2 * N, "switch")
    return bad, dict(m=m, F=F, H=H, a=a, c=c, junk=junk, surplus=surplus, K8=K8, Qs=Qs)


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    nbad = 0
    maxjunk = 0
    for n in range(lo, hi + 1):
        bad, info = check(n)
        maxjunk = max(maxjunk, info["junk"])
        if bad:
            nbad += 1
            if nbad <= 20:
                print(n, n % 4, bad, info)
    print(f"params.py {lo}..{hi}: {nbad} values of n with a failed check; max |J| = {maxjunk}")
