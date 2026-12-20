#!/usr/bin/env python3
"""Agent RV, task D: exact margins of every inequality the slide design needs, by closed
formulas (no construction), for every even N in a range; and the PAPER lower bounds derived
by RV from Lemma C3 (see REVIEW.md §D), with the smallest N from which each paper bound
proves its inequality.

usage: rv_threshold.py NMIN NMAX [--check-against-build]
"""
import sys, math

def counts(n):
    N = 2 * n
    r8 = n % 8
    eps = 1 if n % 4 == 1 else 0
    t = N.bit_length() - 1
    cnt = {}
    for L in range(3, t + 2):
        hi, lo = N >> (L - 1), N >> L
        cnt[L] = (hi + 1) // 2 - (lo + 1) // 2
    def bump(L, d):
        cnt[L] = cnt.get(L, 0) + d
    # column 1: natural height t+1 -> t (or t-1 for n ≡ 6 mod 8)
    bump(t + 1, -1)
    bump(t - 1 if r8 == 6 else t, +1)
    p = None
    if eps:
        p = math.isqrt(N // 2)
        if p % 2 == 0:
            p -= 1
        Lp = (N // p).bit_length()
        bump(Lp, -1); bump(Lp - 1, +1)
    m = sum(v for L, v in cnt.items() if L % 2 == 1)
    F = sum(v for L, v in cnt.items() if L % 4 == 1)
    H = sum(v for L, v in cnt.items() if L % 4 == 2)
    return m, F, H, p, t

def quantities(n):
    N = 2 * n
    r8 = n % 8
    eps = 1 if n % 4 == 1 else 0
    iota = 1 if r8 == 2 else 0
    m, F, H, p, t = counts(n)
    sigma = N // 4 + 1
    sigma += (sigma % 2 == 0)
    tau = N // 2 if (N // 2) % 2 else N // 2 - 1
    S = (tau - sigma) // 2 + 1
    mp = m - iota
    h = 0 if (S - mp - eps - 2 * iota - eps) % 2 == 0 else 1
    c = S - mp - eps - h - 2 * iota
    a = mp - c
    x0 = 2 * sigma + 4 * a + 4 * eps
    bl = 3 * sigma + 2 * a - 2
    y0 = x0 - 1 if (x0 - 1 - bl) % 4 == 0 else x0 - 3
    tt = (x0 - 1 - y0) // 2
    theta = 1 if r8 in (1, 2, 4, 7) else 0
    zV = 1 if r8 in (0, 3, 5) else 0
    R1 = c + 2 * h + 2 * iota
    R2 = sigma + 2 * a + 2 * eps - (tau + 3) // 2 - c - h - tt
    R3 = (sigma - 1) // 2 - a - 2 * eps - 4 * H + tt
    R4 = (N - 3 * sigma - 1) // 2 - 2 * a - theta
    W = c + h + iota - 2 * H
    q = dict(N=N, n=n, r8=r8, eps=eps, iota=iota, m=m, F=F, H=H, p=p, t=t, sigma=sigma, tau=tau,
             S=S, h=h, c=c, a=a, tt=tt, theta=theta, zV=zV, R1=R1, R2=R2, R3=R3, R4=R4, W=W)
    # --- the obligations, as margins (>= 0 means satisfied)
    ob = {}
    ob['c>=1'] = c - 1
    ob['a-F>=1'] = a - F - 1
    ob['F>=2'] = F - 2
    ob['R2>=0'] = R2
    ob['R3>=4'] = R3 - 4
    ob['R4>=0'] = R4
    ob['W-z>=2'] = W - zV - 2
    hole = 0
    if eps:
        p2 = p * p
        lo = tau - 2 * c - 2 * h + 2
        ob['sq: p2>=R1lo'] = (p2 - lo) // 2
        ob['sq: p2<=R1hi'] = (tau + 2 * h - p2) // 2
        below = (p2 - lo) // 2
        hole = 1 if below % 2 == 1 else 0
        ob['col p height>=3'] = (N // p).bit_length() - 1 - 3
    # free O-dominoes per run (after z, p^2, hole pair), window, re-cuts
    if eps:
        below = (p * p - (tau - 2 * c - 2 * h + 2)) // 2
        above = R1 - 1 - below
        r1pieces = [below - hole, above - hole]
    else:
        r1pieces = [R1]
    Oruns = r1pieces + [R2, R3, 2, R4]
    dom = [x // 2 for x in Oruns]
    o = sum(dom)
    v = (W - zV) // 2
    window = o % 2
    v -= window
    k = (F - v - hole) // 2 if F > v + hole else 0
    blocks = sum(d // 2 for d in dom) - 2 * window
    ob['recut blocks'] = blocks - k
    # coin lower bound: within-run consecutive pairs, minus window disruption, minus re-cuts
    Klb = sum(max(0, (d - 1) // 2) for d in dom) - 2 - k
    kappa = 4 * (c + h + iota)
    ob['K>=2'] = Klb - 2
    ob['kappa<=10K'] = 10 * Klb - kappa
    ob['c*kappa>=2N'] = c * kappa - 2 * N
    q.update(hole=hole, window=window, recut=k, Klb=Klb, kappa=kappa)
    return q, ob

def lam(N):
    return 0.5 * math.log2(N) + 3

def paper_bounds(N, worst=True):
    """RV's PAPER lower bounds (REVIEW.md §D), worst case over the class bits."""
    l = lam(N)
    b = {}
    b['c>=1'] = N / 24 - l - 2.5 - 1
    b['a-F>=1'] = N / 40 - 3 * l - 0.5 - 1
    b['F>=2'] = N / 60 - l - 2
    b['R2>=0'] = N / 24 - 5 * l - 4
    b['R3>=4'] = N / 20 - 6 * l - 5 - 4
    b['R4>=0'] = N / 24 - 4 * l - 9.5
    b['W-z>=2'] = N / 40 - 3 * l - 1.5 - 1 - 2
    # square: p^2 >= N/2 - 4 sqrt(N/2) + 4 ; R1lo <= N/2 - 2c + 2 ; c >= N/24 - l - 2.5
    b['sq: p2>=R1lo'] = ((N / 2 - 4 * math.sqrt(N / 2) + 4) - (N / 2 - 2 * (N / 24 - l - 2.5) + 2)) / 2
    Rsum = (N / 24 - l - 2.5) + (N / 24 - 5 * l - 4) + (N / 20 - 6 * l - 5) + (N / 24 - 4 * l - 9.5)
    kup = (N / 240 + 2.5 * l + 2.25) / 2
    b['recut blocks'] = (Rsum - 1) / 4 - 3 - 2 - kup
    Klb = (Rsum - 1) / 4 - 8 - kup
    b['K>=2'] = Klb - 2
    kappa_up = 4 * (N / 24 + l + 0.5 + 2)
    b['kappa<=10K'] = 10 * Klb - kappa_up
    b['c*kappa>=2N'] = (N / 24 - l - 2.5) * 4 * (N / 24 - l - 2.5) - 2 * N
    return b

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    worst = {}
    paper_first_ok = {}
    for N in range(lo + lo % 2, hi + 1, 2):
        n = N // 2
        q, ob = quantities(n)
        for k, v in ob.items():
            if k not in worst or v < worst[k][0]:
                worst[k] = (v, n)
        pb = paper_bounds(N)
        for k, v in pb.items():
            if v < 0:
                paper_first_ok[k] = N + 2      # last failure + 2
            # sanity: paper bound must not exceed the exact margin
            if k in ob and v > ob[k] + 1e-9:
                print("PAPER BOUND EXCEEDS EXACT", k, n, v, ob[k])
    print(f"# exact worst margins over even N in [{lo}, {hi}]")
    for k, (v, n) in worst.items():
        print(f"{k:16s} min margin {v:8d} at n={n} (n mod 8 = {n % 8})")
    print("# RV paper bounds: smallest N from which the bound is >= 0 throughout the range")
    for k in paper_bounds(lo):
        print(f"{k:16s} paper bound holds for N >= {paper_first_ok.get(k, lo)}")
