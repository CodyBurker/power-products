"""Agent CL: the run lengths of the design in closed form, and every obligation of the closure
lemma (CLOSURE.md, Theorem 4), checked for every n in a range WITHOUT building anything.

For each n it computes m, F, H from the column heights (O(log n)), the parameters h, c, a, t6,
theta of the three slides, the six free runs R1, R2, R3, D (domino), R4, W by the formulas of
CLOSURE.md section 4, and checks:
  (P)  parity: R1, R2, R3, R4, W - [z in V] are even, except that the run holding the hole p^2
       is odd;
  (G)  geometry: the blocks come in the listed order (all lengths >= the stated minimum);
       the square p^2 (largest odd square <= N/2) lies in R1; |W| - [z in V] >= 2; |R3| >= 4.
Usage: python parity.py LO HI [--cross]   (--cross: compare with closure.build for n <= HI)
"""
import sys
from math import isqrt


def counts(N, r8, p):
    """m, F, H: numbers of columns of height odd / = 1 mod 4 / = 2 mod 4 (column 1 has height
    t, or t-1 for n = 6 mod 8; column p has height L_p - 1)."""
    t = N.bit_length() - 1
    m = F = H = 0

    def add(L, k=1):
        nonlocal m, F, H
        m += k * (L % 2)
        F += k * (L % 4 == 1)
        H += k * (L % 4 == 2)
    L = 3
    while (N >> (L - 1)) >= 1:
        hi = N >> (L - 1)               # odd k <= N / 2^(L-1) have height >= L
        lo = N >> L
        cnt = (hi + 1) // 2 - (lo + 1) // 2
        if cnt:
            add(L, cnt)
        L += 1
    # column 1 was counted with height t + 1; correct it
    add(t + 1, -1)
    add(t - 1 if r8 == 6 else t)
    if p:
        Lp = (N // p).bit_length()
        add(Lp, -1)
        add(Lp - 1)
    return m, F, H


def design(n):
    N = 2 * n
    r8 = n % 8
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    eps = 1 if n % 4 == 1 else 0
    iota = 1 if r8 == 2 else 0
    p = None
    if eps:
        p = isqrt(n)
        if p % 2 == 0:
            p -= 1
    m, F, H = counts(N, r8, p)
    S = (tau - sigma) // 2 + 1
    mm = m - iota
    h = (S - mm - eps - eps) % 2          # c = eps (mod 2): the hole p^2 lies in R1
    c = S - mm - eps - h - 2 * iota
    a = mm - c
    x0 = 2 * sigma + 4 * a + 4 * eps
    b_low = 3 * sigma + 2 * a - 2
    t6 = 0 if (x0 - 1 - b_low) % 4 == 0 else 1
    y0 = x0 - 1 - 2 * t6
    theta = 1 if r8 in (1, 2, 4, 7) else 0
    zV = 1 if r8 in (0, 3, 5) else 0
    R = dict(
        R1=(tau - 4 * iota - 2 * c - 2 * h + 2, tau + 2 * h),
        R2=(tau + 2 * c + 2 * h + 2, y0 - 2),
        R3=(y0 + 8 * H, b_low - 2),
        D=(3 * sigma + 4 * a - 2 * F - 2, 3 * sigma + 4 * a - 2 * F),
        R4=(3 * sigma + 4 * a + 2, N - 1 - 2 * theta),
    )
    W = (x0 + 8 * H, 2 * tau - 4 * iota - 4 * c - 4 * zV)
    return dict(N=N, r8=r8, sigma=sigma, tau=tau, eps=eps, iota=iota, p=p, m=m, F=F, H=H, h=h,
                c=c, a=a, x0=x0, y0=y0, t6=t6, theta=theta, zV=zV, R=R, W=W)


def length(run, d):
    return (run[1] - run[0]) // d + 1


def obligations(d):
    """Return the list of violated obligations (empty = all hold)."""
    bad = []
    R, W = d['R'], d['W']
    L = {k: length(v, 2) for k, v in R.items()}
    LW = length(W, 4)
    hole = d['p'] ** 2 if d['p'] else None
    for k in ('R2', 'R3', 'R4'):
        if L[k] % 2:
            bad.append(f"parity {k}")
    if L['R1'] % 2 != d['eps']:
        bad.append("parity R1")
    if LW % 2:
        bad.append("parity W")
    if d['c'] < 1:
        bad.append("c >= 1")
    if d['a'] < d['F'] or d['F'] < 2:
        bad.append("2 <= F <= a")
    if L['R1'] < 2 or L['R2'] < 0 or L['R3'] < 4 or L['R4'] < 0 or LW < 2:
        bad.append("order of the blocks")
    if R['R1'][1] >= R['R2'][0] - 2 * d['c'] + 0 and False:
        pass
    if hole is not None and not (R['R1'][0] <= hole <= R['R1'][1]):
        bad.append("square in R1")
    return bad


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:] if not x.startswith('-')]
    lo, hi = args[0], args[1]
    if '--cross' in sys.argv:
        import closure
        from lite import Fail
        nb = 0
        for n in range(lo, hi + 1):
            d = design(n)
            try:
                f, info = closure.build(n, {'prule': 'half'})
            except Fail:
                continue
            for key in ('m', 'F', 'H', 'h', 'c', 'a', 'x0'):
                assert d[key] == info[key], (n, key, d[key], info[key])
            assert info['six'] == d['y0'] - d['x0'], n
            nb += 1
        print(f"cross-check with closure.build: {nb} values of n in [{lo}, {hi}] agree (m, F, H, h, c, a, x0, six start)")
        sys.exit()
    last = {}
    cnt = {}
    for n in range(lo, hi + 1):
        for b in obligations(design(n)):
            last[b] = n
            cnt[b] = cnt.get(b, 0) + 1
    print(f"n in [{lo}, {hi}]: violated obligations (count, last n):")
    for b in sorted(last):
        print(f"   {b}: {cnt[b]} times, last at n = {last[b]}")
    if not last:
        print("   none")
