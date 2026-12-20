"""Room of the plain square (p^2)^n = p^(2n) in FREE COLUMN, n = 1 (mod 4).

Computes the layout parameters of build_fc.py (m, F, H, c, a) from closed counts (no layout) and
checks   n + 2c  <  p^2  <  3 sigma + 2a - 2 - 8H - 6   for p = largest odd with p^2 <= 3n/2
(p^2 above the slide's b', below the fold's b and below the O-blocks of the sixes).
Cross-checked against build_fc.build on a range.  Usage: square_room.py LO HI
"""
import sys
from math import isqrt


def params(n):
    N = 2 * n
    p = isqrt(3 * N // 4)
    if p % 2 == 0:
        p -= 1
    cnt = {}
    L = 3
    while N >> (L - 1) >= 3:                     # odd k in (N / 2^L, N / 2^(L-1)], k >= 3
        lo, hi = max(N >> L, 2), N >> (L - 1)
        cnt[L] = (hi + 1) // 2 - (lo + 1) // 2
        L += 1
    Lp = (N // p).bit_length()                   # height of column p
    cnt[Lp] -= 1
    cnt[Lp - 1] = cnt.get(Lp - 1, 0) + 1
    m = sum(v for k, v in cnt.items() if k % 2 == 1)
    F = sum(v for k, v in cnt.items() if k % 4 == 1)
    H = sum(v for k, v in cnt.items() if k % 4 == 2)
    sigma = N // 4 + 1 + (N // 4) % 2
    S = (n - sigma) // 2 + 1
    c = S - m - 2
    a = m - c
    return dict(p=p, m=m, F=F, H=H, sigma=sigma, c=c, a=a)


def room(n):
    q = params(n)
    lo = n + 2 * q['c']
    hi = 3 * q['sigma'] + 2 * q['a'] - 2 - 8 * q['H'] - 6
    return q['p'] ** 2 - lo, hi - q['p'] ** 2, q


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    if "--cross" in sys.argv:
        import build_fc as B
        bad = 0
        for n in range(lo + (1 - lo) % 4, hi + 1, 4):
            q = params(n)
            try:
                info = B.build(n)[2]
            except B.Fail:
                continue
            for k in ('m', 'F', 'H', 'c', 'a', 'p'):
                if info[k] != q[k]:
                    bad += 1
        print(f"cross-check of the parameters against build_fc.build, n = 1 (mod 4) in [{lo}, {hi}]: {bad} mismatches")
        sys.exit()
    fails, mlo, mhi = [], None, None
    for n in range(lo + (1 - lo) % 4, hi + 1, 4):
        x, y, q = room(n)
        if x <= 0 or y <= 0:
            fails.append(n)
        else:
            mlo = min(mlo, (x / n, n)) if mlo else (x / n, n)
            mhi = min(mhi, (y / n, n)) if mhi else (y / n, n)
    print(f"n = 1 (mod 4) in [{lo}, {hi}]: room fails for {len(fails)} values, last {fails[-1] if fails else None}: {fails[:40]}")
    print(f"least room below / n: {mlo}; least room above / n: {mhi}")
