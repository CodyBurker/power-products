"""Room of the fine weight v - 1, v, v + 1, v + 3 (v = bottom of W = 2 sigma + 4a) in FREE COLUMN.

Checks, from closed counts (no layout), for every n in [LO, HI]:
    tau + 2c + 2 <= v - 1          (above the slide's b';  d = -1: tau = n)
    v + 3 <= 3 sigma + 2a - 8H - 12  (below the O-blocks of the sixes)
    d = -1:  v + 3 < p^2           (below the square)
    |column 1| >= 4 + 9            (room for the fine weight and at most 9 leftovers... reported apart)
Parameters cross-checked against build_fc.build(n, fine=True) with --cross.  Usage: fine_room.py LO HI
"""
import sys
from math import isqrt


def params(n):
    N = 2 * n
    d = [0, -1, 1, 0][n % 4]
    cnt = {}
    L = 3
    while N >> (L - 1) >= 3:
        lo, hi = max(N >> L, 2), N >> (L - 1)
        cnt[L] = (hi + 1) // 2 - (lo + 1) // 2
        L += 1
    p = None
    if d == -1:
        p = isqrt(3 * N // 4)
        if p % 2 == 0:
            p -= 1
        Lp = (N // p).bit_length()
        cnt[Lp] -= 1
        cnt[Lp - 1] = cnt.get(Lp - 1, 0) + 1
    m = sum(v for k, v in cnt.items() if k % 2 == 1)
    F = sum(v for k, v in cnt.items() if k % 4 == 1)
    H = sum(v for k, v in cnt.items() if k % 4 == 2)
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    S = (tau - sigma) // 2 + 1
    c = S - m - (2 if d == -1 else 0)
    a = m - c
    return dict(d=d, p=p, m=m, F=F, H=H, sigma=sigma, tau=tau, c=c, a=a)


def room(n):
    q = params(n)
    v = 2 * q['sigma'] + 4 * q['a']
    r = [v - 1 - (q['tau'] + 2 * q['c'] + 2), 3 * q['sigma'] + 2 * q['a'] - 8 * q['H'] - 12 - (v + 3)]
    if q['d'] == -1:
        r.append(q['p'] ** 2 - (v + 3) - 1)
    return r, q


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    if "--cross" in sys.argv:
        import build_fc as B
        bad = cnt = 0
        for n in range(lo, hi + 1):
            q = params(n)
            try:
                info = B.build(n, fine=True)[2]
            except B.Fail:
                continue
            cnt += 1
            if any(info[k] != q[k] for k in ('d', 'm', 'F', 'H', 'c', 'a', 'p')) or info['fine'][1] != 2 * q['sigma'] + 4 * q['a']:
                bad += 1
        print(f"cross-check against build_fc.build(fine=True), n in [{lo}, {hi}]: {cnt} values, {bad} mismatches")
        sys.exit()
    fails, least = [], None
    for n in range(lo, hi + 1):
        r, q = room(n)
        if min(r) < 0:
            fails.append(n)
        else:
            x = (min(r) / n, n)
            least = min(least, x) if least else x
    print(f"n in [{lo}, {hi}]: the fine weight's room fails for {len(fails)} values, last {fails[-1] if fails else None}; "
          f"least room / n among the others: {least}")
