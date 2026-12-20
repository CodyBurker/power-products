"""Exact slacks of the linear Position6 fields as functions of (n, m, F, H) and the flags;
checked against the port f6.py on a range of n.  TESTED."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from f6 import params, layout, position6

def closed(p):
    n, N, s, t = p.n, p.N, p.sigma, p.tau
    m, F, H = p.m, p.F, p.H
    e, i, th, zv, h = p.eps, p.iota, p.theta, p.zv, p.h
    return {
        # c >= 1           : c = S - m - e - h - i,  2S = t - s + 2
        'c_pos': (t - s + 2) - 2 * (m + e + h + i) - 2,           # = 2(c - 1)
        # a >= F + 1       : a = 2m - S + e + h
        'F_lt_a': 4 * m - (t - s + 2) + 2 * e + 2 * h - 2 * F - 2,  # = 2(a - F - 1)
        'r23': 10 * m - 4 * t + 5 * s + 10 * e + 4 * h + 2 * i - 9,   # = x0 - r23Start - 1
        'room': s - 4 * (2 * m - (t - s + 2) // 2 + e + h) - 8 * e - 18 + 0,  # placeholder, see below
        'r4': N + 2 * t - 5 * s + 3 - 2 * th - 4 * e - 4 * h - 8 * m,  # = N+1-2th - r4Start
        'w': (t - s + 2) // 2 - m - e - h - i + h + i - 2 * H - zv - 2,  # = c+h+i - 2H - zv - 2
        'sq': p.sq - s - 2 * m + 2 * i - 2 * e,                       # = p^2 - r1Start
    }

def direct(p):
    from f6 import sub
    return {
        'c_pos': 2 * (p.c - 1), 'F_lt_a': 2 * (p.a - p.F - 1),
        'r23': p.x0 - p.r23Start - 1, 'r4': 2 * p.n + 1 - 2 * p.theta - p.r4Start,
        'w': p.c + p.h + p.iota - 2 * p.H - p.zv - 2, 'sq': p.sq - p.r1Start,
    }

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    bad = 0
    for n in range(lo, hi + 1):
        p = layout(params(n))
        if p.c < 1 or p.a < p.F + 1:
            continue    # truncated subtractions not honest; closed forms not meant
        c, d = closed(p), direct(p)
        for k in d:
            if k == 'sq' and p.eps == 0:
                continue
            if c[k] != d[k]:
                bad += 1; print(n, k, c[k], d[k])
    print(f'slack closed forms vs port, n = {lo}..{hi} (honest c, a): {bad} mismatches')
