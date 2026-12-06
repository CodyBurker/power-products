"""Monotone grid certificates for the M3 layout facts (research/m3_proof.md §3.4) and for (T).

Room grid (R): intervals [a, b] (integers) with
    8 * sum_{v in FIXED_TOPS} Phi(a div v) - 16 - b - 100 >= D_closed(NEED_hi(b)),
NEED_hi(b) = hi_hi_tiles(b) - ceil(b/6). Valid for every A in [a, b] because
gadgetCount is monotone, hi = 8 gadgetCount(A) - 4 coreT >= 8 gadgetCount(a) - 16, Atop <= A + 100 <= b + 100,
and D_closed, NEED_hi are monotone (checked below on the range).
T grid (T): intervals [a, b] with supply(a) >= Btw_exact(span(b)) + nsq_closed(NEED_hi(b)) + 3.
Usage: grid.py R A_start A_end | grid.py T A_start A_end
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE]
import threshold_final as tf  # noqa: E402
from layout_exact import Phi, FIXED_TOPS, tops_upto  # noqa: E402
GRID_TOPS = tops_upto(60000)   # all 112 tops <= 60000 (49 fixed + 63 T0), each certified by IsTop


def need_hi(A, opt):
    return tf.hi_bounds(A, opt)[1] - tf.cdiv(A, 6)


def room_lo(a):
    return 8 * sum(Phi(a // v) for v in GRID_TOPS) - 16


def demand_R(b, opt):
    return b + 100 + tf.ladder_closed(need_hi(b, opt))[0]


def demand_T(b, opt):
    span = b + 101 - tf.cdiv(b, 6)
    btw = sum(tf.K_exact(g, span) for g in range(1, 11)) + tf.C_EXTRA
    return btw + tf.ladder_closed(need_hi(b, opt))[1] + 3


def supply_T(a):
    return sum(Phi(a // v) - 2 for v in (6, 10, 18))


def grid(kind, lo, hi, opt):
    sup = room_lo if kind == 'R' else supply_T
    dem = (lambda b: demand_R(b, opt)) if kind == 'R' else (lambda b: demand_T(b, opt))
    pts, a = [], lo
    prev = None
    while a <= hi:
        if sup(a) < dem(a):
            return pts, a                      # fails at a single point: no certificate
        b = a
        step = 1
        while b + step <= hi and sup(a) >= dem(b + step):
            b += step
            step *= 2
        while step >= 1:
            if b + step <= hi and sup(a) >= dem(b + step):
                b += step
            step //= 2
        pts.append((a, b))
        a = b + 1
    return pts, None


if __name__ == '__main__':
    kind, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    opt = sys.argv[4] if len(sys.argv) > 4 else 'tiles'
    # monotonicity of the demands on the range (needed for the interval argument)
    d = [demand_R(b, opt) if kind == 'R' else demand_T(b, opt) for b in range(lo, hi + 1, 1 if hi - lo < 30000 else 7)]
    assert all(x <= y for x, y in zip(d, d[1:])), 'demand not monotone'
    pts, fail = grid(kind, lo, hi, opt)
    print(kind, opt, 'range', lo, hi, 'grid points:', len(pts), 'first failure:', fail)
    print('first intervals:', pts[:8])
    print('last intervals:', pts[-4:])
