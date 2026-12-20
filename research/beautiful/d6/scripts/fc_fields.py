"""D6 round 2: the position/room fields of Agent C's FREE COLUMN rules (c6/scripts/build_fc.py
@ origin/exp/adj6-c-uniform, default options: plain square (p^2)^n = p^(2n), p = largest odd with
p^2 <= 3n/2, crumbs turned individually), written as explicit inequalities in the layout
parameters, evaluated exactly, and compared with the builder.  Discovery tool, not a proof.

Layout (derived from build_fc.build; plain = [d = -1]):
  O chain: A-run s [sigma, sigma+2a-2] | slide s' (c) | R1 = top of S (c + plain members; n is
           the square's when plain) | slide b' [tau+2, tau+2c] | R23 [tau+2c+2, bLow-2] |
           fold b (a-F) from bLow = 3 sigma + 2a - 2 | domino | fives' b+4 (F) up to 3 sigma+4a |
           R4 [3 sigma + 4a + 2, N - 1]
  V chain: A-run v [2 sigma, 2 sigma + 4a - 4] | W (c + plain members) | slide v' (c) | 2n (plain)
"""
import sys, os
from math import isqrt
sys.path.insert(0, os.path.dirname(__file__))


def oddpart(x):
    while x % 2 == 0:
        x //= 2
    return x


def params(n):
    N = 2 * n
    odd = lambda x: (x + 1) // 2                     # number of odd numbers <= x
    exps, j = 0, 0
    while N >> j > N // 4:
        exps += odd(N >> j) - odd(N // 4)
        j += 1
    d = (N - exps) - n
    P = dict(n=n, N=N, d=d, t=N.bit_length() - 1)
    pl = 1 if d == -1 else 0
    p = None
    if pl:
        p = isqrt(N * 3 // 4)
        if p % 2 == 0:
            p -= 1
    m = F = H = 0
    minL = 99
    for k in range(3, N // 4 + 1, 2):
        L = (N // k).bit_length()          # height
        if pl and k == p:
            L -= 1
        minL = min(minL, L)
        m += L % 2; F += (L % 4 == 1); H += (L % 4 == 2)
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    S = (tau - sigma) // 2 + 1
    c = S - m - 2 * pl
    a = m - c
    P.update(pl=pl, p=p, m=m, F=F, H=H, sigma=sigma, tau=tau, S=S, c=c, a=a, minL=minL,
             bLow=3 * sigma + 2 * a - 2)
    return P


def fields(P):
    """exact slacks (>= 0 means the field holds), in the order used for classification"""
    n, N, s, t, a, c, F, H, pl = P['n'], P['N'], P['sigma'], P['tau'], P['a'], P['c'], P['F'], P['H'], P['pl']
    bLow = P['bLow']
    out = [
        ('cols', P['minL'] - 3 if P['minL'] < 99 else -1),     # every column k >= 3 has >= 3 cells
        ('c_pos', c - 1),                                      # slide run non-empty
        ('a_F', a - F - 1),                                    # a fold triple besides the fives
        ('r23', bLow - (t + 2 * c + 2)),                       # R23 >= 0 (in steps of 1)
        ('r4', (N - 1) - (3 * s + 4 * a)),                     # fives' b+4 below N
        ('w6', (c + pl) // 2 - H),                             # V-dominoes of W for the sixes
    ]
    R23lo, R23hi = t + 2 * c + 2, bLow - 2              # the run R23 (odd members)
    top = (R23lo, R23hi)
    if pl:
        q = P['p'] ** 2
        taken = [(s, s + 2 * a - 2), (t - 4 * pl - 4 * c + 2, t - 4 * pl - 2 * c), (t + 2, t + 2 * c),
                 (bLow, 3 * s + 4 * a - 4 - 2 * F), (3 * s + 4 * a - 2 * F + 2, 3 * s + 4 * a), (n, n)]
        out.append(('sq_free', -1 if any(lo <= q <= hi for lo, hi in taken) or 4 * q <= N else 0))
        if R23lo <= q <= R23hi:                           # the square splits R23
            top = (q + 2, R23hi) if q + 2 <= R23hi else (R23lo, q - 2)
    L = (top[1] - top[0]) // 2 + 1 if top[1] >= top[0] else 0
    out.append(('six', (L - L % 2) - 4 * H if H else 0))  # the sixes' O-blocks, from the top of R23
    if pl:                                                # the transparent sufficient window
        out.append(('sqwin', min(q - (n + 2 * c) - 1, (3 * s + 2 * a - 8 * H - 8) - q - 1)))
    return out


def builder(n):
    from build_fc import build, verify
    from build_c import Fail
    try:
        lhs, rhs, info = build(n)
        if not verify(n, lhs, rhs):
            return False, 'CHECK FAILED', None
        return True, '', info
    except Fail as ex:
        return False, str(ex), None


if __name__ == '__main__':
    mode, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    if mode == 'classify':
        print('n,n4,builder_ok,first_field,failing_fields,builder_reason,crumbs')
        for n in range(lo, hi + 1):
            P = params(n)
            fl = [k for k, v in fields(P) if v < 0 and k != 'sqwin']
            ok, why, info = builder(n)
            if not fl and not ok:
                fl = ['bank' if why.startswith('bank') else 'OTHER']
            if any(k == 'sqwin' and v < 0 for k, v in fields(P)):
                fl.append('(sqwin)')
            r = len(info['left']) if info else ''
            print(f"{n},{n % 4},{int(ok)},{fl[0] if fl else '-'},{'|'.join(fl)},{why.replace(',', ';')},{r}", flush=True)
    elif mode == 'last':      # fields only (fast), last failure of each
        last = {}
        for n in range(lo, hi + 1):
            for k, v in fields(params(n)):
                if v < 0:
                    last[k] = n
        print(f'fields, n = {lo}..{hi}: last failure', last)
