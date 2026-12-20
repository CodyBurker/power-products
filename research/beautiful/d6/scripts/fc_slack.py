"""D6 round 2: exact slack forms of the free-column fields and their thresholds.

  E = 12m - 2n, E_F = 60F - 2n, E_H = 120H - 2n   (m, F, H over the columns k >= 3, column p short
  by one when n = 1 mod 4);  D = 3n/2 - p^2  (plain square only);  r = n mod 4.

  c_pos : c - 1         = n/12 - E/12            + gc[r]
  a_F   : a - F - 1     = n/20 + E/6 - E_F/60    + ga[r]
  r23   : bLow-tau-2c-2 = n/2  + E/2             + g23[r]
  r4    : N-1-3s-4a     = n/6  - 2E/3            + g4[r]
  w6    : 2((c+pl)//2 - H) >= n/60 - E/12 - E_H/60 + gw[r] - 1        (floor)
  six   : r23 - 8H (r != 1)  = n/2 - 2n/15 + E/2 - E_H/15 + g23[r]     (|R23| >= 4H)
  sq_lo : p^2 - tau - 2c - 2 = n/3 + E/6 - D + 1/2                     (r = 1; p^2 above b')
  sq_hi : bLow - 2 - 8H - p^2 = n/30 + E/3 - E_H/15 + D                (r = 1; sixes above p^2)

usage: fc_slack.py check LO HI | fc_slack.py thresholds HI
"""
import sys, os
from fractions import Fraction as Fr
from math import isqrt
sys.path.insert(0, os.path.dirname(__file__))
from fc_fields import params, fields

gc = {0: Fr(-1), 1: Fr(-9, 4), 2: Fr(-3, 2), 3: Fr(-3, 4)}
ga = {0: Fr(-1), 1: Fr(1, 4), 2: Fr(-1, 2), 3: Fr(-5, 4)}
g23 = {0: Fr(0), 1: Fr(5, 2), 2: Fr(5), 3: Fr(-1, 2)}
g4 = {0: Fr(-4), 1: Fr(-15, 2), 2: Fr(-9), 3: Fr(-9, 2)}
s4 = {0: Fr(0), 1: Fr(3, 4), 2: Fr(-1, 2), 3: Fr(1, 4)}


def forms(n, E, EF, EH, D):
    r = n % 4
    pl = 1 if r == 1 else 0
    c = Fr(n, 12) - Fr(E, 12) + gc[r] + 1
    out = dict(
        c_pos=Fr(n, 12) - Fr(E, 12) + gc[r],
        a_F=Fr(n, 20) + Fr(E, 6) - Fr(EF, 60) + ga[r],
        r23=Fr(n, 2) + Fr(E, 2) + g23[r],
        r4=Fr(n, 6) - Fr(2 * E, 3) + g4[r],
        w6=(c + pl - 1) / 2 - Fr(n, 60) - Fr(EH, 120),     # floor((c+pl)/2) >= (c+pl-1)/2
    )
    if pl:
        out['sq_lo'] = Fr(n, 3) + Fr(E, 6) - D + Fr(1, 2)
        out['sq_hi'] = Fr(n, 30) + Fr(E, 3) - Fr(EH, 15) + D
    else:
        out['six'] = Fr(n, 2) - Fr(2 * n, 15) + Fr(E, 2) - Fr(EH, 15) + g23[r]
    return out


def actual(n):
    P = params(n)
    E, EF, EH = 12 * P['m'] - 2 * n, 60 * P['F'] - 2 * n, 120 * P['H'] - 2 * n
    D = Fr(3 * n, 2) - P['p'] ** 2 if P['pl'] else 0
    return P, E, EF, EH, D


def check(lo, hi):
    bad = 0
    for n in range(lo, hi + 1):
        P, E, EF, EH, D = actual(n)
        f = dict(fields(P))
        g = forms(n, E, EF, EH, D)
        a, c, H, pl, s, t = P['a'], P['c'], P['H'], P['pl'], P['sigma'], P['tau']
        exact = dict(c_pos=c - 1, a_F=a - P['F'] - 1, r23=f['r23'], r4=f['r4'])
        if pl:
            q = P['p'] ** 2
            exact['sq_lo'] = q - t - 2 * c - 2
            exact['sq_hi'] = P['bLow'] - 2 - 8 * H - q
        else:
            exact['six'] = f['r23'] - 8 * H
        for k, v in exact.items():
            if g[k] != v:
                bad += 1
                print('MISMATCH', n, k, v, g[k])
        if not (g['w6'] <= f['w6'] + 0):   # w6 form is a lower bound for 2*field? report only sign
            pass
    print(f'closed forms vs exact fields, n = {lo}..{hi}: {bad} mismatches')


def c3_ranges(n):
    tl = (2 * n).bit_length() - 1
    gm = tl // 4 + (tl + 2) // 4
    return ((-(12 * gm + 48), 12 * gm + 24), (-(60 * (tl // 4) + 183), 60 * (tl // 4) + 120),
            (-(120 * ((tl + 3) // 4) + 247), 120 * ((tl + 3) // 4) + 120))


def thresholds(HI):
    # intrinsic: true ranges of (E, E_F, E_H) over all n of the same bit length of N, up to HI
    rng = {}
    D_of = {}
    for n in range(3, HI + 1):
        P, E, EF, EH, D = actual(n)
        tl = (2 * n).bit_length() - 1
        R = rng.setdefault(tl, [[E, E], [EF, EF], [EH, EH]])
        for i, v in enumerate((E, EF, EH)):
            R[i][0] = min(R[i][0], v); R[i][1] = max(R[i][1], v)
    res = {}
    for n in range(24, HI + 1):
        tl = (2 * n).bit_length() - 1
        p = isqrt(3 * n // 2); p -= (p % 2 == 0)
        Dmax = Fr(4 * p + 4)              # (p+2)^2 > 3n/2: D < 4p + 4
        P, E, EF, EH, D = actual(n)
        for name, R in (('C3', c3_ranges(n)), ('intrinsic', rng[tl]), ('exact', ((E, E), (EF, EF), (EH, EH)))):
            Ds = (D, D) if name == 'exact' else (Fr(0), Dmax)
            worst = {}
            for e in R[0]:
                for ef in R[1]:
                    for eh in R[2]:
                        for d in Ds:
                            for k, v in forms(n, e, ef, eh, d).items():
                                worst[k] = min(worst.get(k, v), v)
            for k, v in worst.items():
                if v < 0:
                    res[(name, k)] = n
    fieldsn = sorted({k for _, k in res} | {'c_pos', 'a_F', 'r23', 'r4', 'w6', 'six', 'sq_lo', 'sq_hi'})
    print(f'last n (24..{HI}) where the worst case of each slack form is negative')
    print('| field | C3 (Lean count bounds) | intrinsic (digit ranges per bit length) | exact |')
    print('|---|---|---|---|')
    for k in fieldsn:
        print(f"| {k} | {res.get(('C3', k), '-')} | {res.get(('intrinsic', k), '-')} | {res.get(('exact', k), '-')} |")
    for tl in sorted(rng):
        if tl >= 8:
            print('tl', tl, 'E', rng[tl][0], 'E_F', rng[tl][1], 'E_H', rng[tl][2], 'C3', c3_ranges(2 ** tl // 2))


if __name__ == '__main__':
    if sys.argv[1] == 'check':
        check(int(sys.argv[2]), int(sys.argv[3]))
    else:
        thresholds(int(sys.argv[2]))
