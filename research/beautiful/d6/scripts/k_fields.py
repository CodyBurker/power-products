"""D6 round 2b: the room fields of Agent K's COINS + CRUMBS + CHANGE (k6/scripts/coins_fc.py @
origin/exp/adj6-k-coins, default pair rule), their exact slack forms, thresholds, and the
classification of the builder's failures.  Discovery tool, not a proof.

Parameters: N = 2n, sigma = least odd > N/4, tau = greatest odd <= n, pl = [n = 1 mod 4]
(d = -1: square (p^2)^sigma = p^(2 sigma), p the largest odd with p^2 < N, column p starts at 2p),
a0 = sigma + 2 pl, b0 = 2 a0, T, F, H = #columns k >= 3 of usable height 3, 1, 2 mod 4,
Delta = 2T + 2[T odd].
Layout: O: x [a0, a0+2T-2] | (gap of [T odd]) | y [a0+Delta, ..] | alpha beta gamma (3F) | gap of
Delta/2 members holding the sixes' 4H O-members at its top | d-run [de, de+2F-2],
de = a0 + 2 Delta + 2T + 6F | top run (split by p^2 when pl).
V: sixes [b0, b0+8H-4] | free | triples' w [2a0+Delta, +4T-4] | fives' w [.., 2a0+Delta+4T+4F-4] | top.

Fields (integer slacks, >= 0 means the field holds):
  I1  2 tau - (2 a0 + Delta + 4T + 4F - 4)
  I2  top - (a0 + 2 Delta + 2T + 8F - 2),  top = p^2 - 2 (pl) or N - 1
  I3  Delta - 8H
  K6  10 K - Delta - 20    (K = number of O-coins; change needs Delta/10 + 2 of them)
Deviations e_T = 15T - N, e_F = 60F - N, e_H = 120H - N, D = N - p^2 (pl only), dl = [T odd]:
  I1 = n/15 - 2 e_T/5 - e_F/15 + g1[n%4] - 2 dl          g1 = 0, -1, -2, 1
  I2 = 13n/30 - 2 e_T/5 - 2 e_F/15 + g2[n%4] - 4 dl (- D) g2 = 1 - sigma', pl: -5/2
  I3 = 2n/15 + 2 e_T/15 - e_H/15 + 2 dl
usage: k_fields.py classify LO HI | check LO HI | thresholds HI
"""
import sys, os
from fractions import Fraction as Fr
from math import isqrt
sys.path.insert(0, os.path.dirname(__file__))


def params(n):
    N = 2 * n
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    pl = 1 if n % 4 == 1 else 0
    p = None
    if pl:
        p = isqrt(N - 1)
        p -= (p % 2 == 0)
    T = F = H = 0
    minL = 99
    for k in range(3, N // 4 + 1, 2):
        L = (N // k).bit_length() - (1 if k == p else 0)
        minL = min(minL, L)
        T += L % 4 == 3; F += L % 4 == 1; H += L % 4 == 2
    a0 = sigma + 2 * pl
    Delta = 2 * T + 2 * (T % 2)
    de = a0 + 2 * Delta + 2 * T + 6 * F
    top = p * p - 2 if pl else N - 1
    return dict(n=n, N=N, t=N.bit_length() - 1, sigma=sigma, tau=tau, pl=pl, p=p, T=T, F=F, H=H,
                a0=a0, Delta=Delta, de=de, top=top, minL=minL)


def fields(P):
    n, N, pl, p = P['n'], P['N'], P['pl'], P['p']
    out = [('board', 0 if (N >= 8 and P['minL'] >= 3) else -1)]
    if pl:
        ok = p is not None and p >= 3 and 4 * p <= N and (N // p).bit_length() >= 4 and p * p > P['sigma']
        out.append(('square', 0 if ok else -1))
    out.append(('I1', 2 * P['tau'] - (2 * P['a0'] + P['Delta'] + 4 * P['T'] + 4 * P['F'] - 4)))
    out.append(('I2', P['top'] - (P['de'] + 2 * P['F'] - 2)))
    out.append(('I3', P['Delta'] - 8 * P['H']))
    return out


def forms(n, eT, eF, eH, dl, D):
    r = n % 4
    g1 = {0: 0, 1: -1, 2: -2, 3: 1}[r]
    sig = {0: Fr(1), 1: Fr(1, 2), 2: Fr(2), 3: Fr(3, 2)}[r]
    g2 = Fr(-5, 2) if r == 1 else 1 - sig
    return dict(I1=Fr(n, 15) - Fr(2 * eT, 5) - Fr(eF, 15) + g1 - 2 * dl,
                I2=Fr(13 * n, 30) - Fr(2 * eT, 5) - Fr(2 * eF, 15) + g2 - 4 * dl - (D if r == 1 else 0),
                I3=Fr(2 * n, 15) + Fr(2 * eT, 15) - Fr(eH, 15) + 2 * dl)


def devs(P):
    N = P['N']
    return 15 * P['T'] - N, 60 * P['F'] - N, 120 * P['H'] - N, P['T'] % 2, (N - P['p'] ** 2 if P['pl'] else 0)


def builder(n):
    from coins_fc import build
    from coins import Fail, verify
    try:
        lhs, rhs, info = build(n)
        if not verify(n, lhs, rhs):
            return False, 'CHECK FAILED', None
        return True, '', info
    except Fail as ex:
        return False, str(ex), None


def kcoins(n):
    """the number of O-coins of the builder (for the field K6)"""
    import coins_fc
    ok, why, info = builder(n)
    return info['coins'] if info else None


def c3(n):
    """Lemma C3 shape (Slide.count_adjusted) with j = 2: bounds for e_T, e_F, e_H"""
    tl = (2 * n).bit_length() - 1
    return ((-(15 * ((tl + 2) // 4) + 45), 15 * ((tl + 2) // 4) + 30),
            (-(60 * (tl // 4) + 183), 60 * (tl // 4) + 120),
            (-(120 * ((tl - 1) // 4) + 367), 120 * ((tl - 1) // 4) + 240))


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'classify':
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        print('n,n4,builder_ok,first_field,failing_fields,builder_reason,crumbs,c3_ok')
        for n in range(lo, hi + 1):
            P = params(n)
            fl = [k for k, v in fields(P) if v < 0]
            ok, why, info = builder(n)
            if not fl and not ok:
                fl = [why.split(':')[0] + (':notes' if 'notes' in why else '')]
            eT, eF, eH, dl, D = devs(P)
            B = c3(n)
            c3ok = B[0][0] <= eT <= B[0][1] and B[1][0] <= eF <= B[1][1] and B[2][0] <= eH <= B[2][1]
            print(f"{n},{n % 4},{int(ok)},{fl[0] if fl else '-'},{'|'.join(fl)},{why.replace(',', ';')},"
                  f"{info['crumbs'] if info else ''},{int(c3ok)}", flush=True)
    elif mode == 'check':
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        bad = c3bad = 0
        for n in range(lo, hi + 1):
            P = params(n)
            f = dict(fields(P))
            g = forms(n, *devs(P))
            for k in ('I1', 'I2', 'I3'):
                if g[k] != f[k]:
                    bad += 1
                    print('MISMATCH', n, k, f[k], g[k])
            eT, eF, eH, dl, D = devs(P)
            B = c3(n)
            if not (B[0][0] <= eT <= B[0][1] and B[1][0] <= eF <= B[1][1] and B[2][0] <= eH <= B[2][1]):
                c3bad += 1
        print(f'closed forms vs fields n = {lo}..{hi}: {bad} mismatches; C3(j=2) bounds violated at {c3bad} n')
    else:
        HI = int(sys.argv[2])
        rng = {}
        for n in range(3, HI + 1):
            P = params(n)
            eT, eF, eH, dl, D = devs(P)
            R = rng.setdefault(P['t'], [[eT, eT], [eF, eF], [eH, eH]])
            for i, v in enumerate((eT, eF, eH)):
                R[i][0] = min(R[i][0], v); R[i][1] = max(R[i][1], v)
        res = {}
        least = {}
        for n in range(24, HI + 1):
            P = params(n)
            eT, eF, eH, dl, D = devs(P)
            pp = isqrt(2 * n - 1); pp -= (pp % 2 == 0)
            Dmax = 4 * pp + 4
            for name, R in (('C3', c3(n)), ('intrinsic', rng[P['t']]), ('exact', ((eT, eT), (eF, eF), (eH, eH)))):
                Ds = (D,) if name == 'exact' else (Dmax,)
                dls = (dl,) if name == 'exact' else (0, 1)
                worst = {}
                for a in R[0]:
                    for b in R[1]:
                        for c in R[2]:
                            for d_ in dls:
                                for DD in Ds:
                                    for k, v in forms(n, a, b, c, d_, DD).items():
                                        worst[k] = min(worst.get(k, v), v)
                for k, v in worst.items():
                    if v < 0:
                        res[(name, k)] = n
                    if name == 'exact' and n >= 4096:
                        if k not in least or v / (2 * n) < least[k][0]:
                            least[k] = (float(v / (2 * n)), n)
        print(f'last n (24..{HI}) with negative worst-case slack')
        print('| field | C3 (count_adjusted, j = 2) | intrinsic (per bit length) | exact |')
        print('|---|---|---|---|')
        for k in ('I1', 'I2', 'I3'):
            print(f"| {k} | {res.get(('C3', k), '-')} | {res.get(('intrinsic', k), '-')} | {res.get(('exact', k), '-')} |")
        print('least exact slack / N for n >= 4096:', least)
        for tl in sorted(rng):
            if tl >= 8:
                print('tl', tl, 'e_T', rng[tl][0], 'e_F', rng[tl][1], 'e_H', rng[tl][2], 'C3', c3(2 ** tl // 2))
