"""Agent G: worst-case margins of the position and capacity inequalities of PROOF.md (§4, §7).

Every inequality of PROOF.md §4/§7 is linear in the column counts m, F, H once n mod 8 and the
0/1 parameters (h, t6, sw, hp) are fixed.  Lemma C3 (PROOF.md §2) gives, with t = floor(log2 N), in the form proved in Lean
(Slide/Count.lean, count_adjusted with j = 2 adjusted columns):
    |12 m - N| <= 6 t + 78,   |60 F - N| <= 15 t + 183,   |120 H - N| <= 30 t + 337;
with --sharp the sharper paper form 6t+28, 15t+136, 30t+242 of PROOF.md §2.
For each inequality, each residue r = n mod 8 and each value of the free 0/1 parameters, this
script substitutes the worst end of every C3 interval and returns the lower bound as an exact
linear form  A*N - B*t - C  (A, B, C rational).  It then checks
  (1) A > 0 and, on a dyadic block 2^t <= N < 2^(t+1) (t fixed), the bound is smallest at
      N = 2^t;  (2) g(t) = A*2^t - B*t - C >= 0 at t = T0 and g(t+1) - g(t) = A*2^t - B >= 0
      for t >= T0, so g >= 0 for all t >= T0;  hence the inequality holds for every N >= 2^T0.
The square inequality has an extra -sqrt(2N) term; it is handled the same way (§4, (P1)).
Exact rational arithmetic throughout.  Usage: python bounds.py [T0=13] [--sharp]
"""
import sys
from fractions import Fraction as Fr
from itertools import product

_a = [x for x in sys.argv[1:] if not x.startswith('-')]
T0 = int(_a[0]) if _a else 13


class Lin:
    """linear form in the symbols N, t, m, F, H, 1"""
    def __init__(self, d=None):
        self.d = {k: Fr(v) for k, v in (d or {}).items() if v != 0}

    def __add__(self, o):
        o = o if isinstance(o, Lin) else Lin({'1': o})
        d = dict(self.d)
        for k, v in o.d.items():
            d[k] = d.get(k, 0) + v
        return Lin(d)
    __radd__ = __add__

    def __neg__(self):
        return Lin({k: -v for k, v in self.d.items()})

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Lin) else Lin({'1': o})))

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, c):
        return Lin({k: v * Fr(c) for k, v in self.d.items()})
    __rmul__ = __mul__

    def __truediv__(self, c):
        return self * Fr(1, c)

    def c(self, k):
        return self.d.get(k, Fr(0))


N, t, m, F, H = (Lin({k: 1}) for k in ('N', 't', 'm', 'F', 'H'))
# Lemma C3, integer form:  N - (6t+28) <= 12 m <= N + 6t + 28, etc.
C3 = {'m': (12, 6, 78), 'F': (60, 15, 183), 'H': (120, 30, 337)}   # Lean form (Slide/Count.lean, count_adjusted, j = 2)
if '--sharp' in sys.argv:                                            # PROOF.md §2 sharp form
    C3 = {'m': (12, 6, 28), 'F': (60, 15, 136), 'H': (120, 30, 242)}


def worst(e):
    """substitute the worst end of each C3 interval -> form in N, t, 1"""
    out = Lin({k: v for k, v in e.d.items() if k in ('N', 't', '1')})
    for s, (q, bt, bc) in C3.items():
        co = e.c(s)
        if co == 0:
            continue
        sg = -1 if co > 0 else 1       # positive coefficient: use the lower end
        out = out + (N + sg * (bt * t + bc)) * (co / q)
    return out


RHO_SIGMA = [4, 2, 8, 6, 4, 2, 8, 6]      # 4 sigma - N
RHO_S = [0, 6, -4, 2, 0, 6, -4, 2]        # 8 |S| - N
RHO_TAU = [-2, 0, -2, 0, -2, 0, -2, 0]    # 2 tau - N


def layout(r, h, t6):
    eps = 1 if r in (1, 5) else 0
    iota = 1 if r == 2 else 0
    theta = 1 if r in (1, 2, 4, 7) else 0
    zeta = 1 if r in (0, 3, 5) else 0
    sigma = (N + RHO_SIGMA[r]) / 4
    tau = (N + RHO_TAU[r]) / 2
    S = (N + RHO_S[r]) / 8
    c = S - m - eps - h - iota
    a = m * 2 - S + eps + h
    R1 = c + 2 * h + 2 * iota
    R2 = sigma + a * 2 + 2 * eps - (tau + 3) / 2 - t6 - c - h
    R3 = (sigma - 1) / 2 - a - 2 * eps + t6 - H * 4
    R4 = (N - sigma * 3 - 1) / 2 - a * 2 - theta
    W = c + h + iota - H * 2
    return dict(eps=eps, iota=iota, theta=theta, zeta=zeta, c=c, a=a, R1=R1, R2=R2, R3=R3,
                R4=R4, W=W, h=h)


def inequalities(L):
    """name -> list of linear forms that must be >= 0 (several = several sub-cases)"""
    c, a, R1, R2, R3, R4, W = (L[k] for k in ('c', 'a', 'R1', 'R2', 'R3', 'R4', 'W'))
    eps, iota, h = L['eps'], L['iota'], L['h']
    out = {
        'P2  a - F >= 1': [a - F - 1],
        'P3  F >= 2': [F - 2],
        'P4  |R2| >= 0': [R2],
        'P5  |R3| >= 4': [R3 - 4],
        'P6  |W| >= 3': [W - 3],
        'P7  |R4| >= 0': [R4],
    }
    # bank (Slide/Layout.lean): apA = AP quads of each O-run, K = |apA| - k (re-cuts taken from apA)
    # |apA| >= (o' - g)/2 with g <= 7 runs, o' = (|R1| - eps - 2hp + |R2| + |R3| - 2sw + 2 + |R4|)/2,
    # k <= max(0, 2F - |W| + 3)/4
    bank = []
    o2 = (R1 - eps - 2 + R2 + R3 - 2 + 2 + R4) / 2
    for cut in (Lin(), F * 2 - W + 3):
        K = (o2 - 7) / 2 - cut / 4
        bank.append((K * 10 - (c + h + iota) * 4, K - 2))
    out['B1  10K >= kappa = 4(c+h+iota)'] = [b[0] for b in bank]
    out['B2  K = |apA| - k >= 2 (re-cuts fit, Position.pairs)'] = [b[1] for b in bank]
    out['B3  c >= N/32 and c >= 120 (=> c*kappa >= 4c^2 >= 15N = M)'] = [c - N / 32, c - 120]
    return out


def check_linear(f):
    """f = A N - B t - C (after worst()); returns (ok, value at N=2^T0, A, B, C)"""
    A, B, C = f.c('N'), -f.c('t'), -f.c('1')
    ok = A > 0
    g0 = A * 2 ** T0 - B * T0 - C
    ok = ok and g0 >= 0 and A * 2 ** T0 - B >= 0
    return ok, g0, A, B, C


def isqrt_up(x):
    from math import isqrt
    s = isqrt(x)
    return s if s * s == x else s + 1


def main():
    worstv = {}
    allok = True
    for r in range(8):
        for h, t6 in product((0, 1), repeat=2):
            L = layout(r, h, t6)
            for name, forms in inequalities(L).items():
                for f in forms:
                    ok, g0, A, B, C = check_linear(worst(f))
                    allok &= ok
                    key = name
                    if key not in worstv or g0 < worstv[key][0]:
                        worstv[key] = (g0, r, h, t6, A, B, C)
            # (P1) square / C-run length: c >= 2*sqrt(n) + 1 with n = N/2, i.e. c - sqrt(2N) - 1 >= 0
            f = worst(L['c'])
            A, B, C = f.c('N'), -f.c('t'), -f.c('1')
            # on a block, d/dN (A N - sqrt(2N)) = A - 1/sqrt(2N) > 0 iff 2 N A^2 > 1
            ok = 2 * 2 ** T0 * A * A > 1
            # g(t) = A 2^t - sqrt(2^(t+1)) - B t - C - 1; lower bound sqrt by integer ceiling
            g0 = A * 2 ** T0 - isqrt_up(2 ** (T0 + 1)) - B * T0 - C - 1
            # increment g(t+1)-g(t) = A 2^t - (sqrt(2^(t+2)) - sqrt(2^(t+1))) - B >= A 2^t - 2^((t+1)/2) - B
            inc = A * 2 ** T0 - isqrt_up(2 ** (T0 + 1)) - B
            ok = ok and g0 >= 0 and inc >= 0
            allok &= ok
            key = 'P1  c >= 2 sqrt(n) + 1 (square in R1; also 4c^2 >= 2N)'
            if key not in worstv or g0 < worstv[key][0]:
                worstv[key] = (g0, r, h, t6, A, B, C)
    print(f"Threshold N >= 2^{T0} = {2 ** T0} (n >= {2 ** (T0 - 1)}); worst case over n mod 8, h, t6:")
    for k in sorted(worstv):
        g0, r, h, t6, A, B, C = worstv[k]
        lin = (A - B / 630) * 8192 - C       # Lean route: 630 t <= N (log_mul_le), N >= 8192
        if k.startswith('P1'):
            lin = (A - B / 630 - Fr(1, 64)) * 8192 - C - 1   # 2s <= N/64 since s^2 <= N/2, N >= 8192
        print(f"  {k}\n      bound = {A}*N - {B}*t - {C};  margin at N = {2 ** T0}: {float(g0):.2f}"
              f"  (worst r = {r}, h = {h}, t6 = {t6});  linear-route margin (630t <= N): {float(lin):.2f}")
    print("ALL INEQUALITIES PROVED FOR N >= %d" % 2 ** T0 if allok else "SOME INEQUALITY FAILS")


if __name__ == "__main__":
    main()
