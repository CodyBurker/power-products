"""Design L, n = 1 (mod 4): exact sweep of the square-gadget conditions with real counts.
p = greatest odd with 32 p^2 <= 27 N; counts m, F, H with column p's effective length L_p - 1.
Conditions: p^2 inside M'' = B[x0+25+8H, 3*sigma+2a-4]; e = sigma+2a in R1; chains with the coin
block moved up by 4.  Also: does the CRUDE bound a >= 3N/64 - 2 (DESIGN.md section 3) imply
p^2 <= 3*sigma+2a-4?  (crude_hi = 3*sigma + 2*(3N/64 - 2) - 4 - 27N/32, evaluated exactly.)

usage: gadget_sweep.py Nlo Nhi
"""
import sys
from math import isqrt
from fractions import Fraction as Fr
from design_l import counts_pure


def main(Nlo, Nhi):
    worst = {}
    viol = {}
    cnt = 0
    for N in range(Nlo, Nhi + 1, 2):
        n = N // 2
        if n % 4 != 1:
            continue
        cnt += 1
        m, F, H = counts_pure(N)
        p = isqrt(27 * N // 32)
        if p % 2 == 0:
            p -= 1
        assert 32 * p * p <= 27 * N < 32 * (p + 2) * (p + 2)
        Lp = (N // p).bit_length()
        # shorten column p by one cell
        for L, s in ((Lp, -1), (Lp - 1, +1)):
            if L % 2:
                m += s
            if L % 4 == 1:
                F += s
            if L % 4 == 2:
                H += s
        c = N // 32
        a = m - c
        sigma = N // 4 + 1
        sigma += (sigma % 2 == 0)
        tau = n
        x0 = 2 * sigma + 4 * a
        mg = dict(
            p2_lo=p * p - (x0 + 25 + 8 * H),
            p2_hi=(3 * sigma + 2 * a - 4) - p * p,
            crude_hi=float(3 * sigma + 2 * (Fr(3 * N, 64) - 2) - 4 - Fr(27 * N, 32)),
            p_col=N // 4 - p, p2_nonbase=4 * p * p - N - 1, Lp_eff=Lp - 1 - 3,
            e_in_R1=(tau - 4 * c) - (sigma + 2 * a),
            a_ge_F=a - F,
            V_chain=(2 * tau - 4 * c + 4) - (x0 + 28 + 8 * H),
            B_chain1=(x0 + 5) - (tau + 2 * c + 4 * F + 2),
            B_chain2=(3 * sigma + 2 * a - 2) - (x0 + 25 + 8 * H),
            B_top=(N - 1) - (3 * sigma + 4 * a - 2),
        )
        for k, v in mg.items():
            if v < 0:
                viol.setdefault(k, [0, N])[0] += 1
            if k not in worst or v < worst[k][0]:
                worst[k] = (v, N)
    print("n = 1 mod 4, N in", Nlo, Nhi, "cases", cnt)
    for k, (v, N) in worst.items():
        print(f"  {k:11s} violations {viol.get(k, [0, None])}  worst margin {v} at N={N}")


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
