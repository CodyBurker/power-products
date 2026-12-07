"""Design L v4: exact sweep over every even N in [Nlo, Nhi], all residues of n mod 4, with real
floor counts (m, F, H with column p shortened when n = 1 mod 4).

Run formulas (v4): x0 = 2s+4a+4eps, x1 = x0+8H,
  R1 = S[s+2a+2eps, t-4c], R2 = S[t-2c+2, t], M' = B[t+2c+4F+2, x0-3] (minus p^2 if eps),
  M'' = B[x1+19, 3s+2a-4], U = B[3s+4a, N-1], W = V[x1+8, 2t-4c], hole 3s+4a-2F-2.
Checks: every run non-empty (length >= 1; reported as 'len_*' = length - 1 >= 0), fives' B <= N-1,
a >= F, gadget: p^2 odd strictly inside M' (margins to both ends), p a column with effective
length >= 3, 4p^2 > N; claimed window 81N/128+16 <= p^2 <= 87N/128; tiers; junk <= 12 and
<= column-1 cells; cells - junk = 0 mod 4.
usage: v4_sweep.py Nlo Nhi
"""
import sys
from math import isqrt
from fractions import Fraction as Fr
from design_l import counts_pure


def main(Nlo, Nhi):
    worst = {}
    viol = {}
    ncase = 0
    for N in range(Nlo, Nhi + 1, 2):
        n = N // 2
        eps = 1 if n % 4 == 1 else 0
        m, F, H = counts_pure(N)
        p = 0
        if eps:
            p = isqrt(87 * N // 128)
            if p % 2 == 0:
                p -= 1
            Lp = (N // p).bit_length()
            for L, s in ((Lp, -1), (Lp - 1, +1)):
                if L % 2:
                    m += s
                if L % 4 == 1:
                    F += s
                if L % 4 == 2:
                    H += s
        ncase += 1
        c = N // 32
        a = m - c
        sg = N // 4 + 1
        sg += (sg % 2 == 0)
        t = n if n % 2 else n - 1
        x0 = 2 * sg + 4 * a + 4 * eps
        x1 = x0 + 8 * H
        odd_runs = dict(R1=(sg + 2 * a + 2 * eps, t - 4 * c), R2=(t - 2 * c + 2, t),
                        M2=(x1 + 19, 3 * sg + 2 * a - 4), U=(3 * sg + 4 * a, N - 1))
        mlo, mhi = t + 2 * c + 4 * F + 2, x0 - 3
        if eps:
            odd_runs['M1a'] = (mlo, p * p - 2)
            odd_runs['M1b'] = (p * p + 2, mhi)
        else:
            odd_runs['M1'] = (mlo, mhi)
        lens = {k: (hi - lo) // 2 + 1 for k, (lo, hi) in odd_runs.items()}
        wl = ((2 * t - 4 * c) - (x1 + 8)) // 4 + 1
        mg = {('len_' + k): v - 1 for k, v in lens.items()}
        mg['len_W'] = wl - 1
        mg['B_top'] = (N - 1) - (3 * sg + 4 * a - 2)
        mg['a_ge_F'] = a - F
        if eps:
            mg['p2_lo'] = p * p - mlo
            mg['p2_hi'] = mhi - p * p
            mg['p2_claim_lo'] = float(p * p - (Fr(81 * N, 128) + 16))
            mg['p2_claim_hi'] = float(Fr(87 * N, 128) - p * p)
            mg['p_col'] = N // 4 - p
            mg['p2_nonbase'] = 4 * p * p - N - 1
            mg['Lp_eff_ge3'] = Lp - 1 - 3
            mg['e_exp'] = (t - 4 * c) - (sg + 2 * a)          # e = s+2a <= end of R1 region
        pos = [max(0, v) for v in lens.values()]
        K8 = sum(l // 4 for l in pos)
        dom2 = sum(1 for l in pos if l % 4 >= 2)
        dom4 = 1 if wl % 4 >= 2 else 0
        singles = sum(l % 2 for l in pos) + wl % 2
        junk = singles + 1 + 2 * (dom2 % 2) + 2 * (dom4 % 2) + (1 if n % 4 == 2 else 0)
        L1 = N.bit_length()
        cells1 = L1 - (1 if n % 4 == 2 else 0)
        # PROOF.md (K): 4*K8 >= 17N/128 - 57.5, i.e. 17N <= 64*(8*K8 + 116) up to rounding
        mg['K_claim'] = float(4 * K8 - (Fr(17 * N, 128) - Fr(115, 2)))
        mg['K_lean_form'] = 64 * (8 * K8 + 116) - 17 * N
        # PROOF.md C1-C5 with the shortened column
        mg['C1_lo'] = float(m - (Fr(5 * N, 64) - 3))
        mg['C1_hi'] = float(Fr(11 * N, 128) + 4 - m)
        mg['C2_lo'] = F - 1
        mg['C2_hi'] = float(Fr(9 * N, 512) + 3 - F)
        mg['C3'] = float(Fr(9 * N, 1024) + 3 - H)
        mg['C4'] = float((m - F) - (Fr(N, 16) - 2))
        mg['C5_lo'] = float(a - (Fr(3 * N, 64) - 3))
        mg['C5_hi'] = float(Fr(7 * N, 128) + 5 - a)
        mg['L1_le_N512'] = N - 512 * L1
        mg['tier1'] = 7 + 8 * K8 - (4 * c - 1)
        mg['tier2'] = 4 * c * (c - 1) - N * (L1 - 1)
        mg['junk_le_12'] = 12 - junk
        mg['junk_le_cells'] = cells1 - junk
        mg['mod4'] = -((cells1 - junk) % 4)
        for k, v in mg.items():
            if v < 0:
                viol.setdefault(k, [0, N])[0] += 1
            if k not in worst or v < worst[k][0]:
                worst[k] = (v, N)
    print("Design L v4, even N in", Nlo, Nhi, "cases", ncase)
    for k, (v, N) in sorted(worst.items()):
        print(f"  {k:14s} violations {viol.get(k, [0, None])}  worst margin {v} at N={N}")


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
