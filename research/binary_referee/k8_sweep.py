"""Design L (pure design, n mod 4 != 1): exact run lengths from the named-run formulas, block-quad
counts K8 (odd runs) and K16 (V run), DESIGN.md section 5 claims:
  K8 >= (59N/512 - 65)/4;   tier 1: 7 + 8*K8 >= 4c - 1;   tier 2: 4c(c-1) >= N*(L1-1);
  natural junk (singles + unpaired dominoes + hole + element 1) <= 12 and <= column-1 cells;
  cells1 - junk = 0 mod 4.
usage: k8_sweep.py Nlo Nhi
"""
import sys
from fractions import Fraction as Fr
from design_l import counts_pure


def main(Nlo, Nhi):
    worst = {}
    viol = {}
    for N in range(Nlo, Nhi + 1, 2):
        n = N // 2
        if n % 4 == 1:
            continue
        m, F, H = counts_pure(N)
        c = N // 32
        a = m - c
        sigma = N // 4 + 1
        sigma += (sigma % 2 == 0)
        tau = n if n % 2 else n - 1
        x0 = 2 * sigma + 4 * a
        odd_runs = [(sigma + 2 * a, tau - 4 * c), (tau - 2 * c + 2, tau),
                    (tau + 2 * c + 4 * F + 2, x0 - 1), (x0 + 21 + 8 * H, 3 * sigma + 2 * a - 4),
                    (3 * sigma + 4 * a, N - 1)]
        lens = [max(0, (hi - lo) // 2 + 1) for lo, hi in odd_runs]
        wl = max(0, ((2 * tau - 4 * c) - (x0 + 24 + 8 * H)) // 4 + 1)
        K8 = sum(l // 4 for l in lens)
        K16 = wl // 4
        dom2 = sum(1 for l in lens if l % 4 >= 2)
        dom4 = 1 if wl % 4 >= 2 else 0
        singles = sum(l % 2 for l in lens) + wl % 2
        junk = singles + 1 + 2 * (dom2 % 2) + 2 * (dom4 % 2) + (1 if n % 4 == 2 else 0)
        L1 = N.bit_length()
        cells1 = L1 - (1 if n % 4 == 2 else 0)
        mg = dict(
            K8_bound=float(K8 - (Fr(59 * N, 512) - 65) / 4),
            tier1=7 + 8 * K8 - (4 * c - 1),
            tier2=4 * c * (c - 1) - N * (L1 - 1),
            junk_le_12=12 - junk,
            junk_le_cells=cells1 - junk,
            mod4=-((cells1 - junk) % 4),
            minrun=min(lens + [wl]),
        )
        for k, v in mg.items():
            if v < 0:
                viol.setdefault(k, [0, N])[0] += 1
            if k not in worst or v < worst[k][0]:
                worst[k] = (v, N)
    print("pure design, n mod 4 != 1, N in", Nlo, Nhi)
    for k, (v, N) in worst.items():
        print(f"  {k:13s} violations {viol.get(k, [0, None])}  worst margin {v} at N={N}")


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
