"""Room inequalities of coins + crumbs + change (coins_fc.py), from the closed parameters.
For each n: slack (in members of the ladder) of
  I1  the w-run of the fives ends below the top of V:        (2 tau - (om + 4(F-1))) / 4
  I2  the d-run of the fives ends below the top of O
      (below p^2 in the class n = 1 mod 4):                  (top - (de + 2(F-1))) / 2
  I3  the V-dominoes of the sixes are below the w-run:       (2 a0 + Delta - b0)/4 - 2H
  I4  the O-dominoes of the sixes are in the gap run:        Delta/2 - 4H
Usage: room_fc.py LO HI
"""
import sys
from math import isqrt


def params(n):
    N = 2 * n
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    p = None
    a0, b0 = sigma, 2 * sigma
    if n % 4 == 1:
        p = isqrt(N - 1)
        if p % 2 == 0:
            p -= 1
        a0, b0 = sigma + 2, 2 * sigma + 4
    T = F = H = 0
    for k in range(3, N // 4 + 1, 2):
        L = (N // k).bit_length() - (1 if k == p else 0)
        T += L % 4 == 3
        F += L % 4 == 1
        H += L % 4 == 2
    Delta = 4 * ((T + 1) // 2)
    E = a0 + Delta + 2 * T
    om = 2 * a0 + Delta + 4 * T
    de = 3 * E + 6 * F - om
    top = p * p - 2 if p else N - 1
    return dict(I1=(2 * tau - (om + 4 * (F - 1))) // 4, I2=(top - (de + 2 * (F - 1))) // 2,
                I3=(2 * a0 + Delta - b0) // 4 - 2 * H, I4=Delta // 2 - 4 * H)


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    last = {}
    worst = {}
    for n in range(lo, hi + 1):
        s = params(n)
        for key, v in s.items():
            if v < 0:
                last[key] = n
            if n >= 4096:
                rho = v / (2 * n)
                if key not in worst or rho < worst[key][0]:
                    worst[key] = (rho, n)
    print(f"range {lo}..{hi}")
    for key in ("I1", "I2", "I3", "I4"):
        w = worst.get(key)
        print(f"  {key}: last n with negative slack: {last.get(key)}; least slack / N for n >= 4096: "
              + (f"{w[0]:.5f} (n = {w[1]})" if w else "-"))
    print("completed")
