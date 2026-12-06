"""(T) for W1 with zero-sum quads (levers agent): per gap g the twinless remainder is
weak-Sidon, q_i >= q_1 + ceil(i(i-1)/4) (i = 0..k-1), q_1 >= g+1, hulls: sum (q+g+1) <= s.
Upper bound K'_g(s) = max k; compares supply Phi6+Phi10+Phi18-6 with sum K'_g + 19 + Lad + 5.
Residue restrictions for g >= 6 ignored (bound only gets better with them). Untrusted aid."""
import sys
from math import gcd


def Phi(x):
    return sum(1 for k in range(1, x + 1) if gcd(k, 210) == 1)


def Kq(g, s):
    k, tot = 0, 0
    while True:
        q = g + 1 + -(-k * (k - 1) // 4)
        if tot + q + g + 1 > s:
            return k
        tot += q + g + 1
        k += 1


LAD = int(sys.argv[1]) if len(sys.argv) > 1 else 45
for A in range(1000, 10001, 250):
    s = A + 101 - (A + 5) // 6
    T = sum(Kq(g, s) for g in range(1, 11)) + 19
    sup = Phi(A // 6) + Phi(A // 10) + Phi(A // 18) - 6
    print(A, 'n~', A * 100 // 192, 'supply', sup, 'T_quad', T, 'margin', sup - T - LAD - 5)
