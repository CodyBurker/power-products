"""Agent A6: the counts behind the ANTIPODE candidate, definitions against closed forms by n mod 8.

For n = 8q + r the script computes, directly from the definitions (interval counts),
  sigma  smallest odd exponent,  delta = 1 if the top odd exponent leaves the track,
  a      number of even exponents <= D0 (= number of diagonal pairs),
  c3     number of columns of height exactly 3,
  W      number of whole antipodal pairs,
and compares with the closed forms
  a = q + (0,0,-1,0,0,1,0,0)[r],  c3 = q + (0,0,1,1,0,0,1,1)[r],  W = 3q + (0,-2,0,1,1,0,2,2)[r],
  released = (W - a) mod 2 = (0,0,1,1,1,1,0,0)[r],
  (c3 - [r = 2]) - (a - released) = (0,0,2,2,1,0,1,1)[r]   (minimal triples beyond the 7-columns).
usage: counts_check.py LO HI
"""
import sys
from math import isqrt


def odd_in(lo, hi):
    """number of odd integers x with lo < x <= hi (lo, hi integers)"""
    if hi <= lo:
        return 0
    return (hi + 1) // 2 - (lo + 1) // 2


A = (0, 0, -1, 0, 0, 1, 0, 0)
C3 = (0, 0, 1, 1, 0, 0, 1, 1)
WW = (0, -2, 0, 1, 1, 0, 2, 2)
REL = (0, 0, 1, 1, 1, 1, 0, 0)
KX = (0, 0, 2, 2, 1, 0, 1, 1)


def check(n):
    q, r = divmod(n, 8)
    N = 2 * n
    sigma = n // 2 + 1
    if sigma % 2 == 0:
        sigma += 1
    nO = odd_in(n // 2, N)              # odd exponents: n/2 < x <= 2n
    sq = r in (1, 5)
    if r == 6:
        assert nO % 2 == 0
        delta = 0
    elif r == 2:
        assert nO % 2 == 1
        delta = 1
    else:
        delta = (nO - (2 if sq else 0)) % 2
    D0 = (N - 1 - 2 * delta) - sigma
    a = odd_in(n // 2, min(n, D0 // 2))      # odd s in (n/2, n] with 2s <= D0
    c3 = odd_in(n // 4, n // 2)              # odd m with n/4 < m <= n/2
    W = (nO - delta - (4 if sq else 0)) // 2
    assert (nO - delta) % 2 == 0
    rel = (W - a) % 2
    kx = (c3 - (1 if r == 2 else 0)) - (a - rel)
    ok = (a == q + A[r] and c3 == q + C3[r] and W == 3 * q + WW[r] and rel == REL[r] and kx == KX[r])
    return ok


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    bad = [n for n in range(lo, hi + 1) if not check(n)]
    print(f"counts_check {lo}..{hi}: {hi - lo + 1 - len(bad)} ok, {len(bad)} failures; first failures {bad[:10]}")
