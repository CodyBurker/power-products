"""SQ: exact window check for the square of Tiling v3.1 (n = 1 mod 4), by counting only.
PAPER (SQUARE.md): Q1 = [N - 4m - 3, 3N/2 - 8(m + H) - 8] (both ends = 3 mod 4, odd length),
m, H = numbers of column heights that are odd, = 2 mod 4 (column 1: height t; column p: L_p - 1).
Checks for every n = 1 mod 4 in [LO, HI]:
  G   : p = largest odd with p^2 <= 3N/4 has p^2 inside Q1(p)
  any : number of odd p with p^2 inside Q1(p) (>= 1 needed), and min/max relative margins
Usage: python window.py LO HI [--gonly]"""
import sys
from math import isqrt


def odd_in(A, B):          # number of odd integers in (A, B]
    return (B + 1) // 2 - (A + 1) // 2


def base_counts(N):
    """(m, H, height function) over columns k >= 3 odd, k <= N/4, plus column 1 (height t)."""
    t = N.bit_length() - 1
    m = H = 0
    L = 3
    while (N >> (L - 1)) >= 3:
        A, B = N >> L, N >> (L - 1)          # k in (N/2^L, N/2^(L-1)]  (floor is exact for k integer)
        B = min(B, N // 4)
        cnt = odd_in(max(A, 1), B)            # k >= 3: exclude k = 1
        if A < 1 <= B:
            cnt -= 0
        if cnt > 0:
            m += cnt * (L % 2)
            H += cnt * (L % 4 == 2)
        L += 1
    # column 1: height t
    m += t % 2
    H += (t % 4 == 2)
    return m, H


def height(N, k):
    return (N // k).bit_length()           # floor(log2(N/k)) + 1


def q1(N, m0, H0, p):
    L = height(N, p)                        # column p: L -> L - 1
    m = m0 - (L % 2) + ((L - 1) % 2)
    H = H0 - (L % 4 == 2) + ((L - 1) % 4 == 2)
    return N - 4 * m - 3, 3 * N // 2 - 8 * (m + H) - 8


if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    lo += (1 - lo) % 4
    badG = []
    none = []
    tot = 0
    minfrac_top = minfrac_bot = 9
    for n in range(lo, hi + 1, 4):
        N = 2 * n
        m0, H0 = base_counts(N)
        tot += 1
        pG = isqrt(3 * N // 4); pG -= (pG % 2 == 0)
        b, t = q1(N, m0, H0, pG)
        if not (b < pG * pG < t):
            badG.append(n)
        else:
            minfrac_top = min(minfrac_top, (t - pG * pG) / N)
        # any square: p^2 in Q1(p); Q1 within (0.6N, 0.8N)
        if '--gonly' in sys.argv:
            continue
        k = 0
        p = isqrt(N * 6 // 10) | 1
        while p * p <= 4 * N // 5:
            b, t = q1(N, m0, H0, p)
            if b < p * p < t:
                k += 1
            p += 2
        if k == 0:
            none.append(n)
    print(f"n = 1 mod 4 in [{lo},{hi}]: {tot} values")
    print(f"  G rule (largest odd square <= 3N/4) outside Q1: {len(badG)}; last {badG[-5:]}")
    print(f"  min (top(Q1) - p_G^2)/N where inside: {minfrac_top:.5f}  (1/60 = {1/60:.5f})")
    print(f"  no odd square in Q1 at all: {len(none)}; last {none[-5:]}")
