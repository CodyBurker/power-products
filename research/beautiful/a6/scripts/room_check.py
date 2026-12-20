"""Agent A6: the room inequality R1 of PROOF_SKETCH.md as one arithmetic statement,

    F + 2H + 3*T7  <=  floor(n/8) - c[n mod 8],     c = (2, 3, 7, 7, 3, 4, 3, 2),

where F, H, T7 are the numbers of columns of usable height = 1, 2, 3 (mod 4) (the last: >= 7).
Columns: odd m <= n/2, height = number of m*2^j <= 2n; column 1 loses 1 cell (2 for n = 6 mod 8),
column p (largest odd p with p^2 <= n) loses 1 cell for n = 1 mod 4.
R4 (square classes): see slack4.
usage: room_check.py LO HI  -> prints the n for which R1 / R4 fail and the smallest margins by range.
"""
import sys
from math import isqrt

CR = (2, 3, 7, 7, 3, 4, 3, 2)


def FHT(n):
    """column counts by closed interval counts: number of odd m with N/2^h < m <= N/2^(h-1)"""
    N = 2 * n
    r = n % 8
    cnt = {}
    h = 3
    while (N >> (h - 1)) >= 1:
        hi = N >> (h - 1)
        lo = N >> h
        c = (hi + 1) // 2 - (lo + 1) // 2
        if c:
            cnt[h] = cnt.get(h, 0) + c
        h += 1
    def move(m, loss):
        hm = 0
        x = m
        while x <= N:
            hm += 1; x *= 2
        cnt[hm] -= 1
        cnt[hm - loss] = cnt.get(hm - loss, 0) + 1
    move(1, 2 if r == 6 else 1)
    if r in (1, 5):
        p = isqrt(n)
        if p % 2 == 0:
            p -= 1
        move(p, 1)
    F = sum(c for h, c in cnt.items() if h % 4 == 1)
    H = sum(c for h, c in cnt.items() if h % 4 == 2)
    T7 = sum(c for h, c in cnt.items() if h % 4 == 3 and h >= 7)
    return F, H, T7


def margin(n):
    F, H, T7 = FHT(n)
    return n // 8 - CR[n % 8] - (F + 2 * H + 3 * T7)


def slack4(n):
    """R4 (n = 1 mod 4): the small exponents above p^2 that still own their double are all loaded:
    (n - p^2)/2 - [n = 5 mod 8]  <=  F + 2H.   Returns the slack (None outside the square classes)."""
    r = n % 8
    if r not in (1, 5):
        return None
    p = isqrt(n)
    if p % 2 == 0:
        p -= 1
    F, H, T7 = FHT(n)
    return F + 2 * H - ((n - p * p) // 2 - (1 if r == 5 else 0))


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    bad = [n for n in range(lo, hi + 1) if margin(n) < 0]
    print(f"R1 fails for {len(bad)} values in {lo}..{hi}; last {bad[-1] if bad else None}")
    b = max(lo, (bad[-1] + 1) if bad else lo)
    while b <= hi:
        e = min(hi, 2 * b)
        m = min((margin(n), n) for n in range(b, e + 1))
        print(f"  n in {b}..{e}: smallest margin {m[0]} at n = {m[1]}  (n/60 = {m[1] / 60:.1f}, N/60 = {m[1] / 30:.1f})")
        b = e + 1
    bad4 = [n for n in range(lo, hi + 1) if n % 4 == 1 and slack4(n) < 0]
    print(f"R4 fails for {len(bad4)} values in {lo}..{hi}; last {bad4[-1] if bad4 else None}")
    b = max(lo, (bad4[-1] + 1) if bad4 else lo)
    while b <= hi:
        e = min(hi, 2 * b)
        m = min((slack4(n), n) for n in range(b, e + 1) if n % 4 == 1)
        print(f"  n in {b}..{e}: smallest slack {m[0]} at n = {m[1]}")
        b = e + 1
