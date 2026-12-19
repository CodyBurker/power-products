"""Agent A: exact column-height multisets and their changes under N -> 2N and N -> 2N+2.

Columns: k odd <= N, cells k, 2k, 4k, ... <= N, height L(k) = floor(log2(N/k)) + 1.
Base columns: k <= N/4 (height >= 3), k = 1 is column 1 (powers of two).
Virtual exponent columns: k in (N/4, N/2] (height 2: k, 2k), k in (N/2, N] (height 1).
Checks (all even N in range):
  (S3)  H_all(2N) = 2 H_all(N) + sum over set bits j of N of [ -2 e_{j+1} + e_j + e_{j+2} ]
        (multisets of heights of ALL odd k <= N, including k = 1, as count vectors; e_0 ignored)
  (P2)  H_all(N+2) = H_all(N) - e_{v} + e_{v+1} - ... : one column grows by one cell
        (k = odd(N+2), from height v2(N+2) to v2(N+2)+1; k=N+1 new column of height 1).
Usage: heights.py NMAX
"""
import sys
from collections import Counter


def heights(N):
    """Counter: height -> number of odd k <= N with that height (all columns)."""
    c = Counter()
    for k in range(1, N + 1, 2):
        c[(N // k).bit_length()] += 1
    return c


def heights_fast(N):
    """same via c_{>=L} = floor(N/2^L + 1/2) = (N + 2^(L-1)) >> L."""
    c = Counter()
    L = 1
    while True:
        ge = (N + (1 << (L - 1))) >> L
        ge1 = (N + (1 << L)) >> (L + 1)
        if ge == 0:
            break
        if ge - ge1:
            c[L] = ge - ge1
        L += 1
    return c


def bits(N):
    return [j for j in range(N.bit_length()) if N >> j & 1]


def check(NMAX):
    bad = 0
    for N in range(2, NMAX + 1, 2):
        H = heights_fast(N)
        if N <= 4096:
            assert H == heights(N), N
        # S3
        pred = Counter({h: 2 * v for h, v in H.items()})
        for j in bits(N):
            pred[j + 1] -= 2
            pred[j] += 1
            pred[j + 2] += 1
        pred = Counter({h: v for h, v in pred.items() if h >= 1 and v != 0})
        H2 = heights_fast(2 * N)
        if pred != H2:
            bad += 1
            print('S3 fail', N, dict(pred - H2), dict(H2 - pred))
        # N -> N+2
        Hp = heights_fast(N + 2)
        v = ((N + 2) & -(N + 2)).bit_length() - 1
        pred = Counter(H)
        pred[1] += 1             # k = N+1, height 1
        pred[v] -= 1             # column odd(N+2) grows from v to v+1
        pred[v + 1] += 1
        pred = Counter({h: x for h, x in pred.items() if h >= 1 and x != 0})
        if pred != Hp:
            bad += 1
            print('P2 fail', N, dict(pred - Hp), dict(Hp - pred))
    print('checked even N <=', NMAX, 'failures', bad)


if __name__ == '__main__':
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 1 << 16)
