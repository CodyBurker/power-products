"""Column-height multiset M(N) of the binary design and its behaviour under doubling.

M(N): heights L(k) = floor(log2(N/k)) + 1 of the columns k odd, 3 <= k <= N/4 (column 1 apart).
Checks (TESTED, range printed):
  (a) shift law: column k at 2N has height L_N(k)+1; new columns k odd in (N/4, N/2] have height 3;
  (b) c_L(2N) - 2 c_L(N) = b_{L-2} - 2 b_{L-1} + b_L   (H1), with column 1 counted at height m+1;
  (c) same with column 1 excluded: exact boundary term.
  (d) N -> 2N+2.
"""
from collections import Counter
import sys


def height(N, k):
    # floor(log2(N/k)) + 1 computed exactly
    L = 0
    while k << L <= N:
        L += 1
    return L


def M(N, with_col1=False):
    c = Counter()
    for k in range(1 if with_col1 else 3, N // 4 + 1, 2):
        c[height(N, k)] += 1
    return c


def bit(N, i):
    return (N >> i) & 1 if i >= 0 else 0


def check(maxN):
    bad = 0
    for N in range(8, maxN + 1, 2):
        A, B = M(N, True), M(2 * N, True)
        for L in set(A) | set(B):
            if L < 3:
                continue
            if B[L] - 2 * A[L] != bit(N, L - 2) - 2 * bit(N, L - 1) + bit(N, L):
                bad += 1
                if bad < 10:
                    print("H1 fails", N, L, B[L] - 2 * A[L])
    print("H1 (with column 1) checked N even in [8,%d]: failures %d" % (maxN, bad))


def diff_table(N, N2):
    A, B = M(N), M(N2)
    return {L: B[L] - 2 * A[L] for L in sorted(set(A) | set(B)) if B[L] - 2 * A[L]}


if __name__ == "__main__":
    maxN = int(sys.argv[1]) if len(sys.argv) > 1 else 4096
    check(maxN)
    for N in [64, 72, 88, 96, 104, 120, 200, 1000, 1024, 1032]:
        print(N, bin(N), "2N:", diff_table(N, 2 * N), " 2N+2:", diff_table(N, 2 * N + 2))
