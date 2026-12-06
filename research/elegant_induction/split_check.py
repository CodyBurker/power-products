"""Check the 'split' self-similarity of the binary exponent set.

E(N) = {x <= N : odd(x) > N/4}  (the cells of the columns of length <= 2).
Split: odd x -> {2x-1, 2x+1};  x = 2y (y odd) -> {2x-2, 2x+2}.
Claim: for N = 0 mod 8 the split is a bijection E(N) x {+,-} -> E(2N).
Also compares the multisets of column lengths L(k) (k odd, odd k <= N/4 incl. k = 1).
"""
import sys
from collections import Counter


def odd(x):
    while x % 2 == 0:
        x //= 2
    return x


def E(N):
    return {x for x in range(1, N + 1) if 4 * odd(x) > N}


def split(x):
    d = 1 if x % 2 else 2
    assert x % 2 == 1 or x % 4 == 2
    return (2 * x - d, 2 * x + d)


def L(k, N):
    l = 0
    while k << l <= N:
        l += 1
    return l


def lengths(N):
    return Counter(L(k, N) for k in range(1, N // 4 + 1, 2))


def main(lo, hi):
    for N in range(lo, hi + 1, 2):
        e, e2 = E(N), E(2 * N)
        img = []
        for x in e:
            img.extend(split(x))
        imgs = set(img)
        extra = sorted(imgs - e2)
        missing = sorted(e2 - imgs)
        dup = len(img) - len(imgs)
        c1, c2 = lengths(N), lengths(2 * N)
        diff = {l: c2[l] - 2 * c1[l] for l in set(c1) | set(c2) if c2[l] != 2 * c1[l]}
        print(N, N % 8, "extra", extra, "missing", missing, "dup", dup, "lenmismatch", dict(sorted(diff.items())))


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
