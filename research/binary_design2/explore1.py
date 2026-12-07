"""Supply of coin triples T(x) = (x, x+4 | 2x+4) in the natural tiling from the least odd
x0 > N/4, against the number c3 of columns of length 3.  Output: (N mod 16, supply - c3): count."""
from collections import Counter


def cols(N):
    return {k: (N // k).bit_length() for k in range(1, N // 4 + 1, 2)}


res = Counter()
for n in range(4096, 6001):
    N = 2 * n
    c = cols(N)
    c3 = sum(1 for k, L in c.items() if L == 3)
    x0 = N // 4 + 1
    if x0 % 2 == 0:
        x0 += 1
    xs = []
    x = x0
    while True:
        ok = False
        for xx in (x, x + 2):
            if 2 * xx + 4 <= N:
                xs.append(xx)
                ok = True
        if not ok:
            break
        x += 8
    res[(N % 16, len(xs) - c3)] += 1
for k in sorted(res):
    print(k, res[k])
