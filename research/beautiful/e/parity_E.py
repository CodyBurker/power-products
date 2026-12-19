"""Parity of sum(E(N)) by n mod 8 (Agent E): a tiled set must have even sum (every zero-sum
tile has even element sum) -- the same condition that gives Skolem's n = 0,1 mod 4."""
from collections import defaultdict
def odd(x):
    while x % 2 == 0: x //= 2
    return x
res = defaultdict(set)
for n in range(3, 4000):
    N = 2 * n
    E = [x for x in range(1, N + 1) if 4 * odd(x) > N]
    res[n % 8].add(sum(E) % 2)
print({r: sorted(v) for r, v in sorted(res.items())})
# Skolem check: sum of [1,3m] even iff m = 0,1 mod 4
print([m for m in range(1, 17) if (3 * m * (3 * m + 1) // 2) % 2 == 0])
