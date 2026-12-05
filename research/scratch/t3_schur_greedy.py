"""Scratch: can the T3 exponent set be partitioned into Schur triples a + b = c?

For each n: base triples TB (see t3_cpsat.py), d = n - |TB| class-1 bases (3-smooth numbers,
chosen greedily as the smallest 3-smooth numbers not needed), E = complement of all bases.
d exponents of E may be left over (they go to the class-1 bases). The rest must split into
|TB|/3 Schur triples. Greedy with randomised restarts: take the largest remaining c, pair it
with a + b = c among remaining elements.
Ignores the 2-adic/3-adic balance (checked separately).
"""
import random
import sys
from math import gcd


def triples(N):
    T = []
    for m in range(5, N + 1):
        if gcd(m, 6) != 1:
            continue
        for k, tr in ((3, (1, 2, 3)), (9, (4, 6, 9)), (18, (8, 12, 18))):
            if k * m <= N:
                T.append(tuple(t * m for t in tr))
    return T


def is_smooth(x):
    while x % 2 == 0:
        x //= 2
    while x % 3 == 0:
        x //= 3
    return x == 1


def attempt(E, need, rng, leftovers):
    """Try to split E into `need` Schur triples with exactly `leftovers` unused elements."""
    rem = set(E)
    left = 0
    trip = []
    for c in sorted(E, reverse=True):
        if c not in rem:
            continue
        rem.discard(c)
        cands = [a for a in rem if a < c - a and (c - a) in rem]
        if not cands:
            left += 1
            if left > leftovers:
                return None
            continue
        a = rng.choice(cands[:3]) if rng.random() < 0.3 else max(cands)
        rem.discard(a)
        rem.discard(c - a)
        trip.append((a, c - a, c))
    if len(trip) < need:
        return None
    return trip


def run(n, tries=200, seed=0):
    N = 2 * n
    T = triples(N)
    TB = {x for t in T for x in t}
    d = n - len(TB)
    smooth = [x for x in range(1, N + 1) if is_smooth(x)]
    S1 = set(smooth[:d])  # smallest 3-smooth numbers as class-1 bases
    E = [x for x in range(1, N + 1) if x not in TB and x not in S1]
    assert len(E) == n
    rng = random.Random(seed)
    for t in range(tries):
        r = attempt(E, len(T), rng, d)
        if r is not None:
            return t + 1
    return None


if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    fails = []
    for n in range(a, b + 1):
        r = run(n)
        if r is None:
            fails.append(n)
    print(f"n={a}..{b}: greedy failures {len(fails)}: {fails[:40]}")
