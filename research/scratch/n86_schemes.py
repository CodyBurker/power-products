#!/usr/bin/env python3
"""n = 86 (N = 172): how many base cubes exist under different column/row schemes?

Stock scheme (rows 7-smooth, columns 7-rough, adjacent pairing) yields only 3 cubes at N=172,
which forces a 62-number reserve when only 61 numbers <= 172 are 7-smooth. Here the same
parallelogram packing is run with rows/columns defined by a different prime bound.
"""
from itertools import combinations

N = 2 * 86


def primes_upto(m):
    return [q for q in range(2, m + 1) if all(q % d for d in range(2, q))]


def smooth_upto(X, ps):
    out = [1]
    for p in ps:
        out = [a * p ** e for a in out for e in range(0, 12) if a * p ** e <= X]
    return sorted(set(out))


def parallelograms(R):
    """Tetrads s1<s2<s3<s4 from R with s1*s4 == s2*s3 (a multiplicative 2x2 block)."""
    idx = {s: i for i, s in enumerate(R)}
    by_prod = {}
    for i, j in combinations(range(len(R)), 2):
        by_prod.setdefault(R[i] * R[j], []).append((i, j))
    out = []
    for pairs in by_prod.values():
        for (i, j), (k, l) in combinations(pairs, 2):
            s = sorted({R[i], R[j], R[k], R[l]})
            if len(s) == 4:
                out.append(tuple(s))
    return sorted(set(out), key=lambda t: t[-1])


def greedy_pack(R):
    used, pack = set(), []
    for tet in parallelograms(R):
        if not (set(tet) & used):
            used |= set(tet)
            pack.append(tet)
    return pack


def scheme(P, min_col=11, min_cells=4):
    ps = primes_upto(P)
    cols = [k for k in range(min_col, N + 1) if all(k % q for q in ps) and N // k >= min_cells]
    used, cubes, detail = set(), 0, []
    for i in range(0, len(cols) - 1, 2):
        k1, k2 = cols[i], cols[i + 1]
        pack = greedy_pack(smooth_upto(N // k2, ps))
        made = 0
        for tet in pack:
            corners = [s * k for k in (k1, k2) for s in tet]
            if len(set(corners)) == 8 and max(corners) <= N and not (set(corners) & used):
                used |= set(corners)
                cubes += 1
                made += 1
        detail.append(f"cols({k1},{k2}) rows<={N//k2}: {len(pack)} tetrads -> {made} cubes")
    return cubes, detail


print(f"N = {N}   (only 61 numbers <= N are 7-smooth, so a reserve of r bases needs r <= 61)")
for P in (3, 5, 7):
    cubes, detail = scheme(P)
    r = 86 - 8 * cubes
    pool = len(smooth_upto(N, primes_upto(P)))
    pool7 = len(smooth_upto(N, primes_upto(7)))
    print(f"\nP = {P}: {cubes} base cubes -> r = 86 - 8*{cubes} = {r}")
    print(f"        {P}-smooth pool <= N: {pool}   (7-smooth pool: {pool7})")
    print(f"        reserve satisfiable with 7-smooth numbers: {r <= pool7}")
    for d in detail[:5]:
        print("         ", d)
