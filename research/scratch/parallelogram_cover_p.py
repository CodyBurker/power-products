"""Scratch: upper bound on bases coverable by column-pure parallelograms, rows = P-smooth numbers.

x <= N is written x = s*k with s P-smooth (row) and k P-rough (column, no prime factor <= P).
Column k has cells R = {P-smooth s <= N/k}. Cells of one column are packed with disjoint
parallelograms {s1,s2,s3,s4}, s1*s4 = s2*s3 (max packing by CP-SAT, cached per N//k).
Column k = 1 is excluded (it is the P-smooth numbers themselves; tiny). Prints covered/N.
This is an upper bound for cube covers whose cubes lie in two columns (twin-column cubes).
"""
import sys
from itertools import combinations

from ortools.sat.python import cp_model


def primes_upto(p):
    return [q for q in range(2, p + 1) if all(q % d for d in range(2, q))]


def smooth_upto(X, ps):
    out = [1]
    for p in ps:
        out = [a * p ** e for a in out for e in range(0, 64) if a * p ** e <= X]
    return sorted(set(out))


def max_pack(R):
    if len(R) < 4:
        return 0
    idx = {s: i for i, s in enumerate(R)}
    paras = set()
    for a, b in combinations(R, 2):
        for c in R:
            if c <= b or (a * b) % c == 0 and False:
                pass
    # parallelograms: s1*s4 = s2*s3 with s1 < s2 < s3 < s4 (s1 smallest, s4 largest)
    prod = {}
    for i, j in combinations(range(len(R)), 2):
        prod.setdefault(R[i] * R[j], []).append((i, j))
    for pairs in prod.values():
        for (i, j), (k, l) in combinations(pairs, 2):
            q = tuple(sorted({i, j, k, l}))
            if len(q) == 4:
                paras.add(q)
    if not paras:
        return 0
    m = cp_model.CpModel()
    x = {q: m.NewBoolVar('') for q in paras}
    for i in range(len(R)):
        m.Add(sum(v for q, v in x.items() if i in q) <= 1)
    m.Maximize(sum(x.values()))
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = 20
    s.parameters.num_workers = 4
    s.Solve(m)
    return 4 * int(s.ObjectiveValue())


def coverage(N, P):
    ps = primes_upto(P)
    cache = {}
    tot = 0
    for k in range(P + 1, N + 1):
        if any(k % p == 0 for p in ps):
            continue
        X = N // k
        if X < 4:
            break
        if X not in cache:
            cache[X] = max_pack(smooth_upto(X, ps))
        tot += cache[X]
    return tot


if __name__ == '__main__':
    N = int(sys.argv[1])
    for P in map(int, sys.argv[2:]):
        c = coverage(N, P)
        print(f"N={N} P={P}: column-pure parallelogram cover <= {c} = {c / N:.3f} N  (need 0.5 N)", flush=True)
