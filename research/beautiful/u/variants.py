#!/usr/bin/env python3
"""Agent U — generality test (UNIFY.md §5): which dilates d·{1..2n} have a power-product split?

Pairs (d·a, d·b), a, b in {1..2n}: the equation  prod (d a)^(d b) [left] = prod (d a)^(d b) [right]
is, prime by prime (eps = +1 left, -1 right):
    for every prime p:   sum eps · b · (v_p(a) + v_p(d)) = 0.
Variants (general model, NO column assumption; exact CP-SAT, every solution re-checked with
integers):
    orig : d = 1
    d2   : d = 2        (the even numbers 2, 4, ..., 4n)
    d3   : d = 3
    bal  : d = a prime > 2n  <=>  original equation AND equal sums of exponents on the two sides
           ("balanced" solution; it solves every dilate at once)
Usage:  python variants.py NMIN NMAX [seconds per instance]   (appends to data/variants.txt)
"""
import sys, time, os
from fractions import Fraction
from ortools.sat.python import cp_model


def vp(x, p):
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def primes_upto(m):
    return [p for p in range(2, m + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def solve(n, variant, tlim=60, workers=2):
    N = 2 * n
    P = primes_upto(N)
    extra = {}  # prime -> v_p(d)
    bal = False
    if variant == "d2":
        extra[2] = 1
    elif variant == "d3":
        extra[3] = 1
    elif variant == "bal":
        bal = True
    m = cp_model.CpModel()
    L, R = {}, {}
    for a in range(1, N + 1):
        for b in range(1, N + 1):
            if a != b:
                L[a, b] = m.NewBoolVar(f"L{a}_{b}")
                R[a, b] = m.NewBoolVar(f"R{a}_{b}")
    for x in range(1, N + 1):
        m.Add(sum(L[x, b] + R[x, b] for b in range(1, N + 1) if b != x) +
              sum(L[a, x] + R[a, x] for a in range(1, N + 1) if a != x) == 1)
    for p in P:
        terms = []
        for (a, b) in L:
            w = (vp(a, p) + extra.get(p, 0)) * b
            if w:
                terms.append(w * (L[a, b] - R[a, b]))
        m.Add(sum(terms) == 0)
    if bal:
        m.Add(sum(b * (L[a, b] - R[a, b]) for (a, b) in L) == 0)
    # symmetry: the pair containing 2n as ... put number N's pair on the left
    m.Add(sum(R[N, b] for b in range(1, N)) + sum(R[a, N] for a in range(1, N)) == 0)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = tlim
    s.parameters.num_search_workers = workers
    st = s.Solve(m)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        left = [(a, b) for (a, b) in L if s.Value(L[a, b])]
        right = [(a, b) for (a, b) in R if s.Value(R[a, b])]
        check(n, variant, left, right)
        return "SAT", left, right
    if st == cp_model.INFEASIBLE:
        return "UNSAT", None, None
    return "UNKNOWN", None, None


def check(n, variant, left, right):
    N = 2 * n
    used = sorted([a for a, b in left + right] + [b for a, b in left + right])
    assert used == list(range(1, N + 1)), "not a partition"
    ds = {"orig": [1], "d2": [2], "d3": [3], "bal": [1, 2, 3, 5, 7, 30, 1009]}[variant]
    for d in ds:
        pl = pr = 1
        for a, b in left:
            pl *= (d * a) ** (d * b)
        for a, b in right:
            pr *= (d * a) ** (d * b)
        assert pl == pr, (variant, d)


if __name__ == "__main__":
    nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
    tlim = float(sys.argv[3]) if len(sys.argv) > 3 else 60
    variants = sys.argv[4].split(",") if len(sys.argv) > 4 else ["orig", "d2", "d3", "bal"]
    os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data"), exist_ok=True)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "variants.txt")
    for n in range(nmin, nmax + 1):
        for var in variants:
            t0 = time.time()
            st, left, right = solve(n, var, tlim)
            line = f"n={n} mod8={n % 8} variant={var} {st} t={time.time() - t0:.1f}s"
            if st == "SAT":
                line += f" L={left} R={right}"
            print(line[:200], flush=True)
            with open(out, "a") as f:
                f.write(line + "\n")
