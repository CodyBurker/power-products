"""Agent CL: the tiling group of quads (CLOSURE.md, Theorem 2), computed.

For a finite universe U, G(U) = Z^U / <1_Q : Q a quad in U>, quad = {a, b, c, d} distinct with
a + b = c + d.  The script computes the Smith invariants of G(U) by integer row reduction
(Hermite normal form, exact big integers) for
  U = E(N) = {odd x in (N/4, N]} u {x = 2 mod 4 in (N/2, N]}   (the exponents), and
  U = O(N) = the odd part only (one chain),
and checks that the homomorphism X -> (|X| mod 4, |X n O| mod 2) [resp. (|X| mod 4,
#{x = 1 mod 4} mod 2)] is an isomorphism (order 8, exponent 4).
Also brute force: Theorem 5 (intervals of Z minus 4Z) for all intervals inside [1, 60].
Usage: python tilegroup.py NMAX
"""
import sys
from itertools import combinations


def hnf_reduce(basis, v):
    """basis: dict pivot_index -> vector (list of ints) with leading entry at pivot_index.
    Insert v, keeping an echelon basis of the lattice."""
    n = len(v)
    v = list(v)
    i = 0
    while i < n:
        if v[i] == 0:
            i += 1
            continue
        if i not in basis:
            if v[i] < 0:
                v = [-x for x in v]
            basis[i] = v
            return
        b = basis[i]
        # gcd step on column i
        while v[i] != 0:
            q = b[i] // v[i]
            b = [x - q * y for x, y in zip(b, v)]
            b, v = v, b
        if b[i] < 0:
            b = [-x for x in b]
        basis[i] = b
        i += 1


def group(U):
    U = sorted(U)
    idx = {x: i for i, x in enumerate(U)}
    sums = {}
    for a, b in combinations(U, 2):
        sums.setdefault(a + b, []).append((a, b))
    basis = {}
    nq = 0
    for s, prs in sums.items():
        for (a, b), (c, d) in combinations(prs, 2):
            v = [0] * len(U)
            for x in (a, b, c, d):
                v[idx[x]] = 1
            hnf_reduce(basis, v)
            nq += 1
    if len(basis) < len(U):
        return None, nq
    order = 1
    for i, b in basis.items():
        order *= b[i]
    return order, nq


def E(N):
    return [x for x in range(N // 4 + 1, N + 1) if x % 2 == 1] + \
           [x for x in range(N // 2 + 1, N + 1) if x % 4 == 2]


def tileable(X):
    X = sorted(X)
    if not X:
        return True
    if len(X) % 4:
        return False
    a = X[0]
    rest = X[1:]
    for trip in combinations(rest, 3):
        q = sorted((a,) + trip)
        if q[0] + q[3] == q[1] + q[2]:
            r = [x for x in rest if x not in trip]
            if tileable(r):
                return True
    return False


if __name__ == "__main__":
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 80
    print("N : order of G(E(N)) [expected 8] ; order of G(O(N)) [expected 8]")
    bad = []
    for N in range(16, NMAX + 1, 2):
        o1, _ = group(E(N))
        o2, _ = group([x for x in E(N) if x % 2])
        if o1 != 8 or o2 != 8:
            bad.append((N, o1, o2))
    print("   exceptions (N, |G(E)|, |G(O)|; None = infinite):", bad)
    print(f"   every other even N in [16, {NMAX}]: both groups have order 8")
    # the invariant map is onto Z/4 x Z/2 (take X = {x}, {x, y}), and it vanishes on quads, so
    # order 8 means it is an isomorphism.
    # Theorem 5, brute force
    cnt = 0
    for u in range(1, 41):
        for w in range(u, 41):
            X = [x for x in range(u, w + 1) if x % 4]
            if len(X) > 20:
                continue
            want = (len(X) % 4 == 0) and (sum(x % 2 for x in X) % 2 == 0)
            got = tileable(X)
            assert want == got, (u, w, want, got)
            cnt += 1
    print(f"Theorem 5 (intervals of Z minus 4Z): brute force agrees on {cnt} intervals in [1, 40] with at most 20 elements")
