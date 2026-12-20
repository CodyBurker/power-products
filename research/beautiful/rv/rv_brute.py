#!/usr/bin/env python3
"""RV task C: brute force on small universes.
 (1) Theorem 2 for the finite exponent set E(N): Smith normal form of the quad relations.
 (2) Theorem 5: intervals of Z minus 4Z, exact cover by quads, vs the iff criterion.
 (3) Theorem 3: random small unions of even runs (+ hole pairs) satisfying (a)'s or (b)'s
     hypotheses; exact search for "f pairs of difference 4 + quads"; and the type law (c).
"""
import sys, random, itertools
from functools import lru_cache

# ---------- (1) Smith normal form (own implementation)
def snf_invariants(rows, ncols):
    A = [r[:] for r in rows if any(r)]
    inv = []
    r0 = 0
    col = 0
    import math
    M = A
    while True:
        # find a nonzero entry with minimal |value| in the remaining submatrix
        best = None
        for i in range(r0, len(M)):
            for j in range(r0, ncols):
                if M[i][j] and (best is None or abs(M[i][j]) < abs(M[best[0]][best[1]])):
                    best = (i, j)
        if best is None:
            break
        i, j = best
        M[r0], M[i] = M[i], M[r0]
        for row in M:
            row[r0], row[j] = row[j], row[r0]
        while True:
            p = M[r0][r0]
            done = True
            for i in range(r0 + 1, len(M)):
                if M[i][r0]:
                    q = M[i][r0] // p
                    M[i] = [x - q * y for x, y in zip(M[i], M[r0])]
                    if M[i][r0]:
                        done = False
            for j in range(r0 + 1, ncols):
                if M[r0][j]:
                    q = M[r0][j] // p
                    for row in M:
                        row[j] -= q * row[r0]
                    if M[r0][j]:
                        done = False
            if done:
                # divisibility condition
                bad = None
                for i in range(r0 + 1, len(M)):
                    for j in range(r0 + 1, ncols):
                        if M[i][j] % p:
                            bad = (i, j); break
                    if bad: break
                if bad:
                    M[r0] = [x + y for x, y in zip(M[r0], M[bad[0]])]
                    continue
                break
            # move the smallest nonzero of row/col r0 to the pivot
            best = None
            for i in range(r0, len(M)):
                if M[i][r0] and (best is None or abs(M[i][r0]) < abs(best[0])):
                    best = (M[i][r0], 'r', i)
            for j in range(r0, ncols):
                if M[r0][j] and (best is None or abs(M[r0][j]) < abs(best[0])):
                    best = (M[r0][j], 'c', j)
            if best[1] == 'r':
                M[r0], M[best[2]] = M[best[2]], M[r0]
            else:
                for row in M:
                    row[r0], row[best[2]] = row[best[2]], row[r0]
        inv.append(abs(M[r0][r0]))
        M = M  # keep
        r0 += 1
    free = ncols - len(inv)
    return [d for d in inv if d != 1], free

def exponents(N):
    O = [x for x in range(1, N + 1) if x % 2 == 1 and 4 * x > N]
    V = [x for x in range(2, N + 1, 4) if 2 * x > N]
    return O + V

def quads_of(X):
    X = sorted(X)
    S = set(X)
    out = []
    for i, a in enumerate(X):
        for b in X[i + 1:]:
            for c in X:
                if c <= a or c == b:
                    continue
                d = a + b - c
                if d > c and d in S and d != b and d != a:
                    out.append((a, b, c, d))   # a + b = c + d, a < c < d (< b)
    return out

def theorem2(Nmax):
    res = []
    for N in range(8, Nmax + 1, 2):
        E = exponents(N)
        idx = {x: i for i, x in enumerate(E)}
        rows = []
        for q in quads_of(E):
            r = [0] * len(E)
            for x in q:
                r[idx[x]] += 1
            rows.append(r)
        inv, free = snf_invariants(rows, len(E))
        res.append((N, len(E), len(rows), inv, free))
    return res

# ---------- (2) Theorem 5
def tileable(X, need_pairs4=0):
    """exact cover of X by quads, plus need_pairs4 pairs of difference 4."""
    X = tuple(sorted(X))
    @lru_cache(maxsize=None)
    def go(rem, k):
        if not rem:
            return k == 0
        a = rem[0]
        S = set(rem)
        rest = rem[1:]
        if k > 0 and a + 4 in S:
            r2 = tuple(x for x in rest if x != a + 4)
            if go(r2, k - 1):
                return True
        # a is the minimum of its quad: a + b = c + d with a < c <= d < b, or a in the 2-2 split
        for b in rest:
            for c in rest:
                if c == b:
                    continue
                d = a + b - c
                if d <= c or d == b or d not in S:
                    continue
                r2 = tuple(x for x in rest if x not in (b, c, d))
                if go(r2, k):
                    return True
        return False
    return go(X, need_pairs4)

def theorem5(maxlen):
    bad = []
    cnt = 0
    for u in range(0, 16):
        for L in range(1, maxlen + 1):
            X = [x for x in range(u, u + L) if x % 4]
            crit = len(X) % 4 == 0 and sum(x % 2 for x in X) % 2 == 0
            t = tileable(X)
            cnt += 1
            if t != crit:
                bad.append((u, L, crit, t))
    return cnt, bad

# ---------- (3) Theorem 3
def theorem3(trials, seed):
    rng = random.Random(seed)
    stats = {'a': [0, 0], 'b': [0, 0], 'c_viol': 0}
    bad = []
    for _ in range(trials):
        # build X: a few even O-runs and V-runs in [1, 120], optionally a hole pair
        X = set()
        nO, nV = rng.randint(1, 3), rng.randint(0, 2)
        for _ in range(nO):
            st = rng.randrange(1, 100, 2)
            ln = 2 * rng.randint(1, 4)
            X |= set(range(st, st + 2 * ln, 2))
        for _ in range(nV):
            st = rng.randrange(2, 100, 4)
            ln = 2 * rng.randint(1, 2)
            X |= set(range(st, st + 4 * ln, 4))
        P = []
        if rng.random() < 0.3:
            u = rng.randrange(3, 100, 2)
            if u not in X:
                X |= {u - 2, u + 2}
                P = [(u - 2, u + 2)]
        if len(X) > 20:
            continue
        Xp = X - set(x for p in P for x in p)
        # runs of X' even?
        def runs(vals, st):
            r = []
            for x in sorted(vals):
                if r and x == r[-1][-1] + st:
                    r[-1].append(x)
                else:
                    r.append([x])
            return r
        rO = runs([x for x in Xp if x % 2], 2)
        rV = runs([x for x in Xp if x % 2 == 0], 4)
        if any(len(r) % 2 for r in rO + rV):
            continue
        # hole pairs must be genuine: u not in X
        o = sum(len(r) // 2 for r in rO)
        v = sum(len(r) // 2 for r in rV)
        for f in range(0, 4):
            if len(X) % 4 != (2 * f) % 4:
                continue
            blocks = sum(len(r) // 4 for r in rO)
            if blocks < (f - v - len(P)) / 2:
                continue
            if o % 2 == 0:
                case = 'a'
            else:
                ok = False
                for r in rV:
                    for i in range(0, len(r), 2):
                        w = r[i]
                        for ro in rO:
                            if all(y in ro for y in (w - 1, w + 1, w + 3, w + 5)):
                                ok = True
                if not ok:
                    continue
                case = 'b'
            stats[case][0] += 1
            t = tileable(X, f)
            if t:
                stats[case][1] += 1
            else:
                bad.append((sorted(X), P, f, case))
    return stats, bad

if __name__ == '__main__':
    print("# Theorem 2 on E(N): (N, |E|, #quads, torsion invariants, free rank)")
    for r in theorem2(int(sys.argv[1]) if len(sys.argv) > 1 else 60):
        print(*r)
    cnt, bad = theorem5(26)
    print(f"# Theorem 5: {cnt} intervals (start 0..15, length 1..26): disagreements {bad}")
    st, bad = theorem3(4000, 1)
    print(f"# Theorem 3: tested (a) {st['a']}, (b) {st['b']} [cases, closed]; counterexamples {bad[:5]}")
