"""Agent H: running example for the explainer.

1. All binary designs for n = 8 (N = 16): column 3 = (3, 6, 12) takes a zero-sum triple,
   column 1 = (1, 2, 4, 8, 16) takes the other five exponents one per cell, total 2-adic
   torque D = 0.  We count them and print a few.
2. A binary design for N = 32 (n = 16) found by brute force (first one in a fixed order that
   prefers 'textbook' triples a + b = c placed as (a, -c, b)).
3. Doubling N = 32 -> 64 -> 128 -> 256: split every tile (S2), move the column-1 children
   (top-bit repair: two copies of column 1 = new column 1 + column 3), rebalance the torque by
   flipping tiles / ordering column 1.  Everything is verified by exact big-integer products.

Run: python3 running_example.py   (a few seconds)
"""
from itertools import permutations, product, combinations
from math import prod
import sys


def oddpart(x):
    while x % 2 == 0:
        x //= 2
    return x


def v2(x):
    return (x & -x).bit_length() - 1


def E(N):
    return [x for x in range(1, N + 1) if 4 * oddpart(x) > N]


def columns(N):
    return {k: [k << i for i in range((N // k).bit_length())] for k in range(1, N // 4 + 1, 2)}


def d_of(x):
    return 1 if x % 2 else 2


def torque(g):
    return sum(i * x for i, x in enumerate(g))


def to_solution(N, colfill):
    """colfill: {k: list of signed exponents, one per cell of column k}. Returns (lhs, rhs)."""
    lhs, rhs = [], []
    for k, ex in colfill.items():
        cells = columns(N)[k]
        assert len(ex) == len(cells), (k, ex)
        for c, e in zip(cells, ex):
            (lhs if e > 0 else rhs).append((c, abs(e)))
    return lhs, rhs


def verify(N, colfill):
    lhs, rhs = to_solution(N, colfill)
    used = sorted(v for pr in lhs + rhs for v in pr)
    assert used == list(range(1, N + 1)), "not a partition of 1..N"
    for k, ex in colfill.items():
        if k > 1:
            assert sum(ex) == 0, ("column not zero-sum", k)
    assert prod(a ** b for a, b in lhs) == prod(a ** b for a, b in rhs), "products differ"
    return lhs, rhs


def show(N, colfill, title):
    print(f"--- {title}: N = {N}, n = {N // 2}")
    cols = columns(N)
    for k in sorted(cols):
        cells = cols[k]
        print(f"  column {k:>3}: " + "  ".join(f"{c}^{'+' if e > 0 else '-'}{abs(e)}"
                                             for c, e in zip(cells, colfill[k])))
    lhs, rhs = verify(N, colfill)
    D = sum(v2(c) * (e if s else -e) for s, side in ((1, lhs), (0, rhs)) for c, e in side)
    print(f"  verified: products equal (exact), torque D = {D}")
    print("  LHS: " + " * ".join(f"{a}^{b}" for a, b in sorted(lhs)))
    print("  RHS: " + " * ".join(f"{a}^{b}" for a, b in sorted(rhs)))


# ------------------------------------------------------------------ 1. n = 8
def designs_16():
    N = 16
    ex = E(N)  # 5 7 9 11 13 15 10 14
    sols = []
    for a, b in combinations(ex, 2):
        c = a + b
        if c not in ex:
            continue
        rest = [x for x in ex if x not in (a, b, c)]
        for order in set(permutations([a, b, -c])):
            for flip in (1, -1):
                tri = [flip * x for x in order]
                T = torque(tri)
                for perm in permutations(rest):
                    for sg in product((1, -1), repeat=5):
                        if sg[0] == -1 and False:
                            pass
                        col1 = [s * x for s, x in zip(sg, perm)]
                        if T + torque(col1) == 0:
                            sols.append({3: tri, 1: col1})
    return sols


sols = designs_16()
# a solution and its mirror image (all signs flipped) are the same split into sides
print(f"n = 8: {len(sols)} binary designs with signs (= {len(sols) // 2} up to swapping the two sides)")
triples = sorted({tuple(sorted(abs(x) for x in s[3])) for s in sols})
print("  triples that occur in column 3:", triples)
# a pretty one: triple 5 + 10 = 15 in the order (5, -15, 10)
pretty = [s for s in sols if s[3] == [5, -15, 10]]
pretty.sort(key=lambda s: [abs(x) for x in s[1]])
show(16, pretty[0], "n = 8 (one design with the triple 5 + 10 = 15)")


# ------------------------------------------------------------------ 2. N = 32
def design_32():
    N = 32
    ex = E(N)
    exs = set(ex)
    tri = [(a, b, a + b) for a, b in combinations(ex, 2) if a + b in exs]
    quads = [(p, q, r, s) for p, q, r, s in combinations(ex, 4)
             for (A, B, C, Dd) in [(p, q, r, s)] if False]
    # quads: {w, z | x, y} with w + z = x + y, placed (w, -x, -y, z) or any order with signs
    qs = []
    for c4 in combinations(ex, 4):
        for sg in product((1, -1), repeat=3):
            sgs = (1,) + sg
            if sum(s * x for s, x in zip(sgs, c4)) == 0:
                qs.append(tuple(s * x for s, x in zip(sgs, c4)))
    for (a1, b1, c1), (a2, b2, c2) in combinations(tri, 2):
        used = {a1, b1, c1, a2, b2, c2}
        if len(used) < 6:
            continue
        for q in qs:
            if used & {abs(x) for x in q}:
                continue
            rest = [x for x in ex if x not in used and x not in {abs(y) for y in q}]
            t5 = [a1, -c1, b1]
            t7 = [a2, -c2, b2]
            for qo in permutations(q):
                qo = list(qo)
                base = torque(t5), torque(t7), torque(qo)
                for f in product((1, -1), repeat=3):
                    T = sum(x * y for x, y in zip(f, base))
                    for perm in permutations(sorted(rest)):
                        for sg in product((1, -1), repeat=6):
                            col1 = [s * x for s, x in zip(sg, perm)]
                            if T + torque(col1) == 0:
                                yield {5: [f[0] * x for x in t5], 7: [f[1] * x for x in t7],
                                        3: [f[2] * x for x in qo], 1: col1}


first = next(design_32())
show(32, first, "n = 16 (first design found)")
kids_parity = sorted({abs(x) % 4 for x in first[1]})
print(f"  column-1 exponents mod 4: {kids_parity}; all their children are odd, so the length-5 "
      "column 3 at N = 64 cannot be filled from them (a zero-sum group of 5 odd numbers is impossible)")

# ------------------------------------------------------------------ 3. doubling 2^t -> 2^(t+1)
def split_tile(g):
    """S2: signs eps with sum s_i eps_i d_i = 0; returns the two children (same order)."""
    for eps in product((1, -1), repeat=len(g)):
        if sum((1 if x > 0 else -1) * e * d_of(abs(x)) for x, e in zip(g, eps)) == 0:
            hp = [(1 if x > 0 else -1) * (2 * abs(x) + e * d_of(abs(x))) for x, e in zip(g, eps)]
            hm = [(1 if x > 0 else -1) * (2 * abs(x) - e * d_of(abs(x))) for x, e in zip(g, eps)]
            return hp, hm
    raise ValueError("no split")


def balance(vals):
    """signs s_i = +-1 with sum s_i v_i = 0 (DP over reachable sums), or None."""
    reach = {0: None}
    hist = []
    for v in vals:
        nxt = {}
        for t in reach:
            for s in (1, -1):
                if t + s * v not in nxt:
                    nxt[t + s * v] = (t, s)
        hist.append(nxt)
        reach = nxt
    if 0 not in reach:
        return None
    signs, t = [], 0
    for nxt in reversed(hist):
        p, s = nxt[t]
        signs.append(s)
        t = p
    return signs[::-1]


def double_pow2(N, fill, need_even=False):
    """N = 2^t. Columns at 2N: k -> children go to the two columns of 2N with the same length
    (pairing: column k of length L at N gives two tiles for two columns of length L at 2N),
    except column 1 whose 2(t+1) children (singles) feed column 1 (t+2 cells) and column 3
    (t cells, zero-sum)."""
    M = 2 * N
    colsN, colsM = columns(N), columns(M)
    bylen = {}
    for k in sorted(colsM):
        if k in (1, 3):
            continue
        bylen.setdefault(len(colsM[k]), []).append(k)
    new = {}
    for k in sorted(colsN):
        if k == 1:
            continue
        hp, hm = split_tile(fill[k])
        L = len(colsN[k])
        k1, k2 = bylen[L].pop(0), bylen[L].pop(0)
        new[k1], new[k2] = hp, hm
    assert all(not v for v in bylen.values())
    kids = []
    for x in fill[1]:
        a = abs(x)
        kids += [2 * a - d_of(a), 2 * a + d_of(a)]
    t = len(colsM[3])
    T0 = [torque(new[k]) for k in sorted(new)]
    best = None
    for sub in combinations(sorted(kids), t):
        for sg in product((1, -1), repeat=t - 1):
            sgs = (1,) + sg
            if sum(s * x for s, x in zip(sgs, sub)) != 0:
                continue
            col3 = [s * x for s, x in zip(sgs, sub)]
            rest = sorted(set(kids) - set(sub))
            # torque: flips of inherited tiles, column 3 tile, column 1 singles in increasing order
            # with free signs.  Search signs only (order fixed increasing) for a clean picture.
            tiles = T0 + [torque(col3)]
            vals = tiles + [i * x for i, x in enumerate(rest)]
            sg = balance(vals)
            if sg is None:
                continue
            if need_even and all(x % 4 == 1 or x % 4 == 3 for x in rest):
                continue
            f, sg1 = sg[:len(tiles)], sg[len(tiles):]
            out = {k: [f[j] * x for x in new[k]] for j, k in enumerate(sorted(new))}
            out[3] = [f[-1] * x for x in col3]
            out[1] = [s * x for s, x in zip(sg1, rest)]
            yield out, sub


# Find a design at 32 whose doubling chain survives three steps with the pure top-bit repair.
# DFS; a column 1 with only odd exponents cannot feed an odd-length column 3 one step later.
def dfs(N, fill, depth, seq):
    if depth == 0:
        return seq
    nxt_len = len(columns(4 * N)[3])
    for nf, sub in double_pow2(N, fill, need_even=(depth > 1 and nxt_len % 2 == 1)):
        r = dfs(2 * N, nf, depth - 1, seq + [nf])
        if r:
            return r
    return None


chain, tried, seen = None, 0, set()
for d32 in design_32():
    key = tuple(sorted(abs(x) for x in d32[1]))
    if key in seen or all(abs(x) % 2 == 1 for x in d32[1]):
        continue
    seen.add(key)
    tried += 1
    chain = dfs(32, d32, 3, [d32])
    if chain or tried > 200:
        break
print(f"\nsearched {tried} column-1 contents at N=32 having an even exponent")

if chain:
    show(32, chain[0], "n = 16, start of a doubling chain")
    N = 32
    for nf in chain[1:]:
        print(f"\nDoubling {N} -> {2 * N}: all tiles split (S2); new column 3 = {nf[3]} "
              "(children of column-1 exponents)")
        show(2 * N, nf, f"n = {N}")
        N *= 2
