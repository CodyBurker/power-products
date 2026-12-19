"""Agent H round 2: fully explicit worked examples in the frame of SYNTHESIS_1 §1-§2.
Frame: E(N) minus one exponent z is cut into zero-sum tiles of sizes 3, 4, 5 (the 4-tiles are
arithmetic-progression quads {x, x+3d | x+d, x+2d}, the 'ladder'); every column k >= 3 is a
stack of whole tiles, column 1 above its cell 1 (levels 1..t) is a stack of whole tiles, z sits
on the cell 1; the 2-adic sum is balanced by (i) choosing a triple's order for parity, (ii)
mirroring the non-ladder tiles greedily, (iii) reading the ladder value that cancels the rest.
Every example is checked exactly against the original statement (products of a^b)."""
import sys, random
from itertools import combinations, permutations, product
from math import prod

def oddpart(x):
    while x % 2 == 0: x //= 2
    return x
def E(N): return [x for x in range(1, N + 1) if 4 * oddpart(x) > N]
def columns(N):
    return {k: [k << i for i in range((N // k).bit_length())] for k in range(1, N // 4 + 1, 2)}
def D(g): return sum(i * x for i, x in enumerate(g))

def signed_versions(S):
    """all sign vectors (first element +) with sum 0"""
    S = list(S); out = []
    for sg in product((1, -1), repeat=len(S) - 1):
        v = [S[0]] + [s * x for s, x in zip(sg, S[1:])]
        if sum(v) == 0: out.append(v)
    return out

def is_apquad(S):
    a = sorted(S); d = a[1] - a[0]
    return a[2] - a[1] == d and a[3] - a[2] == d

def tilings(N, sizes, z, rng, limit=20000):
    """backtracking: cover E(N) - {z} by zero-sum tiles with the given multiset of sizes;
    4-tiles must be AP quads.  Randomised order; yields tilings (list of sets)."""
    elems = [x for x in E(N) if x != z]
    need = dict(sizes)
    tiles = []
    used = set()
    count = [0]
    def rec():
        count[0] += 1
        if count[0] > limit: return None
        free = [x for x in elems if x not in used]
        if not free: return list(tiles)
        x = free[0]
        rest = free[1:]
        sz = [s for s in need if need[s] > 0]; rng.shuffle(sz)
        for s in sz:
            combos = list(combinations(rest, s - 1)); rng.shuffle(combos)
            for c in combos:
                T = (x,) + c
                if s == 4 and not is_apquad(T): continue
                if not signed_versions(T): continue
                if s == 4:  # AP quad: outer vs inner
                    a = sorted(T)
                    if a[0] + a[3] != a[1] + a[2]: continue
                need[s] -= 1; tiles.append(T); used.update(T)
                r = rec()
                if r: return r
                need[s] += 1; tiles.pop(); used.difference_update(T)
        return None
    return rec()

def orders(T):
    """all (order, signs) placements of a zero-sum tile: list of signed sequences"""
    out = set()
    for sv in signed_versions(T):
        for perm in permutations(sv):
            out.add(perm)
            out.add(tuple(-x for x in perm))
    return sorted(out)

def ladder_values(Q):
    a = sorted(Q); x, d = a[0], a[1] - a[0]
    vals = {}
    for perm in orders(Q):
        pos_plus = [i for i, v in enumerate(perm) if v > 0]
        # side pattern + - - + or - + + -  (outer vs inner)
        pat = tuple(1 if v > 0 else -1 for v in perm)
        if pat in ((1, -1, -1, 1), (-1, 1, 1, -1)):
            vals.setdefault(D(perm), perm)
    return vals

def solve(N, z, sizes, colplan, seed):
    rng = random.Random(seed)
    T = tilings(N, sizes, z, rng)
    if not T: return None
    quads = [t for t in T if len(t) == 4]
    others = [t for t in T if len(t) != 4]
    # (i) parity: choose one triple's order so that the total can be even; (ii) greedy mirror;
    # (iii) ladder. Try every parity choice of the first triple and the 'smallest |D|' order
    # of the others.
    base_orders = {}
    for t in others:
        os_ = orders(t)
        best = min(os_, key=lambda o: (abs(D(o)), o))
        base_orders[t] = best
    tri = [t for t in others if len(t) == 3]
    for t0 in tri:
        for o0 in orders(t0):
            chosen = dict(base_orders); chosen[t0] = o0
            # greedy mirror: process by |D| descending, sign against running sum
            run = 0; final = {}
            for t in sorted(others, key=lambda t: -abs(D(chosen[t]))):
                o = chosen[t]
                if (run > 0 and D(o) > 0) or (run < 0 and D(o) < 0):
                    o = tuple(reversed(o))  # mirror negates D
                final[t] = o; run += D(o)
            # ladder: pick values of the quads summing to -run
            lv = [ladder_values(q) for q in quads]
            for combo in product(*[list(v.items()) for v in lv]):
                if sum(c[0] for c in combo) == -run:
                    for q, c in zip(quads, combo): final[q] = c[1]
                    return T, final, run, t0, o0
    return None

def assemble(N, z, final, colplan):
    """colplan: {k: [sizes in order]} ; tiles assigned to columns greedily by size."""
    cols = columns(N)
    pool = {}
    for t, o in final.items(): pool.setdefault(len(t), []).append((t, o))
    fill = {}
    for k in sorted(cols):
        seq = []
        for s in colplan[k]:
            t, o = pool[s].pop(0); seq.append((t, o))
        fill[k] = seq
    lhs, rhs = [], []
    for k, seq in fill.items():
        cells = cols[k]
        if k == 1:
            lhs.append((1, z)); cells = cells[1:]
        flat = [v for _, o in seq for v in o]
        assert len(flat) == len(cells), (k, flat, cells)
        for c, v in zip(cells, flat):
            (lhs if v > 0 else rhs).append((c, abs(v)))
    used = sorted(v for pr in lhs + rhs for v in pr)
    assert used == list(range(1, N + 1))
    ok = prod(a ** b for a, b in lhs) == prod(a ** b for a, b in rhs)
    return fill, lhs, rhs, ok

def report(N, zs, colplan, sizes, seeds=range(30)):
    r = None
    for z in zs:
        for seed in seeds:
            r = solve(N, z, sizes, colplan, seed)
            if r: break
        if r: break
    if not r:
        print(f"N = {N}: no example found"); return
    T, final, run, t0, o0 = r
    fill, lhs, rhs, ok = assemble(N, z, final, colplan)
    print(f"=== N = {N} (n = {N // 2}), free exponent z = {z} on the cell 1 ===")
    for k, seq in fill.items():
        cells = columns(N)[k][1:] if k == 1 else columns(N)[k]
        i = 0
        parts = []
        for t, o in seq:
            kind = "ladder quad" if len(t) == 4 else f"{len(t)}-tile"
            parts.append(f"{kind} {list(o)} (D = {D(o)}) on cells {cells[i:i + len(o)]}")
            i += len(o)
        print(f"  column {k}: " + "; ".join(parts))
    print(f"  parity triple {sorted(t0)} placed as {list(o0)}; greedy mirrored total of the"
          f" non-ladder tiles = {run}; ladder supplies {-run}")
    print(f"  total D = {sum(D(o) for o in final.values())}")
    print("  LHS:", " * ".join(f"{a}^{b}" for a, b in sorted(lhs)))
    print("  RHS:", " * ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    print("  products equal (exact big-integer check):", ok)
    return ok

if __name__ == "__main__":
  ok1 = report(32, E(32), {1: [5], 3: [4], 5: [3], 7: [3]}, {3: 2, 4: 1, 5: 1})
  ok2 = report(64, E(64), {1: [3, 3], 3: [5], 5: [4], 7: [4], 9: [3], 11: [3], 13: [3], 15: [3]},
               {3: 6, 4: 2, 5: 1})
  sys.exit(0 if ok1 and ok2 else 1)
