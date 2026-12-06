"""Prototype of the BINARY DESIGN construction (untrusted discovery aid).

Bases: all x <= N = 2n whose odd part k is <= N/4 ("long columns" k*2^i), with the
mod-4 fix n = 2 mod 4: 1 becomes an exponent. (n = 1 mod 4: see ideas.md; not done here.)
A solution is a signed exponent f(x) for every base x (sign = side) such that
  (Z) for every odd k >= 3: sum of f over the column of k is 0,
  (D) sum over all bases of v2(x) * f(x) is 0.
Then prod lhs = prod rhs (column identity: prod (k 2^i)^f = k^{sum f} 2^{sum i f}).

Construction:
  1. L = 3 columns k in (N/8, N/4]: local triple
        k = 1 mod 4: (2k-1) + (2k+3) = 4k+2,   k = 3 mod 4: (2k-3) + (2k+1) = 4k-2.
     (boundary columns where this fails are 'deferred' and get any triple a + b = c.)
  2. Residue groups: odd L >= 5 -> one 5-group (2|3); L = 2 mod 4 -> one 6-group (3|3);
     L = 7 -> one 7-group (3|4) ; L = 11 -> 5 + 6 ; etc.
  3. The rest of each long column: zero-sum 4-blocks (two pairs with equal difference).
  4. Column 1 (powers of 2) is free: it takes whatever is left (its cells are singles).
  5. 2-adic balance: arrangement choices; exact fix with the L = 3 triples.
"""
import sys
import random
from collections import defaultdict


def odd(x):
    while x % 2 == 0:
        x //= 2
    return x


def v2(x):
    c = 0
    while x % 2 == 0:
        x //= 2
        c += 1
    return c


class Fail(Exception):
    pass


def residue_plan(L):
    """sizes of the non-block groups of a column of length L >= 4"""
    r = L % 4
    if r == 0:
        return []
    if r == 1:
        return [5]
    if r == 2:
        return [6]
    if L == 7:
        return [7]
    return [5, 6]


def find_group(avail_sorted, avail_set, size, rng):
    """find a zero-sum signed group of the given size among the smallest available elements
    (plus one or two large partners).  Returns (plus, minus) lists."""
    lo = avail_sorted
    if size == 6:
        # 3|3 among a window of small elements
        W = lo[:14]
        import itertools
        for comb in itertools.combinations(W, 6):
            s = sum(comb)
            if s % 2:
                continue
            for p in itertools.combinations(comb, 3):
                if 2 * sum(p) == s and comb[0] in p:
                    m = [x for x in comb if x not in p]
                    return list(p), m
        return None
    if size == 5:
        # minus = 3 small, plus = 2 large with sum = sum(minus)
        W = lo[:8]
        import itertools
        for m in itertools.combinations(W, 3):
            s = sum(m)
            for u in reversed(lo):
                v = s - u
                if v >= u:
                    break
                if v in avail_set and v not in m and u not in m and v != u:
                    return [u, v], list(m)
        return None
    if size == 7:
        W = lo[:10]
        import itertools
        for m in itertools.combinations(W, 4):
            s = sum(m)
            # 3 large elements summing to s
            big = [x for x in reversed(lo) if x not in m][:60]
            bs = set(big)
            for i, a in enumerate(big):
                for b in big[i + 1:]:
                    c = s - a - b
                    if c < b and c in bs and c not in m:
                        return [a, b, c], list(m)
        return None
    raise ValueError(size)


def build(n, seed=0, verbose=False):
    rng = random.Random(seed)
    N = 2 * n
    if n % 4 == 1:
        raise Fail("n = 1 mod 4 not handled in this prototype")
    cols = defaultdict(list)
    for x in range(1, N + 1):
        if 4 * odd(x) <= N:
            cols[odd(x)].append(x)
    for k in cols:
        cols[k].sort()
    if n % 4 == 2:
        cols[1].remove(1)
    bases = set(x for c in cols.values() for x in c)
    pool = set(range(1, N + 1)) - bases
    assert len(pool) == n == len(bases)
    used = set()
    units = []   # (k, kind, plus, minus)   kind in L3, G5, G6, G7, BLK, C1

    def take(xs):
        for x in xs:
            if x not in pool or x in used:
                raise Fail("take %s" % (xs,))
        used.update(xs)

    L = {k: len(c) for k, c in cols.items()}
    deferred = []
    for k in sorted(cols):
        if k == 1 or L[k] != 3:
            continue
        if k % 4 == 1:
            t = (2 * k - 1, 2 * k + 3, 4 * k + 2)
        else:
            t = (2 * k - 3, 2 * k + 1, 4 * k - 2)
        if all(x in pool and x not in used for x in t):
            take(t)
            units.append((k, "L3", [t[0], t[1]], [t[2]]))
        else:
            deferred.append(k)
    avail = set(pool - used)

    def srt():
        return sorted(avail)

    for k in deferred:
        a_s = srt()
        found = None
        for i, a in enumerate(a_s):
            for b in a_s[i + 1:]:
                if a + b in avail:
                    found = (a, b, a + b)
                    break
                if a + b > N:
                    break
            if found:
                break
        if not found:
            raise Fail("no triple for deferred L3 column %d" % k)
        avail -= set(found)
        units.append((k, "L3", [found[0], found[1]], [found[2]]))
    # residue groups
    block_slots = 0
    for k in sorted(cols, key=lambda k: -L[k]):
        if k == 1 or L[k] <= 3:
            continue
        plan = residue_plan(L[k])
        for size in plan:
            s = srt()
            g = find_group(s, avail, size, rng)
            if g is None:
                raise Fail("no %d-group for column %d" % (size, k))
            p, m = g
            avail -= set(p) | set(m)
            units.append((k, "G%d" % size, p, m))
        nb = (L[k] - sum(plan)) // 4
        for _ in range(nb):
            units.append((k, "BLK", None, None))
            block_slots += 1
    # blocks from the rest; column 1 gets the leftovers
    c1size = L[1]
    s = srt()
    need = 4 * block_slots
    if len(s) != need + c1size:
        raise Fail("count mismatch %d vs %d" % (len(s), need + c1size))
    # pair into dominoes greedily: consecutive in sorted order, grouped by difference
    blocks = []
    rest = list(s)
    leftovers = []
    # greedy: walk sorted list, form dominoes with the next element
    doms = defaultdict(list)
    i = 0
    while i + 1 < len(rest):
        a, b = rest[i], rest[i + 1]
        doms[b - a].append((a, b))
        i += 2
    if i < len(rest):
        leftovers.append(rest[i])
    for d, lst in doms.items():
        while len(lst) >= 2:
            (a, b), (c, e) = lst.pop(), lst.pop()
            blocks.append(([a, e], [b, c]))   # a + e = b + c since b-a = e-c
        for (a, b) in lst:
            leftovers += [a, b]
    # column 1 takes `c1size` leftovers; if more leftovers, break blocks
    while len(leftovers) < c1size:
        p, m = blocks.pop()
        leftovers += p + m
    if len(leftovers) > c1size:
        raise Fail("too many leftovers %d > %d" % (len(leftovers), c1size))
    if len(blocks) < block_slots:
        raise Fail("not enough blocks")
    bi = 0
    final = []
    for (k, kind, p, m) in units:
        if kind == "BLK":
            final.append((k, kind) + blocks[bi])
            bi += 1
        else:
            final.append((k, kind, p, m))
    assert bi == len(blocks), (bi, len(blocks))
    final.append((1, "C1", leftovers, []))
    return assign_positions(n, cols, final, rng)


def assign_positions(n, cols, units, rng):
    """place the groups on positions; then fix the 2-adic balance."""
    # per column, positions are filled in order: residue groups first (lowest positions),
    # then blocks (4 consecutive positions each).
    nxt = defaultdict(int)
    f = {}
    l3 = []
    for (k, kind, p, m) in units:
        if kind == "C1":
            continue
        cells = cols[k]
        sz = len(p) + len(m)
        pos = list(range(nxt[k], nxt[k] + sz))
        nxt[k] += sz
        if kind == "L3":
            l3.append((k, pos, p, m))
            continue
        if kind == "BLK":
            # p = [a, e], m = [b, c], b - a = e - c = d ; twisted order gives small defect
            a, e = p
            b, c = m
            vals = [(a, +1), (b, -1), (c, -1), (e, +1)]
        else:
            vals = [(x, +1) for x in p] + [(x, -1) for x in m]
            rng.shuffle(vals)
        for (x, sgn), q in zip(vals, pos):
            f[cells[q]] = sgn * x
    # column 1 singles: all leftover elements, positions arbitrary, sign free
    c1 = [u for u in units if u[1] == "C1"][0][2]
    cells1 = cols[1]
    assert len(c1) == len(cells1)
    # current defect without L3 triples and column 1
    D = sum(v2(x) * fx for x, fx in f.items())
    # column 1: choose signs greedily to reduce |D| (largest weight first)
    pairs = sorted(zip(cells1, sorted(c1)), key=lambda t: -v2(t[0]) * t[1])
    for x, e in pairs:
        w = v2(x) * e
        if D > 0:
            f[x] = -e
            D -= w
        else:
            f[x] = e
            D += w
    # L3 triples: options for (a, b | c) at positions (p, p+1, p+2): defect values
    # arrangements of f = (s*a, s*b, -s*c) in any order
    import itertools
    opts = []
    for (k, pos, p, m) in l3:
        a, b = p
        c = m[0]
        cand = []
        for sgn in (1, -1):
            for perm in itertools.permutations([(a, sgn), (b, sgn), (c, -sgn)]):
                dd = sum(v2(cols[k][q]) * x * s for (x, s), q in zip(perm, pos))
                cand.append((dd, perm))
        opts.append((k, pos, cand))
    # choose: greedy to keep the running sum small, then exact fix by local search
    choice = []
    for (k, pos, cand) in opts:
        best = min(cand, key=lambda t: abs(D + t[0]))
        choice.append(best)
        D += best[0]
    # exact fix: try changing one or two triples
    if D != 0:
        idx = {}
        for i, (k, pos, cand) in enumerate(opts):
            for dd, perm in cand:
                delta = dd - choice[i][0]
                idx.setdefault(delta, (i, dd, perm))
        if -D in idx:
            i, dd, perm = idx[-D]
            choice[i] = (dd, perm)
            D = 0
        else:
            ok = False
            for i, (k, pos, cand) in enumerate(opts[:400]):
                for dd, perm in cand:
                    delta = dd - choice[i][0]
                    r = -D - delta
                    if r in idx and idx[r][0] != i:
                        j, dd2, perm2 = idx[r]
                        choice[i] = (dd, perm)
                        choice[j] = (dd2, perm2)
                        D = 0
                        ok = True
                        break
                if ok:
                    break
            if not ok:
                raise Fail("2-adic balance not fixed, residual %d" % D)
    for (k, pos, cand), (dd, perm) in zip(opts, choice):
        for (x, s), q in zip(perm, pos):
            f[cols[k][q]] = s * x
    return f


def verify(n, f):
    N = 2 * n
    nums = sorted(list(f.keys()) + [abs(v) for v in f.values()])
    if nums != list(range(1, N + 1)):
        return "not a permutation"
    cs = defaultdict(int)
    D = 0
    for x, fx in f.items():
        if odd(x) > 1:
            cs[odd(x)] += fx
        D += v2(x) * fx
    if any(cs.values()):
        return "column sum"
    if D:
        return "2-adic"
    return "ok"


def verify_bigint(n, f):
    from math import prod
    lhs = prod(x ** e for x, e in f.items() if e > 0)
    rhs = prod(x ** (-e) for x, e in f.items() if e < 0)
    return lhs == rhs


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    bad = 0
    for n in range(lo, hi + 1):
        if n % 4 == 1:
            continue
        try:
            f = build(n)
            r = verify(n, f)
            if r == "ok" and n <= 300:
                r = "ok(bigint)" if verify_bigint(n, f) else "BIGINT MISMATCH"
            if not r.startswith("ok"):
                bad += 1
            print(n, r, flush=True)
        except Fail as e:
            bad += 1
            print(n, "FAIL", e, flush=True)
    print("failures:", bad)
