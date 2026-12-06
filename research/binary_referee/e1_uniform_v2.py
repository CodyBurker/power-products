"""REFEREE ADAPTATION (agent R) of E1's uniform.py to interface v2 (square gadget), minimal edits:
for n = 1 mod 4 choose odd b with 3N/4 < 9b^2 <= N (BSEL = 'max' or 'min'), j = 3b, e = 3b^2;
extra base j^2 = 9b^2 with exponent e, cell 0 of column j carries 2e; the T1 triple a = 3b^2 is
dropped; column j has one cell fewer for groups.  The 3j ghost code is removed.  Everything else is
E1's code unchanged.

E1: a uniform binary design (no search, no repair window).  Untrusted discovery aid.

N = 2n.  E = exponents = odd (N/4, N]  ∪  {x ≡ 2 mod 4} ∩ (N/2, N].
Groups (P | M) with ΣP = ΣM:
  T1  {3a | a, 2a}                 odd a in (N/4, N/3]               (homogeneous: no boundary)
  T2  {s_i + s_{i+h} | s_i, s_{i+h}}  S2 = odd (N/3, N/2], h even      (sum = consecutive V's)
  F   {y, y+4 | x, x+2, 2(y-x)+2}  y = Y-6j (y ≡ 1 mod 6), x = X-4j, v consecutive V's
  dominoes: pairs (x, x+2) of odds, (x, x+4) of odds or of V's; two dominoes of equal
  difference make a quad {a, b+d | a+d, b}; 2 D2 + 1 D4 make a 6-group.
Column demands: L=3 triple, L=4 quad, L=5 five, L>=6: by L mod 4 (0: quads, 1: five+quads,
2: six+quads, 3: triple+quads).  Column 1 takes all junk (it is free in (Z)).
Then (D) by local search (to be replaced by a lemma).
"""
import sys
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


def columns(n):
    N = 2 * n
    cols = defaultdict(list)
    for x in range(1, N + 1):
        if 4 * odd(x) <= N:
            cols[odd(x)].append(x)
    for k in cols:
        cols[k].sort()
    if n % 4 == 2:
        cols[1].remove(1)
    return cols


BSEL = 'max'


def build(n, verbose=False):
    N = 2 * n
    cols = columns(n)
    E = set(range(1, N + 1)) - set(x for c in cols.values() for x in c)
    extra = None
    free = set(E)
    groups = []          # (kind, P, M)

    def take(xs):
        for x in xs:
            if x not in free:
                raise Fail(f"element {x} not free")
            free.discard(x)

    # --- n = 1 mod 4: extra base y = 3j, columns j (L=3) and 3 carry -e
    special = {}
    if n % 4 == 1:
        cands = [b for b in range(1, N, 2) if 36 * b * b > 3 * N and 9 * b * b <= N]
        if not cands:
            raise Fail("no b")
        b = cands[-1] if BSEL == 'max' else cands[0]
        j = 3 * b
        e = 3 * b * b
        extra = j * j
        if j not in cols:
            raise Fail("j not a column")
        take([e, 2 * e, extra])
        special = {'j': j, 'e': e, 'b': b, 'nb': len(cands)}
    # --- demands
    dem = defaultdict(list)    # column -> list of group kinds
    for k, c in cols.items():
        if k == 1:
            continue
        L = len(c)
        if extra and k == special['j']:
            L -= 1       # cell 0 carries the square gadget
        if L == 0:
            continue
        r = L % 4
        if L == 3:
            dem[k] = ['T']
        elif L == 4:
            dem[k] = ['Q']
        elif L == 5:
            dem[k] = ['F']
        else:
            head = {0: [], 1: ['T', 'H'], 2: ['H'], 3: ['T']}[r]
            dem[k] = head + ['Q'] * ((L - 9 * (r == 1) - 6 * (r == 2) - 3 * (r == 3)) // 4)
    need = defaultdict(int)
    for k in dem:
        for g in dem[k]:
            need[g] += 1
    # --- T1
    T1 = []
    for a in range(1, N + 1, 2):
        if 4 * a > N and 3 * a <= N and not (extra and a == special['e']):
            T1.append(a)
    for a in T1:
        take([a, 2 * a, 3 * a])
        groups.append(('T', [3 * a], [a, 2 * a]))
    # --- T2 (long dominoes in S2)
    S2 = [s for s in range(1, N + 1, 2) if 3 * s > N and 2 * s <= N and s in free]
    m = len(S2)
    t2need = max(0, need['T'] - len(T1))
    h = m - t2need          # largest admissible gap: T2 sums sit as high as possible
    if h % 2:
        h -= 1
    if t2need > h:
        raise Fail(f"not enough triples: need {need['T']}, have {len(T1)}+{h}")
    vlow = None
    for i in range(t2need):
        s, s2 = S2[i], S2[i + h]
        take([s, s2, s + s2])
        groups.append(('T', [s + s2], [s, s2]))
        if vlow is None:
            vlow = s + s2
    if vlow is None:
        vlow = 2 * S2[0] + 2 * h if S2 else 3 * N // 4
    # --- coin squares for the 2-adic absorber (E5), at the bottom of V ∩ (2N/3, N]:
    # (1,3)-square {x, x+1, x+3, x+4} (coin 1) and (1,4)-square {x+7, x+8, x+11, x+12} (coin 2),
    # x ≡ 2 mod 4: four consecutive V's x..x+12 and the odds x+1, x+3, x+7, x+11.
    COINX = None
    x = 2 * N // 3 + 1
    while x % 4 != 2:
        x += 1
    for x in range(x, x + 400, 4):
        if all(x + d in free for d in (0, 1, 3, 4, 7, 8, 11, 12)):
            COINX = x
            break
    if COINX is None:
        raise Fail("no coin window")
    x = COINX
    take([x, x + 1, x + 3, x + 4, x + 7, x + 8, x + 11, x + 12])
    groups.append(('Q', [x + 4, x], [x + 3, x + 1]))
    groups.append(('Q', [x + 12, x + 7], [x + 11, x + 8]))
    # --- F (fives)
    J = need['F']
    if J:
        Y = max(y for y in range(1, N + 1) if y % 6 == 1 and y + 4 <= N)
        v0 = vlow - 4
        while v0 not in free:
            v0 -= 4
            if v0 < 0:
                raise Fail("no v0")
        X = Y - (v0 - 2) // 2
        for jj in range(J):
            y, x = Y - 6 * jj, X - 4 * jj
            v = 2 * (y - x) + 2
            if 3 * v <= 2 * N or 2 * x <= N:
                raise Fail("five run leaves its region")
            take([y, y + 4, x, x + 2, v])
            groups.append(('F', [y, y + 4], [x, x + 2, v]))
    # --- n = 1 mod 4 ghost groups (choose e in a free odd run)
    # --- coin squares for the 2-adic absorber (E5): (1,3)-square at x = 2 mod 4 (coin 1) and
    # (1,4)-square at x+7 (coin 2): {x,x+1,x+3,x+4}, {x+7,x+8,x+11,x+12}; x+5, x+9 stay free.
    coins = {'x': COINX}
    # --- dominoes from the rest
    rest = sorted(free)
    used = set()
    D2, D4, single = [], [], []
    fs = set(rest)
    for x in rest:
        if x in used:
            continue
        if x % 2 and x + 2 in fs and x + 2 not in used:
            D2.append(x); used.update((x, x + 2))
        elif x + 4 in fs and x + 4 not in used and (x + 4) % 4 == x % 4 or (
                x % 2 and x + 4 in fs and x + 4 not in used):
            D4.append(x); used.update((x, x + 4))
        else:
            single.append(x); used.add(x)
    # 6-groups: two D2 + one D4: {a+2, b+2, c | a, b, c+4}
    H = need['H']
    if 2 * H > len(D2) or H > len(D4):
        raise Fail("not enough dominoes for 6-groups")
    for i in range(H):
        a, b = D2.pop(), D2.pop()
        c = D4.pop()
        groups.append(('H', [a + 2, b + 2, c], [a, b, c + 4]))
    # quads: pair dominoes i, i+2 inside blocks of four consecutive dominoes of a run (coin 4)
    quads = []
    for D, d in ((D2, 2), (D4, 4)):
        D.sort()
        rem = []
        i = 0
        while i < len(D):
            blk = D[i:i + 4]
            if len(blk) == 4 and all(blk[t + 1] - blk[t] == 2 * d for t in range(3)):
                for p, q in ((blk[0], blk[2]), (blk[1], blk[3])):
                    quads.append(('Q', [p, q + d], [p + d, q]))
                i += 4
            else:
                rem.append(D[i])
                i += 1
        while len(rem) >= 2:
            a, b = rem.pop(), rem.pop()
            quads.append(('Q', [a, b + d], [a + d, b]))
        D[:] = rem
    quads.sort(key=lambda g: -abs(g[1][1] - g[2][1] - g[1][0] + g[2][0]))
    junk = list(single) + [x for a in D2 for x in (a, a + 2)] + [x for a in D4 for x in (a, a + 4)]
    if len(quads) + 2 < need['Q']:
        raise Fail(f"junk too large: {len(junk) + 4 * (need['Q'] - 2 - len(quads))} vs L1")
    while len(quads) + 2 > need['Q']:
        _, P, M = quads.pop()
        junk += P + M
    groups = quads[:0] + groups + quads
    L1 = len(cols[1])
    if len(junk) != L1:
        raise Fail(f"count mismatch junk {len(junk)} L1 {L1}")
    # --- assign groups to columns
    pools = defaultdict(list)
    for g in groups:
        pools[g[0]].append(g)
    assign = {}
    for k in sorted(dem):
        assign[k] = [pools[t].pop() for t in dem[k]]
    if any(pools[t] for t in pools):
        raise Fail("leftover groups " + str({t: len(pools[t]) for t in pools}))
    info = dict(N=N, L1=L1, natjunk=len(single) + 2 * (len(D2) + len(D4)), extra=extra,
                special=special, need=dict(need), T1=len(T1), h=h, coins=coins)
    return cols, assign, junk, extra, special, info


def realize(n, cols, assign, junk, extra, special):
    """signed exponent f(base) for every base; 2-adic balance by greedy + local adjust."""
    N = 2 * n
    f = {}
    D = 0
    # each column: list of (elem, sign) in a chosen order on consecutive positions
    colorder = {}
    for k, gs in assign.items():
        seq = []
        for kind, P, M in gs:
            seq.append([(x, 1) for x in P] + [(x, -1) for x in M])
        colorder[k] = seq
    if extra:
        e = special['e']; j = special['j']
        colorder[j] = [[(e + 6, 1), (e + 2, -1), (e + 4, -1)]]
        colorder.setdefault(3, []).insert(0, [(e + 8, -1), (e + 10, -1), (e + 18, 1)])
        f[extra] = e
    colorder[1] = [[(x, 1) for x in junk]]
    for k, seqs in colorder.items():
        flat = [t for s in seqs for t in s]
        cells = cols[k]
        assert len(flat) == len(cells), (k, len(flat), len(cells))
        for c, (x, s) in zip(cells, flat):
            f[c] = s * x
    return f, colorder


def check(n, f, extra):
    N = 2 * n
    nums = sorted(list(f.keys()) + [abs(v) for v in f.values()])
    if nums != list(range(1, N + 1)):
        return "not a permutation"
    cs = defaultdict(int)
    for x, fx in f.items():
        if x == extra:
            cs[3] += fx
            cs[extra // 3] += fx
        else:
            cs[odd(x)] += fx
    bad = [k for k, v in cs.items() if v and k != 1]
    if bad:
        return f"column sums {bad[:5]}"
    D = sum(v2(x) * fx for x, fx in f.items())
    return f"ok D={D}"


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for n in range(lo, hi + 1):
        try:
            cols, assign, junk, extra, special, info = build(n)
            f, _ = realize(n, cols, assign, junk, extra, special)
            print(n, n % 4, check(n, f, extra), "L1", info['L1'], "natjunk", info['natjunk'])
        except Fail as ex:
            print(n, n % 4, "FAIL", ex)
