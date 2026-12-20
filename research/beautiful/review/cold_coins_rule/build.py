"""Build a Power Products solution for n from the rules of PATH.md alone (cold reading)."""
import sys, math
from collections import Counter

def odd_part(m):
    while m % 2 == 0: m //= 2
    return m

COIN_ORDERS = {0: (1, 0, 3, 2), 6: (1, 3, 0, 2), 8: (0, 1, 2, 3), 10: (0, 2, 1, 3),
               -6: (2, 0, 3, 1), -8: (3, 2, 1, 0), -10: (3, 1, 2, 0)}  # levels of x,x+d,x+2d,x+3d (signs +,-,-,+)

class Tile:
    """members: list of (level, value, sign) ; sign +1 = left when tile side is +1"""
    def __init__(self, kind, members):
        self.kind, self.members, self.side = kind, members, 1
    def D(self):  # torque as written
        return sum(s * l * v for l, v, s in self.members)
    def h(self): return len(self.members)

def build(n, log=print):
    N = 2 * n
    t = N.bit_length() - 1
    bases = [m for m in range(1, N + 1) if 4 * odd_part(m) <= N]
    d = len(bases) - n
    assert d == {0: 0, 1: -1, 2: 1, 3: 0}[n % 4], (d, n % 4)
    Oall = [m for m in range(1, N + 1) if m % 2 and 4 * m > N]
    Vall = [2 * m for m in range(1, n + 1) if m % 2 and 4 * m > N]  # 2*odd, odd in (N/4, N/2]
    sigma = Oall[0]
    extra = []  # fixed powers (base, exp, side)
    col1 = [2 ** j for j in range(t + 1)]
    crumbs_extra = []
    p = None
    usedO, usedV = set(), set()
    if d == 1:
        col1 = col1[:-1]; crumbs_extra.append(2 ** t)
    a0, b0 = sigma, 2 * sigma
    if d == -1:
        p = max(q for q in range(3, N, 2) if q * q < N)
        p2 = p * p
        assert 4 * p2 > N and 8 * p <= N
        extra += [(p2, sigma, 1), (p, 2 * sigma, -1)]
        usedO |= {sigma, p2}; usedV |= {2 * sigma}
        a0 = sigma + 2; b0 = 2 * a0
    # columns k>=3
    cols = {}
    for k in range(3, N // 4 + 1, 2):
        cells = [k * 2 ** j for j in range(t + 1) if k * 2 ** j <= N]
        if k == p: cells = cells[1:]
        cols[k] = cells
    head = {k: len(c) % 4 for k, c in cols.items()}
    T = sum(1 for k in cols if head[k] == 3)
    F = sum(1 for k in cols if head[k] == 1)
    H = sum(1 for k in cols if head[k] == 2)
    assert all(len(c) >= 3 for c in cols.values())
    Delta = 4 * math.ceil(2 * T / 4)
    log(f"n={n} N={N} d={d} T={T} F={F} H={H} Delta={Delta} a0={a0} b0={b0} p={p}")
    triples, fives, sixes = [], [], []
    for i in range(T):
        x = a0 + 2 * i; y = x + Delta; w = b0 + Delta + 4 * i
        assert x + y == w
        triples.append(Tile('tri', [(0, x, 1), (1, w, -1), (2, y, 1)]))
        usedO |= {x, y}; usedV.add(w)
    A = a0 + Delta + 2 * T
    de = a0 + 2 * Delta + 2 * T + 6 * F
    for i in range(F):
        a, b, c = A + 2 * i, A + 2 * F + 2 * i, A + 4 * F + 2 * i
        w = b0 + Delta + 4 * T + 4 * i
        dd = de + 2 * i
        assert a + b + c == dd + w
        fives.append(Tile('five', [(0, a, 1), (1, dd, -1), (2, b, 1), (3, w, -1), (4, c, 1)]))
        usedO |= {a, b, c, dd}; usedV.add(w)
    X = de - 4
    assert 8 * H <= Delta
    for j in range(H):
        v = b0 + 8 * j; u = X - 4 * j; u2 = X - 4 * H - 4 * j
        sixes.append(Tile('six', [(0, v, -1), (1, v + 4, 1), (2, u + 2, -1), (3, u, 1), (4, u2 + 2, -1), (5, u2, 1)]))
        usedO |= {u, u + 2, u2, u2 + 2}; usedV |= {v, v + 4}
    for s in (usedO,):
        assert s <= set(Oall), sorted(s - set(Oall))
    assert usedV <= set(Vall), sorted(usedV - set(Vall))
    # free runs
    def runs(ladder, used):
        out, cur = [], []
        for m in ladder:
            if m in used:
                if cur: out.append(cur); cur = []
            else: cur.append(m)
        if cur: out.append(cur)
        return out
    Oruns, Vruns = runs(Oall, usedO), runs(Vall, usedV)
    log(f"  O runs {[(r[0], r[-1]) for r in Oruns]}  V runs {[(r[0], r[-1]) for r in Vruns]}")
    crumbs = list(crumbs_extra)
    coinsO, coinsV, dquads = [], [], []
    for ladder, rs, coins in (('O', Oruns, coinsO), ('V', Vruns, coinsV)):
        left = []
        for r in rs:
            q = len(r) // 4
            for c in range(q): coins.append(r[4 * c:4 * c + 4])
            rest = r[4 * q:]
            if len(rest) >= 2: left.append(rest[:2])
            if len(rest) % 2 == 1: crumbs.append(rest[-1])
        for c in range(0, len(left) - 1, 2):
            (x, xd), (y, yd) = left[c], left[c + 1]
            dq = Tile('dq', [(0, xd, -1), (1, x, 1), (2, yd, 1), (3, y, -1)])
            assert dq.D() == x + 2 * (xd - x) - y
            dquads.append(dq)
        if len(left) % 2: crumbs += left[-1]
    coins = []
    for c in coinsO + coinsV:
        L = COIN_ORDERS[0]
        coins.append(Tile('coinO' if c[1] - c[0] == 2 else 'coinV', [(L[k], c[k], [1, -1, -1, 1][k]) for k in range(4)]))
    assert all(tl.D() == 0 for tl in coins)
    crumbs.sort(reverse=True)
    log(f"  crumbs {crumbs} (cells {len(col1)})")
    if len(crumbs) > len(col1):
        raise RuntimeError(f"too many crumbs: {len(crumbs)} > {len(col1)}")
    assert (len(col1) - len(crumbs)) % 4 == 0
    crumb_tiles = []
    for j, e in enumerate(crumbs):
        tl = Tile('crumb', [(j, e, 1 if j % 2 == 0 else -1)])  # absolute level j in column 1
        crumb_tiles.append(tl)
    # sides
    for i, tl in enumerate(triples): tl.side = 1 if i % 2 == 0 else -1
    for i, tl in enumerate(fives): tl.side = [1, -1, -1, 1][i % 4]
    for i, tl in enumerate(sixes): tl.side = 1 if i % 2 == 0 else -1
    for i, tl in enumerate(dquads): tl.side = 1 if i % 2 == 0 else -1
    allt = triples + fives + sixes + dquads + coins + crumb_tiles
    R0 = sum(tl.side * tl.D() for tl in allt)
    log(f"  R0={R0}")
    R = R0
    switched = None
    if R0 % 2:
        tl = triples[-1]
        (_, x, _), (_, w, _), (_, y, _) = tl.members
        R -= tl.side * tl.D()
        tl.members = [(0, w, -1), (1, x, 1), (2, y, 1)]
        assert tl.D() == x + 2 * y
        tl.side = 1 if abs(R + tl.D()) < abs(R - tl.D()) else -1
        R += tl.side * tl.D(); switched = tl
    R1 = R
    k = (abs(R1) + Delta) // (2 * Delta) if Delta else 0
    sg = 1 if R1 > 0 else -1
    heavy = [tl for tl in triples if tl is not switched and tl.side == sg]
    assert k <= len(heavy), (k, len(heavy))
    for tl in heavy[:k]:
        tl.side = -tl.side; R -= 2 * sg * Delta
    assert abs(R) <= Delta and R % 2 == 0, R
    log(f"  R1={R1} notes={k} r={R}")
    # change
    r = R; sg = 1 if r > 0 else -1
    a, b = divmod(abs(r), 10)
    pay = [10] * a + {0: [], 2: [8, -6], 4: [10, -6], 6: [6], 8: [8]}[b]
    oc = [tl for tl in coins if tl.kind == 'coinO']
    assert len(pay) <= len(oc), (len(pay), len(oc))
    for tq, tl in zip(pay, oc):
        want = -sg * tq
        vals = sorted(v for _, v, _ in tl.members)
        L = COIN_ORDERS[want]
        tl.members = [(L[i], vals[i], [1, -1, -1, 1][i]) for i in range(4)]
        assert tl.D() == want
        R += want
    assert R == 0 and sum(tl.side * tl.D() for tl in allt) == 0
    # stack: columns k>=3 head then quads; column 1 crumbs then quads
    quads = dquads + coins
    assert all(tl.h() == 4 for tl in quads)
    heads = {3: triples[:], 1: fives[:], 2: sixes[:]}
    powers = [(b_, e, s) for b_, e, s in extra]
    def place(cells, j0, tl):
        for l, v, s in tl.members:
            powers.append((cells[j0 + l], v, s * tl.side))
    qi = 0
    for kk, cells in cols.items():
        j = 0
        if head[kk]:
            tl = heads[head[kk]].pop(); place(cells, 0, tl); j = tl.h()
        while j < len(cells):
            place(cells, j, quads[qi]); qi += 1; j += 4
    for tl in crumb_tiles: place(col1, 0, tl)
    j = len(crumb_tiles)
    while j < len(col1):
        place(col1, j, quads[qi]); qi += 1; j += 4
    assert qi == len(quads), (qi, len(quads))
    return powers

def factor(m):
    f = Counter(); q = 2
    while q * q <= m:
        while m % q == 0: f[q] += 1; m //= q
        q += 1
    if m > 1: f[m] += 1
    return f

def check(n, powers):
    N = 2 * n
    used = [b for b, e, s in powers] + [e for b, e, s in powers]
    assert len(powers) == n
    assert sorted(used) == list(range(1, N + 1)), "numbers not used exactly once"
    bal = Counter()
    for b, e, s in powers:
        for q, k in factor(b).items(): bal[q] += s * k * e
    assert all(v == 0 for v in bal.values()), {q: v for q, v in bal.items() if v}
    if n <= 60:
        Lp = math.prod(b ** e for b, e, s in powers if s > 0); Rp = math.prod(b ** e for b, e, s in powers if s < 0)
        assert Lp == Rp
    return True

if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        try:
            P = build(n)
            check(n, P)
            print(f"  n={n}: VERIFIED ({len(P)} powers)")
            if n == 11:
                print("  L:", " ".join(f"{b}^{e}" for b, e, s in sorted(P) if s > 0))
                print("  R:", " ".join(f"{b}^{e}" for b, e, s in sorted(P) if s < 0))
        except Exception as ex:
            print(f"  n={n}: FAILED: {type(ex).__name__}: {ex}")
