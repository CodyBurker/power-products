"""Agent N: an independent re-implementation of the selected construction
(layout: CL's CLOSURE.md section 4.1 = G's Tiling v3.0 layout with the three slides;
packing by height mod 4; balance by parity switch + greedy + bank of AP quads).

Written from the papers, not copied from closure.py / tiling3.py.  It never searches: every
choice is a rule; a violated obligation raises Fail.  The result is checked against the ORIGINAL
statement (1..2n each used once; the two products are equal as exact integers, compared prime by
prime AND, with --big, as Python big integers).

Usage:
    build.py N                  build n = N, verify, print the layout summary
    build.py LO HI              sweep, one line per failure, summary at the end
    build.py N --full           also print every pair
"""
import sys
from math import isqrt


class Fail(Exception):
    pass


def oddpart(x):
    while x % 2 == 0:
        x //= 2
    return x


def v2(x):
    k = 0
    while x % 2 == 0:
        x //= 2
        k += 1
    return k


def runs_of(xs, step):
    """Maximal runs (lo, hi) of a set with the given step."""
    xs = sorted(xs)
    out = []
    for x in xs:
        if out and x == out[-1][1] + step:
            out[-1][1] = x
        else:
            out.append([x, x])
    return [tuple(r) for r in out]


def torque(tile, levels=None):
    """tile = list of (exponent, sign) from the bottom cell upwards; D = sum offset*sign*exponent."""
    if levels is not None:
        return sum(l * s * e for l, (e, s) in zip(levels, tile))
    return sum(j * s * e for j, (e, s) in enumerate(tile))


def tq(it):
    return torque(it['tile'], it.get('levels'))


def build(n, free6=False, sq="old", pick="S", one="old", zrule="table"):
    """free6=False: the selected construction (sixes = 8-windows, slide (t)).
    free6=True: Agent N's proposal P1 -- no six block and no slide (t); a six is one V-domino
    against two consecutive O-dominoes (4 = 2 + 2), taken from the free set after the closure."""
    N = 2 * n
    r8 = n % 8
    eps = 1 if n % 4 == 1 else 0          # one base short: the square
    coin = eps and sq == "coin"           # C6: the square eats a coin (no hole, no V, no shift)
    eps0 = eps                            # the class
    if coin:
        eps = 0                           # the layout formulas are those of an exact class
    iota = 1 if r8 == 2 else 0            # one base too many: 1 is an exponent in {1, N-2 | N-1}
    two = 1 if (n % 4 == 2 and one == "two") else 0   # C6: 2 is an exponent in {x, 2 | x+2}
    if two:
        iota = 0
    t = N.bit_length() - 1                # 2^t <= N
    # ---------------- the board: columns of odd part k with at least 3 cells
    cols = {}
    for k in range(1, N // 4 + 1, 2):
        col = []
        x = k
        while x <= N:
            col.append(x)
            x *= 2
        cols[k] = col
    exps = set(x for x in range(1, N + 1) if 4 * oddpart(x) > N)
    fixed = []                            # pairs outside the tiles: (base, exponent, side)
    cols[1] = cols[1][1:]                 # the cell 1 is not tiled
    if two:
        cols[1] = cols[1][1:]             # the cell 2 is an exponent
    if r8 == 6 and not two:               # one base too many, and 1 cannot be inside a tile:
        top = cols[1].pop()               # the top power of two becomes the exponent of 1
        fixed.append((1, top, +1))
    sigma = N // 4 + 1 + (N // 4) % 2     # least odd > N/4
    tau = n - 1 + n % 2                   # greatest odd <= N/2
    S = (tau - sigma) // 2 + 1
    p = None
    if eps0:
        if pick == "S":
            p = isqrt(N // 2)
        elif pick == "top":
            p = isqrt(N - 7)
        else:                             # pick = (num, den): largest odd p with p^2 <= N*num/den
            p = isqrt(N * pick[0] // pick[1])
        if p % 2 == 0:
            p -= 1                        # largest odd p with p^2 <= N/2   (or <= N - 7)
        if 4 * p * p <= N:
            raise Fail("square: p^2 <= N/4")
        if coin:
            sqcells = cols[p][:2]
            cols[p] = cols[p][2:]         # the cells p, 2p carry e -+ 2, outside the tiles
        else:
            cols[p] = cols[p][1:]         # the cell p carries 2e, outside the tiles
    L = {k: len(c) for k, c in cols.items()}
    if min(L.values()) < 3:
        raise Fail("a column has fewer than 3 usable cells")
    m = sum(1 for k in L if L[k] % 2 == 1)
    F = sum(1 for k in L if L[k] % 4 == 1)
    H = sum(1 for k in L if L[k] % 4 == 2)
    mm = m - iota - two
    # ---------------- slide (h): R1 = the free run of S gets the parity eps
    h = (S - mm - eps - eps) % 2
    c = S - mm - eps - h - 2 * iota
    a = mm - c
    if c < 1 or a < F or F < 0:
        raise Fail(f"counts: a={a} c={c} F={F}")
    free = set(exps)

    def take(xs, what):
        for x in xs:
            if x not in free:
                raise Fail(f"{what}: {x} is not available")
            free.discard(x)

    triples, fives_stub, sixes = [], [], []
    # ---------------- fold (A-run): s_i + v_i = b_i, s up, v down, b down; s + b constant
    for i in range(a):
        s, v = sigma + 2 * i, 2 * sigma + 4 * (a - 1 - i)
        if i < F:
            take([s, v, s + v + 4], "five")
            fives_stub.append((s, v, s + v + 4))
        else:
            take([s, v, s + v], "fold")
            triples.append(('fold', [(s, +1), (s + v, -1), (v, +1)]))     # torque v - s
    # ---------------- slide (C-run): s'_j + b'_j = v'_j, all up; b' - s' constant
    vtop = 2 * tau - 4 * iota
    for j in range(c):
        b, v = tau + 2 + 2 * h + 2 * j, vtop - 4 * (c - 1 - j)
        take([v - b, b, v], "slide")
        triples.append(('slide', [(v - b, +1), (v, -1), (b, +1)]))        # torque b - s'
    # ---------------- sixes: 8-windows; slide (t): the block starts in the class of b_low mod 4
    x0 = 2 * sigma + 4 * a + 4 * eps
    b_low = 3 * sigma + 2 * a - 2
    y0 = x0 - 1 if (x0 - 1 - b_low) % 4 == 0 else x0 - 3
    for k in range(0 if free6 else H):
        y = y0 + 8 * k
        if y % 4 == 1:    # (y+1) + (y+2) + (y+6) = y + (y+4) + (y+5)
            take([y, y + 1, y + 2, y + 4, y + 5, y + 6], "six")
            sixes.append([(y + 2, +1), (y, -1), (y + 4, -1), (y + 6, +1), (y + 1, +1), (y + 5, -1)])
        else:             # y + (y+4) + (y+7) = (y+2) + (y+3) + (y+6)
            take([y, y + 2, y + 3, y + 4, y + 6, y + 7], "six")
            sixes.append([(y, +1), (y + 2, -1), (y + 3, -1), (y + 4, +1), (y + 7, +1), (y + 6, -1)])
    # ---------------- the square (eps): (p^2)^e = p^(2e)
    if eps:
        e = sigma + 2 * a
        take([e, 2 * e, p * p], "square")
        fixed.append((p * p, e, +1))
        fixed.append((p, 2 * e, -1))
    # ---------------- the number 1 as an exponent (iota): slide (top)
    if iota:
        take([N - 2, N - 1], "1-triple")
        triples.append(('one', [(1, +1), (N - 1, -1), (N - 2, +1)]))
    # ---------------- the loose exponent z on the cell 1: slide (top)
    z = None
    if zrule == "shed":
        # C6: the top run of each track gives up its top member iff it is odd
        RO_ = runs_of([x for x in free if x % 2], 2)
        RV_ = runs_of([x for x in free if x % 2 == 0], 4)
        shed = []
        for (lo_, hi_), st in ((RO_[-1], 2), (RV_[-1], 4)):
            if ((hi_ - lo_) // st + 1) % 2:
                shed.append(hi_)
        info_shed = shed
        if two or not (iota or r8 == 6):
            if len(shed) != 1:
                raise Fail(f"shed law: {shed}")
            z = shed[0]
        else:                              # old gadgets: T1 has taken both tops, P2 none
            if shed:
                raise Fail(f"shed law (old gadgets): {shed}")
    elif r8 in (1, 4, 7):
        z = N - 1
    elif r8 in (0, 3, 5):
        z = max(x for x in free if x % 2 == 0)
    if z is not None:
        take([z], "z")
        fixed.append((1, z, +1))
    sqitem = None
    if two:
        x2 = max(x for x in free if x % 2)
        take([x2 - 2, x2], "2-triple")
        triples.append(('two', [(x2 - 2, +1), (x2, -1), (2, +1)]))
    # ---------------- closure: every free run is even; dominoes; hole pair; window quad
    info = dict(n=n, N=N, r8=r8, sigma=sigma, tau=tau, S=S, m=m, F=F, H=H, a=a, c=c, h=h,
                six_shift=x0 - y0, p=p, z=z, heights=dict(L))
    pairs4_special = []
    if eps:
        q = p * p
        if q - 2 in free and q + 2 in free:
            left = [r for r in runs_of([x for x in free if x % 2], 2) if r[1] == q - 2][0]
            if ((left[1] - left[0]) // 2 + 1) % 2 == 1:
                take([q - 2, q + 2], "hole pair")
                pairs4_special.append((q - 2, q + 2))
    RO = runs_of([x for x in free if x % 2], 2)
    RV = runs_of([x for x in free if x % 2 == 0], 4)
    info['free_O'] = [(lo, hi, (hi - lo) // 2 + 1) for lo, hi in RO]
    info['free_V'] = [(lo, hi, (hi - lo) // 4 + 1) for lo, hi in RV]
    info['hole_pair'] = pairs4_special[:]
    dom2, dom4 = [], []
    for step, R, out in ((2, RO, dom2), (4, RV, dom4)):
        for lo, hi in R:
            length = (hi - lo) // step + 1
            if length % 2:
                raise Fail(f"free run [{lo}..{hi}] (step {step}) has odd length {length}")
            for i in range(0, length, 2):
                out.append((lo + step * i, lo + step * (i + 1)))
    window = None
    mixed = []                 # the two pairs of the window quad (difference 1 each)
    if len(dom2) % 2 == 1:
        if not dom4:
            raise Fail("window quad: no V-domino")
        w = dom4[0][0]
        if (w + 1, w + 3) in dom2:
            dom2.remove((w + 1, w + 3))
            mixed = [(w, w + 1), (w + 3, w + 4)]
        elif (w - 1, w + 1) in dom2 and (w + 3, w + 5) in dom2:
            dom2.remove((w - 1, w + 1))
            dom2.remove((w + 3, w + 5))
            dom2.append((w + 1, w + 3))
            mixed = [(w - 1, w), (w + 4, w + 5)]
        else:
            raise Fail("window quad: the O-pair around the bottom V-domino is not free")
        dom4 = dom4[1:]
        window = (mixed[0], mixed[1])
    info['window'] = window
    dom2.sort()
    if coin:
        q = p * p
        if (q, q + 2) in dom2 and (q + 4, q + 6) in dom2:
            dom2.remove((q, q + 2)); dom2.remove((q + 4, q + 6))
            f, e, g = q + 2, q + 4, q + 6
        elif (q - 2, q) in dom2 and (q - 6, q - 4) in dom2:
            dom2.remove((q - 2, q)); dom2.remove((q - 6, q - 4))
            f, e, g = q - 6, q - 4, q - 2
        else:
            raise Fail("coin square: the two dominoes at p^2 are not free")
        # (p^2)^e * 2^g = p^f * (2p)^g ;  torque -g (the larger exponent on 2p)
        sqitem = dict(kind='square', cells=[q] + sqcells, levels=[0, 0, 1],
                      tile=[(e, +1), (f, -1), (g, -1)])
        info['square'] = (q, e, f, g)
    if free6:
        # a six = the V-domino {w, w+4} against the two O-dominoes {x, x+2}, {x+4, x+6}:
        # (w+4) + x + (x+4) = w + (x+2) + (x+6).  V-dominoes from the bottom of W, O-blocks from
        # the top of the free O-run that lies under W.
        if len(dom4) < H:
            raise Fail("free sixes: not enough V-dominoes")
        lo23 = [r for r in RO if r[0] <= x0 + 1 <= r[1]]
        if not lo23:
            raise Fail("free sixes: no O-run under W")
        top = lo23[0][1]
        for k in range(H):
            w = dom4[k][0]
            x = top - 6 - 8 * k
            if (x, x + 2) not in dom2 or (x + 4, x + 6) not in dom2:
                raise Fail("free sixes: O-block not available")
            dom2.remove((x, x + 2))
            dom2.remove((x + 4, x + 6))
            sixes.append([(x, +1), (x + 2, -1), (w + 4, +1), (w, -1), (x + 6, -1), (x + 4, +1)])
        dom4 = dom4[H:]
    # ---------------- the fives take F pairs of difference 4
    d4 = pairs4_special + dom4
    recut = 0
    i = len(dom2) - 2
    while len(d4) < F:
        # re-cut two consecutive O-dominoes {x,x+2},{x+4,x+6} into {x,x+4},{x+2,x+6}, from the top
        while i >= 0 and dom2[i + 1][0] != dom2[i][0] + 4:
            i -= 1
        if i < 0:
            raise Fail("fives: not enough pairs of difference 4")
        x = dom2[i][0]
        del dom2[i:i + 2]
        d4 += [(x, x + 4), (x + 2, x + 6)]
        recut += 1
        i -= 2
    info['recut'] = recut
    if len(d4) < F:
        raise Fail("fives: not enough pairs of difference 4")
    fives = []
    for (s, v, b4), (x, x4) in zip(fives_stub, d4):
        fives.append([(x4, +1), (x, -1), (s, +1), (b4, -1), (v, +1)])
    d4 = d4[F:]
    quads = []       # (pair, pair) with equal differences
    for lst in (sorted(dom2), sorted(d4), mixed):
        if len(lst) % 2:
            raise Fail("an odd number of pairs of one difference")
        for i in range(0, len(lst), 2):
            quads.append((lst[i], lst[i + 1]))
    # ---------------- packing: head tile by height mod 4, then quads
    heads = {3: [tile for _, tile in triples], 1: fives, 2: sixes}
    counts = {3: len(heads[3]), 1: len(heads[1]), 2: len(heads[2])}
    need = {r: sum(1 for k in L if L[k] % 4 == r) for r in (1, 2, 3)}
    if counts != need:
        raise Fail(f"inventory {counts} != demand {need}")
    items = []       # dict(col, level0, tile, kind)
    qi = 0
    bank = []
    for k in sorted(L, key=lambda k: (-L[k], k)):
        pos = 0
        if L[k] % 4:
            tile = heads[L[k] % 4].pop()
            items.append(dict(col=k, pos=0, tile=tile, kind={3: 'triple', 1: 'five', 2: 'six'}[L[k] % 4]))
            pos = len(tile)
        while pos < L[k]:
            if qi >= len(quads):
                raise Fail("packing: quads exhausted")
            (A, A2), (B, B2) = quads[qi]
            qi += 1
            it = dict(col=k, pos=pos, tile=[(A2, -1), (A, +1), (B2, +1), (B, -1)], kind='quad')
            if A2 - A == 2 and B == A + 4:
                it['kind'] = 'coin'
                it['x'] = A
                bank.append(it)
            items.append(it)
            pos += 4
    if qi != len(quads):
        raise Fail("packing: quads left over")
    # ---------------- balance: parity switch, greedy against the running sum, bank
    if sqitem is not None:
        items.append(sqitem)
    others = [it for it in items if it['kind'] != 'coin']
    if len(bank) < 2:
        raise Fail("bank: fewer than 2 coins")
    info['switched'] = False
    if sum(tq(it) for it in others) % 2:
        for it in others:
            g = it['tile']
            if it['kind'] == 'triple' and g[0][0] != 1 and (g[2][0] - g[0][0]) % 2:
                (s, _), (b, _), (v, _) = g
                it['tile'] = [(b, -1), (v, +1), (s, +1)]       # torque 2s + v instead of v - s
                info['switched'] = True
                break
        else:
            raise Fail("parity switch: no triple")
    order = sorted(others, key=lambda it: -abs(tq(it)))
    cap = 10 * len(bank)
    tail = 0
    for it in reversed(order):
        d = abs(tq(it))
        if d > cap + tail:
            raise Fail(f"greedy hypothesis: {d} > {cap} + {tail}")
        tail += d
    r = 0
    for it in order:
        d = tq(it)
        it['side'] = -1 if (r > 0) == (d > 0) and d != 0 else +1
        r += it['side'] * d
    info['residual'] = r
    if abs(r) > cap or r % 2:
        raise Fail(f"residual {r} out of the bank's reach {cap}")
    rem = -r
    def reach(v, k):
        return v % 2 == 0 and abs(v) <= 10 * k and not (k == 1 and abs(v) in (2, 4)) and not (k == 0 and v)
    for idx, it in enumerate(bank):
        left = len(bank) - idx - 1
        for cand in (10, -10, 8, -8, 6, -6, 0):
            if reach(rem - cand, left):
                break
        else:
            raise Fail("bank: unreachable")
        x = it['x']
        orders = {0: [(x + 2, -1), (x, +1), (x + 6, +1), (x + 4, -1)],
                  8: [(x, +1), (x + 2, -1), (x + 4, -1), (x + 6, +1)],
                  10: [(x, +1), (x + 4, -1), (x + 2, -1), (x + 6, +1)],
                  6: [(x + 4, -1), (x, +1), (x + 6, +1), (x + 2, -1)]}
        it['tile'] = orders[abs(cand)]
        it['side'] = 1 if torque(it['tile']) == cand else -1
        it['coin'] = cand
        rem -= cand
    if rem:
        raise Fail("bank: remainder")
    info['bank'] = len(bank)
    info['cap'] = cap
    # ---------------- read off the pairs
    lhs, rhs = [], []
    for base, e, side in fixed:
        (lhs if side > 0 else rhs).append((base, e))
    for it in items:
        if 'cells' in it:
            for cell, (e, s) in zip(it['cells'], it['tile']):
                (lhs if s * it['side'] > 0 else rhs).append((cell, e))
            continue
        col = cols[it['col']]
        for j, (e, s) in enumerate(it['tile']):
            (lhs if s * it['side'] > 0 else rhs).append((col[it['pos'] + j], e))
    info['items'] = items
    info['fixed'] = fixed
    info['counts'] = dict(triples=counts[3], fives=counts[1], sixes=counts[2], quads=len(quads),
                          fold=sum(1 for k_, _ in triples if k_ == 'fold'), slide=c)
    return lhs, rhs, info


def verify(n, lhs, rhs, big=False):
    """The original statement: 1..2n used exactly once; prod a^b equal on the two sides."""
    flat = sorted([x for pr in lhs + rhs for x in pr])
    if flat != list(range(1, 2 * n + 1)):
        return False
    if len(lhs) + len(rhs) != n:
        return False
    bal = {}
    for sgn, side in ((1, lhs), (-1, rhs)):
        for a, b in side:
            x, q = a, 2
            while x > 1:
                if q * q > x:
                    q = x
                while x % q == 0:
                    bal[q] = bal.get(q, 0) + sgn * b
                    x //= q
                q += 1 if q == 2 else 2
    if any(bal.values()):
        return False
    if big:
        P = Q = 1
        for a, b in lhs:
            P *= a ** b
        for a, b in rhs:
            Q *= a ** b
        if P != Q:
            return False
    return True


def summary(info):
    out = []
    w = out.append
    w(f"n = {info['n']} (n mod 8 = {info['r8']}), N = 2n = {info['N']}")
    w(f"sigma = {info['sigma']}, tau = {info['tau']}, |S| = {info['S']}; odd heights m = {info['m']}, "
      f"heights = 1 mod 4: F = {info['F']}, = 2 mod 4: H = {info['H']}")
    w(f"fold a = {info['a']} (of which {info['F']} become fives), slide c = {info['c']}; "
      f"slides: h = {info['h']}, six block starts at x0 - {info['six_shift']}, z = {info['z']}, p = {info['p']}")
    w(f"free O-runs (lo, hi, length): {info['free_O']}")
    w(f"free V-runs (lo, hi, length): {info['free_V']}")
    w(f"hole pair: {info['hole_pair']}; window quad: {info['window']}; re-cuts for the fives: {info['recut']}")
    w(f"tiles: {info['counts']}; coins in the bank: {info['bank']} (reach {info['cap']}); "
      f"parity switch: {info['switched']}; residual after the greedy: {info['residual']}")
    return "\n".join(out)


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:] if not x.startswith('-')]
    flags = [x for x in sys.argv[1:] if x.startswith('-')]
    KW = dict(sq='coin' if '--coin' in flags else 'old', pick='top' if '--top' in flags else 'S',
              one='two' if '--two' in flags else 'old', zrule='shed' if '--shed' in flags else 'table')
    if len(args) == 1:
        n = args[0]
        lhs, rhs, info = build(n, free6='--free6' in flags, **KW)
        ok = verify(n, lhs, rhs, big=True)
        print(summary(info))
        print("exact check against the original statement (permutation of 1..2n, big-integer products):",
              "OK" if ok else "FAILED")
        if '--full' in flags:
            print("LHS:", " ".join(f"{a}^{b}" for a, b in sorted(lhs)))
            print("RHS:", " ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    else:
        lo, hi = args[0], args[1]
        fails = []
        for n in range(lo, hi + 1):
            try:
                lhs, rhs, info = build(n, free6='--free6' in flags, **KW)
                if not verify(n, lhs, rhs, big='--big' in flags):
                    raise Fail("CHECK FAILED")
            except Fail as ex:
                fails.append(n)
                if '-q' not in flags:
                    print(n, n % 8, "FAIL", ex, flush=True)
        print(f"range {lo}..{hi}: {hi - lo + 1 - len(fails)} ok, {len(fails)} failures; last failure "
              f"{fails[-1] if fails else None}")
