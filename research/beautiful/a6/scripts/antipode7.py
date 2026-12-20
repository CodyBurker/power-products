"""Agent A6: the ANTIPODE-7 variant (sevens as single tiles; minimal triples only for the class deficit).
Derived from antipode.py.  Agent A6: the ANTIPODE construction (candidate).  No search: every choice is a rule; a violated
obligation raises Fail.  Exact check against the original statement with build_n.verify
(permutation of 1..2n; prime-by-prime equality; --big: Python big integers).

Rules (N = 2n; O = odd exponents, V = 2S = even exponents):
  0. count gadgets by n mod 8 (taken over from the baseline, adapted; see CANDIDATE_ANTIPODE.md)
  1. O' (an even number of odd exponents, symmetric under x -> C - x) is paired from the outside in:
     {x, C - x}.  All pairs have sum C; the differences are distinct numbers = 2 mod 4.
  2. diagonal: a pair whose difference is an even exponent v gives the triple {x, v || C - x}.
  3. flip-and-double: for x in S, the pair {x, C-x} with the token 2x is the piece
     {2x, C-x || x} of signed sum C (a "loaded pair").  Two pieces of sum C on opposite sides
     are a tile: pair-pair = quad, loaded-pair = five, loaded-loaded = six.
  4. extra triples (count deficit / parity): minimal triples {r-2, r+2 || 2r} + mixed quad
     (the two widows, 4 apart, against a V-domino), in a chain at the bottom of the inner zone.
  5. the unused even exponents are dominoes -> V-quads; unused pairs -> quads (4 adjacent pairs
     are cut as 2 coins for the bank).
  6. stack: any; balance: parity switch + greedy + bank (as in the baseline).
"""
import sys
from math import isqrt
from build_n import Fail, verify, torque


def build(n, opts=None):
    opts = opts or {}
    N = 2 * n
    r8 = n % 8
    info = dict(n=n, r8=r8)
    cols = {}
    for k in range(1, N // 4 + 1, 2):
        c = []
        x = k
        while x <= N:
            c.append(x)
            x *= 2
        cols[k] = c
    O = [x for x in range(1, N + 1, 2) if 4 * x > N]
    S = [x for x in O if 2 * x <= N]
    V = [2 * x for x in S]
    fixed = []          # (base, exponent, side)
    ext_triples = []    # ready-made triples (class 2)
    square = None
    if 1 not in cols:
        raise Fail("no column 1")
    cols[1] = cols[1][1:]            # the cell 1 is kept out of the tiles
    if r8 in (0, 3, 4, 7):
        z = O.pop() if len(O) % 2 else V.pop()
        fixed.append((1, z, +1))
    elif r8 == 6:
        z = cols[1].pop()
        fixed.append((1, z, +1))
    elif r8 == 2:
        if not (O and V and O[-1] == N - 1 and V[-1] == N - 2):
            raise Fail("class 2: tops")
        O.pop(); V.pop()
        ext_triples.append([(1, +1), (N - 1, -1), (N - 2, +1)])
        z = None
    else:
        p = isqrt(n)
        if p % 2 == 0:
            p -= 1
        sq = p * p
        e = sq - 4
        if p < 3 or sq not in O or e not in O or p not in cols or 2 * sq not in V or 2 * e not in V:
            raise Fail("square: no room")
        O.remove(sq); O.remove(e); V.remove(2 * e)
        V.remove(2 * sq); V.remove(2 * sq - 4)       # reserved for the mixed quad of the two widows
        z = O.pop() if len(O) % 2 else V.pop()
        fixed.append((sq, e, +1)); fixed.append((p, 2 * e, -1)); fixed.append((1, z, +1))
        cols[p] = cols[p][1:]
        info['p'] = p
        square = sq
    info['z'] = z
    if len(O) % 2:
        raise Fail("odd number of odd exponents")
    Oset, Vfree = set(O), set(V)
    C = O[0] + O[-1]
    info['C'] = C
    # ---------------- 1. antipodal pairs
    lower = [x for x in O if 2 * x < C]
    widows = []
    pairs = []            # lower elements of complete pairs
    for x in O:
        if C - x not in Oset:
            widows.append(x)
        elif 2 * x < C:
            pairs.append(x)
    free = set(pairs)     # pairs (by lower element) not yet used
    quads = []            # tiles of size 4 (list of (e, sign) bottom-up), except coins
    triples = list(ext_triples)
    kinds = {}
    # the square: its antipode and the antipode of e are 4 apart; with the V-domino {2p^2-4, 2p^2}
    if widows or square:
        widows.sort()
        if not (square and widows == [C - square, C - square + 4]):
            raise Fail(f"widows {widows}")
        u = widows[0]
        quads.append([(u + 4, +1), (u, -1), (2 * square, -1), (2 * square - 4, +1)])
    # ---------------- demand
    heads = {3: [], 1: [], 2: [], 7: []}
    nquads = 0
    for k in sorted(cols):
        L = len(cols[k])
        if L == 0:
            continue
        if L < 3:
            raise Fail(f"column {k} has usable height {L}")
        r = L % 4
        if L == 3:
            heads[3].append(k)
        elif r == 3:
            heads[7].append(k); nquads += (L - 7) // 4
        elif r == 0:
            nquads += L // 4
        else:
            heads[r].append(k); nquads += (L - 4 - r) // 4
    T3 = len(heads[3]) - len(ext_triples)
    F, H, S7 = len(heads[1]), len(heads[2]), len(heads[7])
    info.update(T3=T3, F=F, H=H)
    if T3 < 0:
        raise Fail("no 3-column for the 1-triple")
    # ---------------- 2. diagonal
    diag = [x for x in pairs if x in free and (C - 2 * x) in Vfree]      # increasing x = outermost first
    a = len(diag)
    info['a'] = a
    info['W'] = len(pairs)
    info['c3'] = sum(1 for kk in cols if len(cols[kk]) == 3)
    # ---------------- 4a. the forced G at the square (class 1)
    Gs = []
    def makeG(xl, xr, vt, vd):
        """minimal triple {xl, xr || vt} (xl + xr = vt), mixed quad: widows C-xl, C-xr against the
        V-domino {vd, vd+4}."""
        if not (xl in free and xr in free and xr - xl == 4 and xl + xr == vt):
            raise Fail("G: pairs")
        for v in (vt, vd, vd + 4):
            if v not in Vfree:
                raise Fail("G: tokens")
        free.discard(xl); free.discard(xr)
        Vfree.difference_update((vt, vd, vd + 4))
        triples.append([(xl, +1), (vt, -1), (xr, +1)])
        A, B = C - xl, C - xr           # A = B + 4
        quads.append([(A, +1), (B, -1), (vd + 4, -1), (vd, +1)])
    kG = 0
    # ---------------- parity of the pairs outside the diagonal triples; number of diagonal triples
    need = T3 - kG
    if need < 0:
        raise Fail("too many forced triples")
    # LAW: the number of diagonal triples is the largest number <= a with the parity of the number
    # of whole pairs (every other tile uses an even number of pairs).  It does not look at the demand.
    a1 = a - (len(free) - a) % 2
    if a1 < 0:
        raise Fail("no diagonal triple to release")
    if a1 > need:
        raise Fail("more diagonal triples than columns that need one")
    info['a1_old_rule'] = min(a, need) - (len(free) - min(a, need)) % 2
    released = diag[:a - a1]
    used_diag = diag[a - a1:]
    for x in used_diag:
        v = C - 2 * x
        triples.append([(x, +1), (C - x, -1), (v, +1)])
        kinds[len(triples) - 1] = 'diag'
        free.discard(x); Vfree.discard(v)
    k = need - a1
    info.update(a1=a1, k=k + kG, released=len(released))
    # ---------------- 3. flips: loaded pairs = the top f small elements with a free token
    f = F + 2 * H
    cand = sorted((x for x in free if 2 * x in Vfree), reverse=True)
    if len(cand) < f + 3 * S7 + 3 * k + 1:
        raise Fail("not enough small elements for the flips and the minimal triples")
    loaded = cand[:f]
    for x in loaded:
        free.discard(x); Vfree.discard(2 * x)
    # ---------------- 4b. chain of k minimal triples right below the loaded zone (period 3)
    # sevens: a five whose double steps aside for its two neighbours ("flip the double"):
    #   2(x-2) + 2(x+2) + (C-x) = 2x + x + y + (C-y),  y = x + 2  (two adjacent pairs, three doubles)
    sevens = []
    for t in range(S7):
        xu, x, xd = cand[f + 3 * t], cand[f + 3 * t + 1], cand[f + 3 * t + 2]
        if not (xu - x == 2 and x - xd == 2):
            raise Fail("sevens: hole")
        y = xu
        for v in (2 * xd, 2 * x, 2 * xu):
            if v not in Vfree:
                raise Fail("sevens: tokens")
        Vfree.difference_update((2 * xd, 2 * x, 2 * xu))
        free.discard(x); free.discard(y)
        sevens.append([(2 * xd, +1), (x, -1), (2 * x, -1), (C - x, +1), (C - y, -1), (y, -1), (2 * xu, +1)])
    g0 = f + 3 * S7
    for t in range(k):
        xl, xc, xr, xn = cand[g0 + 3 * t + 3], cand[g0 + 3 * t + 2], cand[g0 + 3 * t + 1], cand[g0 + 3 * t]
        if not (xc - xl == 2 and xr - xc == 2 and xn - xr == 2):
            raise Fail("G chain: hole")
        makeG(xl, xr, 2 * xc, 2 * xr)
    sixes, fives = [], []
    for i in range(H):
        x, y = loaded[2 * i + 1], loaded[2 * i]        # x < y
        sixes.append([(x, -1), (2 * x, +1), (C - y, -1), (C - x, +1), (2 * y, -1), (y, +1)])
    # unloaded partners of the fives: the lowest free pairs above S
    top_S = S[-1] if S else 0
    above = sorted(x for x in free if x > top_S)
    if len(above) < F:
        above = above + sorted(x for x in free if x <= top_S)
    if len(above) < F:
        raise Fail("not enough unloaded pairs for the fives")
    for i in range(F):
        x = loaded[2 * H + i]
        y = above[i]
        free.discard(y)
        fives.append([(C - x, +1), (C - y, -1), (y, -1), (2 * x, +1), (x, -1)])
    # ---------------- 5. leftovers
    # V: maximal runs must be even; dominoes pair up
    vs = sorted(Vfree)
    doms = []
    i = 0
    while i < len(vs):
        j = i
        while j + 1 < len(vs) and vs[j + 1] == vs[j] + 4:
            j += 1
        if (j - i + 1) % 2:
            raise Fail(f"odd V-run {vs[i]}..{vs[j]}")
        for t in range(i, j + 1, 2):
            doms.append(vs[t])
        i = j + 1
    if len(doms) % 2:
        raise Fail("odd number of V-dominoes")
    for t in range(0, len(doms), 2):
        w, u = doms[t], doms[t + 1]
        quads.append([(w, +1), (w + 4, -1), (u, -1), (u + 4, +1)])
    # O: free pairs; 4 adjacent pairs -> 2 coins; the rest pair up
    fp = sorted(free)
    if len(fp) % 2:
        raise Fail("odd number of free pairs")
    coins = []
    rest = []
    i = 0
    while i < len(fp):
        if i + 3 < len(fp) and fp[i + 3] == fp[i] + 6:
            coins.append(fp[i]); coins.append(C - fp[i] - 6)
            i += 4
        else:
            rest.append(fp[i]); i += 1
    for t in range(0, len(rest), 2):
        x, y = rest[t], rest[t + 1]
        quads.append([(x, +1), (y, -1), (C - y, -1), (C - x, +1)])
    info.update(coins=len(coins), quads=len(quads), triples=len(triples), fives=len(fives), sixes=len(sixes), sevens=len(sevens))
    if len(triples) != len(heads[3]) or len(fives) != F or len(sixes) != H:
        raise Fail("head counts")
    if len(quads) + len(coins) != nquads:
        raise Fail(f"quad count {len(quads)} + {len(coins)} != {nquads}")
    # ---------------- 6. stack
    items = []
    it3, it5, it6, it7 = iter(range(len(triples))), iter(fives), iter(sixes), iter(sevens)
    allq = [('coin', x) for x in coins] + [('quad', q) for q in quads]
    qi = 0
    bank = []
    for kcol in sorted(cols):
        col = cols[kcol]
        L = len(col)
        pos = 0
        r = L % 4
        if r == 3 and L > 3:
            items.append(dict(kind='seven', col=kcol, pos=0, tile=next(it7))); pos = 7
        elif r == 3:
            ti = next(it3)
            items.append(dict(kind='diag' if kinds.get(ti) == 'diag' else 'triple', col=kcol, pos=0, tile=triples[ti])); pos = 3
        elif r == 1:
            items.append(dict(kind='five', col=kcol, pos=0, tile=next(it5))); pos = 5
        elif r == 2:
            items.append(dict(kind='six', col=kcol, pos=0, tile=next(it6))); pos = 6
        while pos < L:
            kind, q = allq[qi]; qi += 1
            if kind == 'coin':
                it = dict(kind='coin', col=kcol, pos=pos, x=q, tile=None)
                bank.append(it)
            else:
                it = dict(kind='quad', col=kcol, pos=pos, tile=q)
            items.append(it)
            pos += 4
    # ---------------- balance: parity switch, greedy, bank
    others = [it for it in items if it['kind'] != 'coin']
    if len(bank) < 2:
        raise Fail("bank: fewer than 2 coins")
    info['switched'] = False
    if sum(torque(it['tile']) for it in others) % 2:
        for it in others:
            if it['kind'] == 'diag':
                (s, _), (b, _), (v, _) = it['tile']
                it['tile'] = [(b, -1), (v, +1), (s, +1)]
                info['switched'] = True
                break
        else:
            raise Fail("parity switch: no diagonal triple")
    order = sorted(others, key=lambda it: -abs(torque(it['tile'])))
    cap = 10 * len(bank)
    tail = 0
    for it in reversed(order):
        d = abs(torque(it['tile']))
        if d > cap + tail:
            raise Fail(f"greedy hypothesis: {d} > {cap} + {tail}")
        tail += d
    r = 0
    for it in order:
        d = torque(it['tile'])
        it['side'] = -1 if (r > 0) == (d > 0) and d != 0 else +1
        r += it['side'] * d
    info['residual'] = r
    if abs(r) > cap or r % 2:
        raise Fail(f"residual {r} out of the bank's reach {cap}")
    rem = -r
    def reach(v, kk):
        return v % 2 == 0 and abs(v) <= 10 * kk and not (kk == 1 and abs(v) in (2, 4)) and not (kk == 0 and v)
    for idx, it in enumerate(bank):
        left = len(bank) - idx - 1
        for c in (10, -10, 8, -8, 6, -6, 0):
            if reach(rem - c, left):
                break
        else:
            raise Fail("bank: unreachable")
        x = it['x']
        orders = {0: [(x + 2, -1), (x, +1), (x + 6, +1), (x + 4, -1)],
                  8: [(x, +1), (x + 2, -1), (x + 4, -1), (x + 6, +1)],
                  10: [(x, +1), (x + 4, -1), (x + 2, -1), (x + 6, +1)],
                  6: [(x + 4, -1), (x, +1), (x + 6, +1), (x + 2, -1)]}
        it['tile'] = orders[abs(c)]
        it['side'] = 1 if torque(it['tile']) == c else -1
        rem -= c
    if rem:
        raise Fail("bank: remainder")
    info['bank'] = len(bank)
    lhs, rhs = [], []
    for base, e, side in fixed:
        (lhs if side > 0 else rhs).append((base, e))
    for it in items:
        col = cols[it['col']]
        if sum(s * e for e, s in it['tile']) != 0:
            raise Fail(f"tile not zero-sum: {it}")
        for j, (e, s) in enumerate(it['tile']):
            (lhs if s * it['side'] > 0 else rhs).append((col[it['pos'] + j], e))
    info['items'] = items
    return lhs, rhs, info


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:] if not x.startswith('-')]
    flags = [x for x in sys.argv[1:] if x.startswith('-')]
    if len(args) == 1:
        n = args[0]
        lhs, rhs, info = build(n)
        ok = verify(n, lhs, rhs, big=True)
        print({k: v for k, v in info.items() if k != 'items'})
        print("exact check (permutation of 1..2n, big-integer products):", "OK" if ok else "FAILED")
        if '--full' in flags:
            for it in info['items']:
                print(it['kind'], it['col'], it['pos'], it['tile'], it['side'])
            print("LHS:", " ".join(f"{a}^{b}" for a, b in sorted(lhs)))
            print("RHS:", " ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    else:
        lo, hi = args[0], args[1]
        fails = []
        from collections import Counter
        why = Counter()
        for n in range(lo, hi + 1):
            try:
                lhs, rhs, info = build(n)
                if not verify(n, lhs, rhs, big='--big' in flags):
                    raise Fail("CHECK FAILED")
            except Fail as ex:
                fails.append(n)
                why[(n % 8, str(ex).split(':')[0][:40])] += 1
                if '-q' not in flags:
                    print(n, n % 8, "FAIL", ex, flush=True)
        print(f"range {lo}..{hi}: {hi - lo + 1 - len(fails)} ok, {len(fails)} failures; last failure "
              f"{fails[-1] if fails else None}")
        for kk, c in sorted(why.items()):
            print("   ", kk, c)
