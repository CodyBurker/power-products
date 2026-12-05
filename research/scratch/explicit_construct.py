"""Solver-free construction (square architecture), research prototype.

Every step is an explicit rule; no search solver is called for a given n:
 1. bases: hybrid tiling (data/tilings/hybrid_S1000.json + T0), single-column gadgets with
    max(tile)·k <= A; the first t column-1 tiles are reserved for the core;
 2. core (data/tilings/cores.json): fixed balanced set on those tiles + j top exponents
    N, N-1, ..., chosen by n mod 4;
 3. exponents E: sorted pairing; local re-pairing until every difference occurs an even number
    of times; pairs of equal difference grouped two by two into squares;
 4. balance: gadget g has directions (dv, du) = (vec v, vec u) and coefficients (p, q) (or swapped);
    total = sum_delta t_delta * delta with t_delta a signed sum of the coefficients on delta.
    (a) parity: swaps p <-> q with p - q odd fix the 4 conditions  sum Pi_delta delta = 0 mod 2;
    (b) targets t = Pi + 2y with sum t_delta delta = 0, y from 4 basis directions;
    (c) per direction an exact descending greedy subset sum (works for complete multisets).
Reports the first failing step.  Usage: python3 research/scratch/explicit_construct.py A B [STEP]
"""
import json
import sys
import time
from collections import defaultdict

sys.path.insert(0, 'scripts')
sys.path.insert(0, 'research/scratch')
import square_construct as sc  # noqa: E402
from verify import check  # noqa: E402

KMIN = 0
PAIRING = ['greedy']
SMALL_S = 200
ASSIGN = ['mix']
BIG_SPAN = [40]
ROW_STATS = [None]
TILES = json.load(open('data/tilings/hybrid_S1000.json'))['tiles']
CORES = json.load(open('data/tilings/cores.json'))


def core_pairs(n):
    c = CORES[str(n % 4) if str(n % 4) in CORES else None]
    t, j = c['t'], c['j']
    N = 2 * n
    val = lambda e: e[1] if e[0] == 'c' else N - e[1]
    L = [(a, val(e)) for a, e in c['L']]
    R = [(a, val(e)) for a, e in c['R']]
    C = {x for tl in TILES[:t] for x in tl}
    top = {N - d for d in range(j)}
    return L, R, C, top, len(L) + len(R)


def interval_blocks(x, O):
    """Perfect matching of a segment starting at x that toggles exactly the difference classes in
    O (differences >= 2; an even number of even ones), plus difference-1 pairs.
    odd q: [x, x+q] as (x, x+q), (x+1, x+2), ...;  even q: [x, x+q+1] as (x, x+2), (x+1, x+q+1),
    (x+3, x+4), ... (toggles {2, q}).  Returns (pairs, next free x)."""
    pairs = []
    evens = sorted(q for q in O if q % 2 == 0)
    assert len(evens) % 2 == 0
    two_odd = 2 in evens
    for q in sorted(O):
        if q % 2:
            pairs.append((x, x + q))
            pairs += [(x + i, x + i + 1) for i in range(1, q, 2)]
            x += q + 1
        elif q != 2:
            pairs += [(x, x + 2), (x + 1, x + q + 1)]
            pairs += [(x + i, x + i + 1) for i in range(3, q + 1, 2)]
            x += q + 2
    # the {2, q} blocks toggled 2 once per even q != 2: that is len(evens) - two_odd times;
    # needed: two_odd (mod 2).  len(evens) is even, so the count has the right parity.
    return pairs, x


PEN = {1: 0, 2: 0, 3: 0, 4: 0, 6: 0, 5: 1, 8: 3, 12: 3}


def _matchings(xs):
    if not xs:
        yield []
        return
    a = xs[0]
    for i in range(1, len(xs)):
        for m in _matchings(xs[1:i] + xs[i + 1:]):
            yield [(a, xs[i])] + m


_MT = {b: list(_matchings(list(range(b)))) for b in (2, 4, 6)}


RARE = (5, 7, 8, 9, 10, 11, 12)
COMMON = (1, 2, 3, 4, 6)


def dp_pairing(low):
    """Perfect matching of the sorted list `low` by consecutive blocks of 2, 4 or 6 elements (any
    matching inside a block).  Differences must be in COMMON or RARE; each rare difference costs 1;
    the number of pairs of every rare difference must be EVEN (DP state = parity mask)."""
    m = len(low)
    bit = {q: 1 << i for i, q in enumerate(RARE)}
    INF = float('inf')
    g = [dict() for _ in range(m + 1)]
    g[0][0] = (0, None)
    for i in range(0, m, 2):
        if not g[i]:
            continue
        for b in (2, 4, 6):
            if i + b > m:
                break
            for M in _MT[b]:
                cost, flip, ok = 0, 0, True
                for x, y in M:
                    d = low[i + y] - low[i + x]
                    if d in bit:
                        cost += 1
                        flip ^= bit[d]
                    elif d not in COMMON:
                        ok = False
                        break
                if not ok:
                    continue
                for mask, (c0, _) in g[i].items():
                    nm, nc = mask ^ flip, c0 + cost
                    if nm not in g[i + b] or nc < g[i + b][nm][0]:
                        g[i + b][nm] = (nc, (i, mask, b, M))
    if 0 not in g[m]:
        return None
    out = []
    i, mask = m, 0
    while i > 0:
        _, (pi, pmask, b, M) = g[i][mask]
        out += [(low[pi + x], low[pi + y]) for x, y in M]
        i, mask = pi, pmask
    return out


def pair_exponents(E, top_lo, top_hi):
    """E sorted; [top_lo, top_hi] is a full interval of E (above every base cell).
    Low part E < top_lo paired in sorted order; parities fixed by interval blocks."""
    E = sorted(E)
    low = [e for e in E if e < top_lo]
    if len(low) % 2:
        low.append(top_lo)
        top_lo += 1
    assert all(e in set(E) for e in range(top_lo, top_hi + 1))
    pairs = dp_pairing(low) if PAIRING[0] == 'dp' else \
        [(low[i], low[i + 1]) for i in range(0, len(low), 2)]
    if pairs is None:
        return None
    cnt = defaultdict(int)
    for a, b in pairs:
        cnt[b - a] += 1
    O = {q for q, c in cnt.items() if c % 2 and q >= 2}
    if sum(1 for q in O if q % 2 == 0) % 2:
        return None
    blk, x = interval_blocks(top_lo, O)
    if x > top_hi + 1 or (top_hi + 1 - x) % 2:
        return None
    pairs += blk + [(y, y + 1) for y in range(x, top_hi + 1, 2)]
    return pairs


def _sq_partitions(xs):
    """All partitions of the sorted tuple xs into additive squares {a<b<c<d, a+d=b+c}."""
    if not xs:
        yield []
        return
    a, rest = xs[0], xs[1:]
    m = len(rest)
    for i in range(m):
        for j in range(i + 1, m):
            for k in range(j + 1, m):
                b, c, d = rest[i], rest[j], rest[k]
                if a + d == b + c:
                    rem = tuple(rest[t] for t in range(m) if t not in (i, j, k))
                    for P in _sq_partitions(rem):
                        yield [(a, b, c, d)] + P


SQ_BLOCKS = [(4, 8, 12)]


def square_dp(E):
    """Partition the sorted list E into consecutive blocks of 4, 8 or 12 elements, each block a
    union of additive squares; minimise the number of elements in long blocks.  Returns squares
    (x, p, q) = {x, x+p, x+q, x+p+q} with p <= q, or None."""
    E = sorted(E)
    m = len(E)
    if m % 4:
        return None
    INF = float('inf')
    cost = [INF] * (m + 1)
    back = [None] * (m + 1)
    cost[0] = 0
    for i in range(0, m, 4):
        if cost[i] == INF:
            continue
        for b in SQ_BLOCKS[0]:
            if i + b > m:
                break
            P = next(_sq_partitions(tuple(E[i:i + b])), None)
            if P is None:
                continue
            c = cost[i] + (0 if b == 4 else b)
            if c < cost[i + b]:
                cost[i + b], back[i + b] = c, (i, P)
    if cost[m] == INF:
        # report the furthest reachable point
        far = max(i for i in range(0, m + 1, 4) if cost[i] < INF)
        return None, E[far:far + 12]
    out = []
    i = m
    while i > 0:
        pi, P = back[i]
        out += [(a, b - a, c - a) for a, b, c, d in P]
        i = pi
    return out, None


def square_greedy(E, KS=(60, 400, 3000)):
    """Partition E into additive squares of small span: repeatedly take the smallest remaining a
    and the square {a < b < c < d}, a + d = b + c, of remaining elements with the smallest d
    (search among the next K remaining elements, K increasing).  Returns (squares, None) with
    squares (x, p, q) = (a, b - a, c - a), or (None, stuck element)."""
    alive = sorted(E)
    S = set(alive)
    out = []
    for i, a in enumerate(alive):
        if a not in S:
            continue
        best = None
        for K in KS:
            nxt = []
            j = i + 1
            while j < len(alive) and len(nxt) < K:
                if alive[j] in S:
                    nxt.append(alive[j])
                j += 1
            for bi, b in enumerate(nxt):
                if best and b >= best[3]:
                    break
                for c in nxt[bi + 1:]:
                    d = b + c - a
                    if best and d >= best[3]:
                        break
                    if d > c and d in S:
                        best = (a, b, c, d)
                        break
            if best:
                break
        if best is None:
            return None, a
        S.difference_update(best)
        out.append((a, best[1] - a, best[2] - a))
    return out, None


def squares_from_pairs(pairs):
    by_q = defaultdict(list)
    for a, b in pairs:
        by_q[b - a].append(a)
    sq = []
    for q, xs in sorted(by_q.items()):
        xs.sort()
        assert len(xs) % 2 == 0
        for a, b in zip(xs[0::2], xs[1::2]):
            sq.append((a, b - a, q))
    return sq


def balance(gads):
    """gads: list of (dv, du, p, q).  Returns list of (swap, sv, su) or (None, reason)."""
    G = len(gads)
    swap = [False] * G

    def coefs():
        D = defaultdict(list)
        for g, (dv, du, p, q) in enumerate(gads):
            cv, cu = (q, p) if swap[g] else (p, q)
            D[dv].append((cv, g, 'v'))
            D[du].append((cu, g, 'u'))
        return D

    # every direction should own coefficients 1 (basis directions: at least 8): swap gadgets
    # with q = 1 toward their v-direction
    D = coefs()
    BAS = {(1, 0, 0, 0), (0, 1, 0, 0), (-2, 0, 1, 0), (0, 2, 0, -1)}
    for delta, lst in D.items():
        need = (8 if delta in BAS else 1) - sum(1 for c, _, _ in lst if c == 1)
        for c, g, wh in lst:
            if need <= 0:
                break
            dv, du, p, q = gads[g]
            other = p if wh == 'u' else q     # coefficient this direction gets after a swap
            if c != 1 and other == 1 and not swap[g]:
                swap[g] = True
                need -= 1
    # completeness of the basis directions: move small coefficients onto them by swaps
    BASL = [(1, 0, 0, 0), (0, 1, 0, 0), (-2, 0, 1, 0), (0, 2, 0, -1)]
    for b in BASL:
        for _ in range(G):
            cs = sorted(c for c, _, _ in coefs()[b])
            tot, bad = 0, None
            for c in cs:
                if c > tot + 1:
                    bad = c
                    break
                tot += c
            if bad is None:
                break
            # a gadget with b in one slot carrying a coefficient >= bad, the other slot < bad
            cand = None
            for g, (dv, du, p, q) in enumerate(gads):
                cv, cu = (q, p) if swap[g] else (p, q)
                if dv == b and cv >= bad and cu < bad and du not in BASL:
                    cand = g
                    break
                if du == b and cu >= bad and cv < bad and dv not in BASL:
                    cand = g
                    break
            if cand is None:
                break
            swap[cand] = not swap[cand]
    # (a) parity: r = sum_delta (S_delta mod 2) delta must be 0 mod 2
    def parity_vec():
        D = coefs()
        r = [0, 0, 0, 0]
        for delta, lst in D.items():
            if sum(c for c, _, _ in lst) % 2:
                for i in range(4):
                    r[i] += delta[i]
        return tuple(x % 2 for x in r), D
    r, D = parity_vec()
    if any(r):
        # each swap with p - q odd flips (dv + du) mod 2; F2 greedy over gadgets
        basis = {}   # pivot -> (vector, set of gadgets)
        for g, (dv, du, p, q) in enumerate(gads):
            if (p - q) % 2 == 0:
                continue
            v = tuple((a + b) % 2 for a, b in zip(dv, du))
            S = {g}
            for piv in sorted(basis):
                if v[piv]:
                    bv, bS = basis[piv]
                    v = tuple((a + b) % 2 for a, b in zip(v, bv))
                    S = S ^ bS
            if any(v):
                basis[next(i for i in range(4) if v[i])] = (v, S)
            if len(basis) == 4:
                break
        want, S = r, set()
        for piv in sorted(basis):
            if want[piv]:
                bv, bS = basis[piv]
                want = tuple((a + b) % 2 for a, b in zip(want, bv))
                S ^= bS
        if any(want):
            return None, "parity not fixable"
        for g in S:
            swap[g] = not swap[g]
        r, D = parity_vec()
        assert not any(r)
    # (b) targets.  Complete directions (contain a 1; sorted, each <= 1 + sum of smaller) can
    # reach every signed sum of the right parity in [-S, S]; the others ("rare") get greedy
    # signs and their contribution is absorbed by the 4 basis directions.
    def complete(cs):
        cs = sorted(cs)
        tot = 0
        for c in cs:
            if c > tot + 1:
                return False
            tot += c
        return True
    e1, e2, d5, d7 = (1, 0, 0, 0), (0, 1, 0, 0), (-2, 0, 1, 0), (0, 2, 0, -1)
    basis = (e1, e2, d5, d7)
    if not all(d in D for d in basis):
        return None, "basis direction missing"

    def signed_greedy(lst, t):
        """Descending; each sign moves the running residual toward 0. Returns (signs, residual)."""
        r = t
        sg = {}
        for c, g, wh in sorted(lst, reverse=True):
            if r > 0:
                r -= c
                sg[g, wh] = 1
            else:
                r += c
                sg[g, wh] = -1
        return sg, r

    out = {}
    rest = [0, 0, 0, 0]
    Ssum = {d: sum(c for c, _, _ in D[d]) for d in D}
    small = [d for d in D if d not in basis and Ssum[d] < SMALL_S]
    absorb = [d for d in D if d not in basis and Ssum[d] >= SMALL_S]
    for delta in small:                       # tiny directions: aim at 0 / 1
        sg, r = signed_greedy(D[delta], Ssum[delta] % 2)
        out.update(sg)
        for i in range(4):
            rest[i] += (Ssum[delta] % 2 - r) * delta[i]
    # large directions: weighted least squares  min sum (t/S)^2  s.t.  sum t delta = -rest, then
    # the basis solves exactly (unimodular); a basis direction out of range gets a smaller
    # weight and we retry.
    import numpy as np
    dl = absorb + list(basis)
    M = np.array(dl, dtype=float).T                  # 4 x m
    wt = {d: float(Ssum[d]) for d in dl}
    Pb = {d: Ssum[d] % 2 for d in basis}
    for _attempt in range(40):
        W = np.diag([wt[d] ** 2 for d in dl])
        tgt = -np.array(rest, dtype=float)
        tt = W @ M.T @ np.linalg.solve(M @ W @ M.T, tgt)
        tA, sgA = {}, {}
        for d, tv in zip(absorb, tt[:len(absorb)]):
            t = int(round(tv))
            if (t - Ssum[d]) % 2:
                t += 1 if tv > t else -1
            t = max(-Ssum[d], min(Ssum[d], t))
            if (t - Ssum[d]) % 2:
                t -= 1 if t > 0 else -1
            sg, r = signed_greedy(D[d], t)
            tA[d], sgA[d] = t - r, sg          # value actually reached
        rr = [rest[i] + sum(tA[d] * d[i] for d in absorb) + sum(Pb[d] * d[i] for d in basis)
              for i in range(4)]
        if any(x % 2 for x in rr):
            return None, f"parity inconsistency {rr}"
        a, b, c, d = [-x // 2 for x in rr]
        y = {e1: a + 2 * c, e2: b + 2 * d, d5: c, d7: -d}
        tB = {dlt: Pb[dlt] + 2 * y[dlt] for dlt in basis}
        bad = [dlt for dlt in basis if abs(tB[dlt]) > Ssum[dlt]]
        if not bad:
            break
        for dlt in bad:
            wt[dlt] /= 2
    for d in absorb:
        out.update(sgA[d])
    for dlt in basis:
        t = tB[dlt]
        sg, r = signed_greedy(D[dlt], t)
        if r != 0:
            return None, f"basis direction {dlt} missed target {t} by {r} (sum {Ssum[dlt]})"
        out.update(sg)
    return [(swap[g], out[g, 'v'], out[g, 'u']) for g in range(G)], "ok"


def construct(n):
    N = 2 * n
    cL, cR, C, top, ncore = core_pairs(n)
    nb = len(cL) + len(cR)
    G = (n - nb) // 4
    assert 4 * G + nb == n
    first = {tuple(tl) for tl in TILES[:max(1, len(C) // 4)]}

    def dirs(t):
        s, b, c, d = t
        return sc.sub(sc.vec(b), sc.vec(s)), sc.sub(sc.vec(c), sc.vec(s))

    def gadgets_upto(A):
        gs = [(t, k) for t, k in sc.base_squares(A) if not (k == 1 and tuple(t) in first)]
        cnt = defaultdict(int)
        for t, k in gs:
            for d in dirs(t):
                cnt[d] += 1
        return [(t, k) for t, k in gs if all(cnt[d] >= KMIN for d in dirs(t))]
    sc.TILING[0] = 'hybrid'
    if KMIN == 0:   # fast path: one enumeration; A = max cell of the G-th smallest gadget
        hi = N - len(top) - 80
        every = sorted((tk for tk in sc.base_squares(hi) if not (tk[1] == 1 and tuple(tk[0]) in first)),
                       key=lambda tk: tk[0][3] * tk[1])
        if len(every) < G:
            return None, "base short"
        A = max(N // 4, every[G - 1][0][3] * every[G - 1][1])
        allg = [tk for tk in every if tk[0][3] * tk[1] <= A + A // 50]
    else:
        lo, hi = N // 4, N - len(top) - 80
        while lo < hi:
            mid = (lo + hi) // 2
            if len(gadgets_upto(mid)) >= G:
                hi = mid
            else:
                lo = mid + 1
        A = lo
        allg = sorted(gadgets_upto(A + A // 50), key=lambda tk: tk[0][3] * tk[1])
    bs = allg[:G]
    if len(bs) < G:
        return None, "base short"
    oddt = lambda t: sum(x % 2 for x in t) % 2
    cells = {s * k for t, k in bs for s in t}
    nodd = sum(1 for x in range(1, N + 1) if x % 2 and x not in cells and x not in C and x not in top)
    if nodd % 2:   # global invariant: #odd(E) even.  Swap the last gadget for one of other parity.
        last = bs[-1]
        pool = allg[G:] + sorted(set(map(lambda tk: (tuple(tk[0]), tk[1]),
                                          gadgets_upto(N - len(top) - 4))) -
                                 set(map(lambda tk: (tuple(tk[0]), tk[1]), allg)),
                                 key=lambda tk: tk[0][3] * tk[1])
        alt = next((g for g in pool if oddt(g[0]) != oddt(last[0])), None)
        if alt is None:
            return None, "odd-parity swap impossible"
        bs = bs[:-1] + [alt]
        cells = {s * k for t, k in bs for s in t}
    assert not cells & C and not cells & top and len(cells) == 4 * G
    E = set(range(1, N + 1)) - cells - C - top
    assert len(E) == 4 * G
    M = max(cells)
    if PAIRING[0] in ('rows', 'class'):
        import row_scheme
        import class_scheme
        sq, st = (row_scheme.row_scheme(E, square_greedy) if PAIRING[0] == 'rows'
                  else class_scheme.class_scheme(E, square_greedy, A=A))
        if sq is None:
            return None, f"row scheme: {st}"
        ROW_STATS[0] = st
        allx = sorted(x for a, p, q in sq for x in (a, a + p, a + q, a + p + q))
        assert allx == sorted(E), "row scheme: not a partition of E"
    elif PAIRING[0] in ('sqdp', 'greedy'):
        sq, stuck = (square_dp if PAIRING[0] == 'sqdp' else square_greedy)(E)
        if sq is None:
            return None, f"square dp stuck at {stuck}"
    else:
        pairs = pair_exponents(E, M + 1, N - len(top))
        if pairs is None:
            return None, "parity blocks failed"
        sq = squares_from_pairs(pairs)
    assert len(sq) == G
    # assignment: squares with large p to gadgets with popular v-direction
    pop = defaultdict(int)
    info = []
    for t, k in bs:
        s, b, c, d = t
        u, v = sc.sub(sc.vec(b), sc.vec(s)), sc.sub(sc.vec(c), sc.vec(s))
        pop[u] += 1
        pop[v] += 1
        info.append((u, v))
    if ASSIGN[0] == 'popular':
        gi = sorted(range(G), key=lambda g: -pop[info[g][1]])
        sqs = sorted(sq, key=lambda x: -x[1])
    else:   # deterministic mixing, but squares of large span go to gadgets whose two directions
        # are both popular (a large coefficient on a rare direction cannot be balanced)
        import random
        rng = random.Random(12345)
        gi = list(range(G))
        rng.shuffle(gi)
        gi.sort(key=lambda g: -min(pop[info[g][0]], pop[info[g][1]]))
        big = sorted((x for x in sq if x[1] + x[2] > BIG_SPAN[0]), key=lambda x: -(x[1] + x[2]))
        small = [x for x in sq if x[1] + x[2] <= BIG_SPAN[0]]
        rng.shuffle(small)
        rest_g = gi[len(big):]
        rng.shuffle(rest_g)
        gi = gi[:len(big)] + rest_g
        sqs = big + small
    if ASSIGN[0] in ('clean', 'proof'):
        import clean_balance
        asg = (clean_balance.assign_clean(info, sq) if ASSIGN[0] == 'clean'
               else clean_balance.assign_proof(info, sq, N))
        assign = [a_ for a_, _ in asg]
        res, why = clean_balance.balance_clean(
            [(info[g][1], info[g][0], assign[g][1], assign[g][2]) for g in range(G)],
            [sw for _, sw in asg])
    else:
        assign = [None] * G
        for g, s_ in zip(gi, sqs):
            assign[g] = s_
        res, why = balance([(info[g][1], info[g][0], assign[g][1], assign[g][2])
                            for g in range(G)])
    if res is None:
        return None, f"balance: {why} (A={A})"
    L, R = list(cL), list(cR)
    for g, ((t, k), (x, p, q)) in enumerate(zip(bs, assign)):
        swp, sv_, su_ = res[g]
        cv, cu = (q, p) if swp else (p, q)
        P, Q = sv_ * cv, su_ * cu
        # orientation with exponent corner (i, j) = x0 + i P + j Q
        x0 = next(x0 for x0, PP, QQ in sc.orientations(x, p, q) if PP == P and QQ == Q)
        for i in (0, 1):
            for j in (0, 1):
                (L if (i + j) % 2 == 0 else R).append((t[i + 2 * j] * k, x0 + i * P + j * Q))
    return (L, R), f"A={A} ({A / N:.3f} N), G={G}"


if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    for n in range(a, b + 1, step):
        t0 = time.time()
        sol, msg = construct(n)
        ok = check(n, *sol, 0)[0] if sol else False
        print(n, ok, msg, f"{time.time() - t0:.1f}s", flush=True)
