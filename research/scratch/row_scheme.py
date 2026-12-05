"""Row scheme for the exponent partition (E'') — research prototype.

Goal: a partition of the exponent set E into additive squares in which every step is an explicit
rule with a finite-check proof, as an alternative to the greedy of explicit_construct.py.

Structure (rows = residue classes mod 210):
  * E_low = E below M, where [M, top] is the full top interval I of E.
  * rough rows (gcd(x, 210) = 1): above A/6 every rough number is in E, so each rough row is an
    arithmetic progression with step 210.  Consecutive members give pairs (x, x + 210); any two
    pairs with the same difference form a square.
  * shallow non-rough elements (valuations below DEEP): their rows mod 210 have periodic level
    patterns (dense part of E); consecutive members of a row are paired.
  * deep elements Y (some v_p >= DEEP[p]): sparse.  Odd ones are absorbed one by one by a square
    {y, a, b, a + b - y} of unused rough numbers; even ones are paired consecutively and each pair
    (e, e + D) gets a rough partner pair (o, o + D).  Holes in a rough row are placed, when
    possible, so that runs between holes have even length (then no pair crosses a hole).
  * all pairs are grouped by difference, consecutively by position, into squares; odd leftovers
    (one pair per difference, the top element of odd rows) go to the top set T;
  * T is absorbed by the top interval: pairs (y, z) of T get partner pairs (t, t + z - y) in I,
    and I minus the partners is cut by the greedy (an interval with a few holes).
Returns (squares, stats) or (None, reason).  Squares are (x, p, q) = {x, x+p, x+q, x+p+q}.
"""
from collections import defaultdict
from math import gcd

DEEP = {2: 7, 3: 4, 5: 3, 7: 3}
WIN = [1500]


def vp(x, p):
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def is_deep(x):
    return any(vp(x, p) >= k for p, k in DEEP.items())


def sq_of_pairs(a, b, d):
    """Two disjoint pairs (a, a+d), (b, b+d), a < b, as a square (x, p, q)."""
    if b > a + d:
        return (a, d, b - a)
    return (a, b - a, d)


PMAX = [840]      # max difference of a pair inside a row (non-rough rows)
GMAX = [2000]     # max distance between two equal-difference pairs grouped into a square
TOPZONE = [1500]
KEEP_D = ()  # leftovers within TOPZONE below M go to the top set T


def group_pairs(pairs, squares, pending):
    """pairs: dict d -> list of lower ends.  Group consecutive equal-difference pairs that are at
    most GMAX apart; the others are returned in `pending` (d -> list)."""
    for d, xs in pairs.items():
        xs.sort()
        i = 0
        while i < len(xs):
            if i + 1 < len(xs) and xs[i + 1] - xs[i] <= GMAX[0]:
                squares.append(sq_of_pairs(xs[i], xs[i + 1], d))
                i += 2
            else:
                pending[d].append(xs[i])
                i += 1


def _pair_row(xs, M, out_pairs, Y, T):
    """Pair consecutive members of a sorted row when they are at most PMAX apart."""
    i = 0
    while i < len(xs):
        if i + 1 < len(xs) and xs[i + 1] - xs[i] <= PMAX[0]:
            out_pairs[xs[i + 1] - xs[i]].append(xs[i])
            i += 2
        else:
            (T if xs[i] >= M - TOPZONE[0] else Y).append(xs[i])
            i += 1


def row_scheme(E, greedy, force=()):
    import bisect
    E = sorted(E)
    Es = set(E)
    top = E[-1]
    M = top
    while M - 1 in Es:
        M -= 1
    low = [x for x in E if x < M]
    st = {'M': M, 'top': top}
    rough = [x for x in low if gcd(x, 210) == 1]
    nonrough = [x for x in low if gcd(x, 210) != 1]
    squares, T, Y = [], [], list(force)
    fset = set(force)
    # phase A: non-rough rows
    rows = defaultdict(list)
    for x in nonrough:
        if x not in fset:
            rows[x % 210].append(x)
    pairs = defaultdict(list)
    for r, xs in rows.items():
        xs.sort()
        _pair_row(xs, M, pairs, Y, T)
    pending = defaultdict(list)
    group_pairs(pairs, squares, pending)
    for d in [d for d in pending if d not in KEEP_D]:   # rare differences: dissolve into Y
        for a_ in pending.pop(d):
            for x in (a_, a_ + d):
                (T if x >= M - TOPZONE[0] else Y).append(x)
    # parity of the even elements of Y: fix by pulling one even element out of an even row
    yev = sorted(y for y in Y if y % 2 == 0)
    if len(yev) % 2 and len(force) < 4:
        e = yev[-1]
        cand = sorted((abs(a_ - e), a_) for a_s in pairs.values() for a_ in a_s
                      if a_ % 2 == 0 and a_ not in fset and a_ < M - TOPZONE[0])
        for _, a_ in cand[:3]:
            res = row_scheme(E, greedy, tuple(force) + (a_,))
            if res[0] is not None:
                return res
    # rough rows: levels per row; cells outside the main (longest) run of a row go to Y
    lev = defaultdict(list)
    for x in rough:
        lev[x % 210].append(x // 210)
    free = set()
    for r, ls in lev.items():
        ls.sort()
        runs, cur = [], [ls[0]]
        for l in ls[1:]:
            if l == cur[-1] + 1:
                cur.append(l)
            else:
                runs.append(cur)
                cur = [l]
        runs.append(cur)
        main = max(runs, key=len)
        for run in runs:
            for l in run:
                (free.add if run is main else Y.append)(r + 210 * l)
    st['Y'] = len(Y)
    rowfree = {r: sorted(x // 210 for x in free if x % 210 == r) for r in lev}

    def ok(x):
        """Removing rough cell x keeps every non-final run of its row even."""
        r, lv = x % 210, x // 210
        ls = rowfree[r]
        i = bisect.bisect_left(ls, lv)
        if i == len(ls) or ls[i] != lv:
            return False
        j = i
        while j > 0 and ls[j - 1] == ls[j] - 1:
            j -= 1
        k = i
        while k + 1 < len(ls) and ls[k + 1] == ls[k] + 1:
            k += 1
        final = k == len(ls) - 1
        return (i - j) % 2 == 0 and (final or (k - i) % 2 == 0)

    def take(x):
        free.discard(x)
        ls = rowfree[x % 210]
        del ls[bisect.bisect_left(ls, x // 210)]

    def untake(x):
        free.add(x)
        bisect.insort(rowfree[x % 210], x // 210)
    cs_all = sorted(free)

    def window(lo, hi):
        i, j = bisect.bisect_left(cs_all, lo), bisect.bisect_right(cs_all, hi)
        return [c for c in cs_all[i:j] if c in free]

    def absorb_odd(y, strict):
        """Square {y, a, b, a+b-y} of free rough cells with the smallest top a+b-y."""
        cs = window(y + 1, y + WIN[0])
        best = None
        for ia, a_ in enumerate(cs):
            if best and 2 * a_ - y >= best[2]:
                break
            if strict and not ok(a_):
                continue
            if strict:
                take(a_)
            for b_ in cs[ia + 1:]:
                c = a_ + b_ - y
                if best and c >= best[2]:
                    break
                if b_ not in free or c not in free or c <= b_ or (strict and not ok(b_)):
                    continue
                if strict:
                    take(b_)
                    good = ok(c)
                    untake(b_)
                else:
                    good = True
                if good:
                    best = (a_, b_, c)
                    break
            if strict:
                untake(a_)
        return best

    def absorb_even(e1, D, strict):
        for o in window(e1 + 1, e1 + WIN[0]):
            if o + D not in free:
                continue
            if not strict:
                return o
            if ok(o):
                take(o)
                good = ok(o + D)
                untake(o)
                if good:
                    return o
        return None
    nopar = fail = maxD = 0
    Y.sort()
    yodd = [y for y in Y if y % 2]
    yeven = [y for y in Y if y % 2 == 0]
    if len(yeven) % 2:
        T.append(yeven.pop())
    events = sorted([(y, 'o', y) for y in yodd] +
                    [(e1, 'e', e2) for e1, e2 in zip(yeven[0::2], yeven[1::2])])
    rounds = 0
    phaseC_sq = []
    while True:
        rounds += 1
        for y, kind, z in events:
            if kind == 'o':
                best = absorb_odd(y, True)
                if best is None:
                    nopar += 1
                    best = absorb_odd(y, False)
                if best is None:
                    fail += 1
                    T.append(y)
                    continue
                for x in best:
                    take(x)
                squares.append((y, best[0] - y, best[1] - y))
            else:
                D = z - y
                maxD = max(maxD, D)
                o = absorb_even(y, D, True)
                if o is None:
                    nopar += 1
                    st['nopar_even'] = st.get('nopar_even', 0) + 1
                    o = absorb_even(y, D, False)
                if o is None:
                    fail += 1
                    T += [y, z]
                    continue
                take(o)
                take(o + D)
                squares.append(sq_of_pairs(y, o, D))
        # odd non-final runs of rough rows: their top cell becomes a new odd event
        nxt = []
        for r, ls in rowfree.items():
            i = 0
            while i < len(ls):
                k = i
                while k + 1 < len(ls) and ls[k + 1] == ls[k] + 1:
                    k += 1
                if k < len(ls) - 1 and (k - i + 1) % 2:
                    nxt.append(r + 210 * ls[k])
                i = k + 1
        # phase C: rough rows -> pairs, plus pending pairs; unmatched low pairs -> new events
        pairs = defaultdict(list)
        Tc = []
        for r, ls in rowfree.items():
            xs = [r + 210 * l for l in ls if r + 210 * l not in nxt]
            if len(xs) % 2:
                Tc.append(xs.pop())
            for a_, b_ in zip(xs[0::2], xs[1::2]):
                pairs[b_ - a_].append(a_)
        for d, xs in pending.items():
            pairs[d] += xs
        pend2 = defaultdict(list)
        phaseC_sq = []
        group_pairs(pairs, phaseC_sq, pend2)
        low_unmatched = []
        for d, xs in pend2.items():
            for a_ in xs:
                if a_ < M - TOPZONE[0] and rounds < 6:
                    low_unmatched.append((a_, d))
                else:
                    Tc += [a_, a_ + d]
        if (not nxt and not low_unmatched) or rounds >= 6:
            T += Tc + nxt
            squares += phaseC_sq
            break
        # dissolve: remove from pending / rough rows and re-absorb
        for x in nxt:
            take(x)
        ev = [(x, 'o', x) for x in nxt]
        for a_, d in low_unmatched:
            if a_ in pending.get(d, []):
                pending[d].remove(a_)
                elems = [a_, a_ + d]
            else:                       # a rough pair
                elems = [a_, a_ + d]
                for x in elems:
                    take(x)
            for x in elems:
                if x % 2:
                    ev.append((x, 'o', x))
                else:
                    ev.append((x, 'E', x))
        evens = sorted(x for x, k, _ in ev if k == 'E')
        ev = [e for e in ev if e[1] == 'o']
        if len(evens) % 2:
            T.append(evens.pop())
        ev += [(e1, 'e', e2) for e1, e2 in zip(evens[0::2], evens[1::2])]
        events = sorted(ev)
    st.update(parity_fallbacks=nopar, absorb_fail=fail, max_even_D=maxD, rounds=rounds)
    # top absorption
    T.sort()
    st['T'] = len(T)
    st['T_low'] = sum(1 for x in T if x < M - TOPZONE[0])
    I = set(range(M, top + 1))
    if len(T) % 2:
        T.append(M)
        I.discard(M)
    Il = sorted(I)
    for y, z in zip(T[0::2], T[1::2]):
        D = z - y
        t = next((t for t in Il if t > z and t in I and t + D in I), None)
        if t is None:
            return None, f"top absorption failed for D={D} {st}"
        I.discard(t)
        I.discard(t + D)
        squares.append(sq_of_pairs(y, t, D))
    rest, stuck = greedy(sorted(I))
    if rest is None:
        return None, f"top interval with holes stuck at {stuck} {st}"
    squares += rest
    st['max_span'] = max(p + q for x, p, q in squares)
    return squares, st
