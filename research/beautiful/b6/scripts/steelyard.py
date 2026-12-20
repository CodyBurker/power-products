"""B6 candidate STEELYARD: the balance layer of Free Sixes without sorting, without the greedy and
with ONE coin instead of the bank.  Inventory, packing and placement are those of build.py
(free6=True); only the sides and the orders of the triples and of one coin are chosen here.

Rules (no search, no sorting by |D|):
 1. every coin in its zero order, except the first one (the tuning coin);
 2. slide triples (s', -v', b'): all have torque Delta; sides alternate in index order;
 3. fives, sixes, the other quads, the 1-triple: baseline orders; sides alternate inside each kind
    (index order);
 4. fold triples in the baseline order (s, -b, v): torques v - s form an AP of step -6 (all odd).
    2k of them form the steelyard; the last one or two leave it when the parities require
    (order (s,-b,v), odd torque, or order (-b,v,s), even torque C);
 5. R = total of 2, 3 and the triples that left; the tuning coin takes the value that makes
    R + coin = 6M with M = k (mod 2); the steelyard's plus signs are a block of k consecutive
    triples with one gap, placed so that its torque is -6M.
Fails (raises) iff |M| > k^2 or there is no coin."""
import sys
import build as B

def torque(t):
    return sum(j * s * e for j, (e, s) in enumerate(t))

COIN = {0: lambda x: [(x + 2, -1), (x, +1), (x + 6, +1), (x + 4, -1)],
        8: lambda x: [(x, +1), (x + 2, -1), (x + 4, -1), (x + 6, +1)],
        10: lambda x: [(x, +1), (x + 4, -1), (x + 2, -1), (x + 6, +1)],
        6: lambda x: [(x + 4, -1), (x, +1), (x + 6, +1), (x + 2, -1)]}

def balance(n, stats=None):
    lhs0, rhs0, info = B.build(n, free6=True)         # inventory + placement (its balance is discarded)
    items = info['items']
    slide, fold, one, five, six, quad, coin = [], [], [], [], [], [], []
    for it in items:
        ex = sorted(e for e, _ in it['tile'])
        k = it['kind']
        if k == 'triple':
            if ex[0] == 1:
                it['tile'] = [(1, +1), (ex[2], -1), (ex[1], +1)]
                one.append(it)
            else:
                ev = [e for e in ex if e % 2 == 0][0]
                if ev == ex[2]:
                    it['tile'] = [(ex[0], +1), (ex[2], -1), (ex[1], +1)]      # (s', -v', b'): Delta
                    slide.append(it)
                else:
                    s, v, b = ex[0], ev, ex[2]
                    it['tile'] = [(s, +1), (b, -1), (v, +1)]                  # (s, -b, v): v - s
                    fold.append(it)
        elif k == 'five':
            five.append(it)
        elif k == 'six':
            six.append(it)
        elif k == 'coin':
            it['tile'] = COIN[0](it['x'])
            coin.append(it)
        else:
            quad.append(it)
    if not coin:
        raise B.Fail("no coin")
    slide.sort(key=lambda it: it['tile'][0][0])
    fold.sort(key=lambda it: it['tile'][0][0])
    five.sort(key=lambda it: min(e for e, _ in it['tile']))
    six.sort(key=lambda it: min(e for e, _ in it['tile'] if e % 2 == 0) if any(e % 2 == 0 for e, _ in it['tile']) else 0)
    R = 0
    for fam in (slide, five, six, quad, one):
        for i, it in enumerate(fam):
            it['side'] = +1 if i % 2 == 0 else -1
            R += it['side'] * torque(it['tile'])
    for it in coin:
        it['side'] = +1
    # the triples that leave the steelyard
    f = len(fold)
    out = []
    if f % 2 == 0 and R % 2 == 1:
        out = [('A', fold[-1]), ('B', fold[-2])]
    elif f % 2 == 1:
        out = [('A' if R % 2 == 1 else 'B', fold[-1])]
    yard = fold[:f - len(out)]
    for kind, it in out:
        (s, _), (b, _), (v, _) = it['tile']
        if kind == 'B':
            it['tile'] = [(b, -1), (v, +1), (s, +1)]                          # torque s + b = C, even
        it['side'] = -1 if R > 0 else +1
        R += it['side'] * torque(it['tile'])
    assert R % 2 == 0 and len(yard) % 2 == 0
    k = len(yard) // 2
    # tuning coin: R + cval = 6 M, M = k mod 2
    for cval in (0, 6, -6, 8, -8, 10, -10):
        if (R + cval) % 12 == (6 * k) % 12:
            break
    else:
        raise B.Fail("coin: no value")
    c0 = coin[0]
    c0['tile'] = COIN[abs(cval)](c0['x'])
    c0['side'] = +1 if torque(c0['tile']) == cval else -1
    M = (R + cval) // 6
    if stats is not None:
        stats.update(R=R, k=k, M=M, N=2 * n, need=abs(M), cap=k * k, left=len(out))
    if abs(M) > k * k:
        raise B.Fail(f"steelyard: |M| = {abs(M)} > k^2 = {k * k}")
    # steelyard: torques A0 - 6 i (i = 0..2k-1); plus set P with sum T: total = A0*0 - 6*(2T - k(2k-1)) = -6M
    if k:
        T = (M + k * (2 * k - 1)) // 2
        extra = T - k * (k - 1) // 2
        q, r = divmod(extra, k) if k else (0, 0)
        P = set(range(q, q + k - r)) | set(range(q + k - r + 1, q + k + 1))
        assert len(P) == k and sum(P) == T
        for i, it in enumerate(yard):
            it['side'] = +1 if i in P else -1
    total = sum(it['side'] * torque(it['tile']) for it in items)
    if total != 0:
        raise B.Fail(f"total {total}")
    lhs, rhs = [], []
    cols = {}
    N = 2 * n
    for kk in range(1, N // 4 + 1, 2):
        col, x = [], kk
        while x <= N:
            col.append(x); x *= 2
        cols[kk] = col
    # the cells of each item are recovered from build's own pairs (base -> exponent is unchanged
    # as a SET per tile only if the order is unchanged; so recompute the cells from col/pos)
    cols[1] = cols[1][1:]
    if n % 8 == 6:
        cols[1].pop()
    if info['p']:
        cols[info['p']] = cols[info['p']][1:]
    for base, e, side in info['fixed']:
        (lhs if side > 0 else rhs).append((base, e))
    for it in items:
        col = cols[it['col']]
        for j, (e, s) in enumerate(it['tile']):
            (lhs if s * it['side'] > 0 else rhs).append((col[it['pos'] + j], e))
    return lhs, rhs, info

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    fails, inv_fail, worst = [], 0, 0.0
    for n in range(lo, hi + 1):
        st = {}
        try:
            B.build(n, free6=True)
        except B.Fail:
            inv_fail += 1
            continue
        try:
            lhs, rhs, info = balance(n, st)
            if not B.verify(n, lhs, rhs):
                raise B.Fail("CHECK FAILED")
            worst = max(worst, st['need'] / max(1, st['cap']))
        except B.Fail as ex:
            fails.append(n)
            if '-q' not in sys.argv:
                print(n, n % 8, "FAIL", ex, st, flush=True)
    print(f"range {lo}..{hi}: baseline inventory fails {inv_fail}; steelyard failures {len(fails)}, last {fails[-1] if fails else None}; "
          f"max |M|/k^2 among successes {worst:.3f}")
