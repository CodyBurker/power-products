"""C6 candidate FREE COLUMN: column 1 needs no zero sums, so it takes whatever is left over.
(Leftovers = "crumbs"; N's word "purse" means the bank of coins, so it is not used here.)

Free Sixes (N's build.py) with these changes -- no n mod 8 anywhere, no bit h, no window quad, no
loose-exponent rule, no 1-triple, no 1^(2^t), no hole pair:
  * columns m >= 3 are tiled by zero-sum tiles exactly as before (fold, slide, fives, free sixes, quads);
  * every odd free run sheds its top member; an odd number of O-dominoes sheds the top O-domino; an odd
    number of pairs of difference 4 sheds the top one; these LEFTOVERS go on the cells 1, 2, 4, ... of
    column 1 (largest on the cell 1), each on its own, with torque level * exponent; the rest of
    column 1 is filled with quads like every other column;
  * d = +1: the top cell 2^t of column 1 is itself a leftover;
  * d = -1: the square (p^2)^n = p^(2n) (n = top of S, 2n = top of V; p^2 leaves a hole in a free
    run, harmless here).  Options: --coin (coin square), --plainlow ((p^2)^sigma = p^(2 sigma)).
It never searches; a violated obligation raises Fail.  Exact check as in build.py.

Usage: build_fc.py N [--full] | build_fc.py LO HI [-q]
"""
import sys
from math import isqrt
from build_c import Fail, oddpart, runs_of, torque, tq, verify


def build(n, pick=(3, 4), order="desc", offset=False, sq="plain", fine=False, vpick="bottom", balance="rule", pointers=()):
    N = 2 * n
    t = N.bit_length() - 1
    cols = {}
    for k in range(1, N // 4 + 1, 2):
        col, x = [], k
        while x <= N:
            col.append(x)
            x *= 2
        cols[k] = col
    exps = set(x for x in range(1, N + 1) if 4 * oddpart(x) > N)
    d = (N - len(exps)) - n
    left = []                                  # the leftovers, for column 1
    p = None
    if d == 1:
        left.append(cols[1].pop())             # one cell too many: 2^t is a leftover
    if d == -1:
        p = isqrt(max(n - 8, 1)) if pick == "S" else isqrt(N * pick[0] // pick[1])   # p^2 + 8 <= n
        if p % 2 == 0:
            p -= 1
        if sq == "hinge":
            # the HINGE: no square.  r = the largest odd number <= N/4; the number 3r (an exponent of
            # the frame) becomes a base that belongs to the columns r and 3 at once.  Its piece:
            # the cells r, 2r, 3r, 4r and 3, 6, 12 with seven consecutive odd exponents.
            p = None
            rh = N // 4 - 1 + (N // 4) % 2
            if rh <= 3 or len(cols[rh]) != 3 or len(cols[3]) < 6:
                raise Fail("hinge: columns too short")
            hcells = [3 * rh, 2 * rh, 12, rh, 4 * rh, 3, 6]
            del cols[rh]
            cols[3] = cols[3][3:]
        elif 4 * p * p <= N:
            raise Fail("square: p^2 <= N/4")
        elif sq == "coin":
            sqcells = cols[p][:2]
            cols[p] = cols[p][2:]
        else:                                  # plain square (p^2)^e = p^(2e): only the cell p
            cols[p] = cols[p][1:]
    L = {k: len(c) for k, c in cols.items() if k >= 3}
    if not L or min(L.values()) < 3:
        raise Fail("a column has fewer than 3 usable cells")
    m = sum(1 for k in L if L[k] % 2 == 1)
    F = sum(1 for k in L if L[k] % 4 == 1)
    H = sum(1 for k in L if L[k] % 4 == 2)
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    S = (tau - sigma) // 2 + 1
    plain = 1 if (d == -1 and sq == "plain") else 0
    low = 1 if (d == -1 and sq == "plainlow") else 0
    c = S - m - 2 * plain - low                # plain square: S and V lose their tops n and 2n
    a = m - c                                  # (plainlow: their bottoms sigma and 2 sigma)
    sig0 = sigma
    sigma = sigma + 2 * low
    if c < 1 or a < F:
        raise Fail(f"counts: a={a} c={c} F={F}")
    free = set(exps)

    def take(xs, what):
        for x in xs:
            if x not in free:
                raise Fail(f"{what}: {x} is not available")
            free.discard(x)

    triples, fives_stub, sixes = [], [], []
    for i in range(a):
        s, v = sigma + 2 * i, 2 * sigma + 4 * (a - 1 - i)
        if i < F:
            take([s, v, s + v + 4], "five")
            fives_stub.append((s, v, s + v + 4))
        else:
            take([s, v, s + v], "fold")
            triples.append(('fold', [(s, +1), (s + v, -1), (v, +1)]))
    for j in range(c):
        b, v = tau + 2 + 2 * j, 2 * tau - 4 * plain - 4 * (c - 1 - j)
        take([v - b, b, v], "slide")
        triples.append(('slide', [(v - b, +1), (v, -1), (b, +1)]))
    info = dict(n=n, N=N, d=d, sigma=sigma, tau=tau, S=S, m=m, F=F, H=H, a=a, c=c, p=p)
    sqitem = None
    if low:
        q = p * p
        take([q, sig0, 2 * sig0], "square")
        sqitem = dict(kind='square', cells=[q, p], levels=[0, 0], tile=[(sig0, +1), (2 * sig0, -1)])
        info['square'] = (q, sig0, 2 * sig0)
    elif plain:
        # the plain square (p^2)^n = p^(2n): exponents n = top of S, 2n = top of V; p^2 leaves a
        # hole in a free run, which is harmless here (odd runs shed their tops)
        q = p * p
        take([q, n, N], "square")
        sqitem = dict(kind='square', cells=[q, p], levels=[0, 0], tile=[(n, +1), (N, -1)])
        info['square'] = (q, n, N)
    elif d == -1 and sq == "hinge":
        x = 3 * rh
        e = x - 8                              # 3r and the seven odd numbers below it
        take([x] + [e + k for k in (-6, -4, -2, 0, 2, 4, 6)], "hinge")
        sqitem = dict(kind='square', cells=hcells, levels=[0, 1, 2, 0, 2, 0, 1],
                      tile=[(e, +1), (e - 6, +1), (e + 6, +1), (e - 2, -1), (e - 4, -1), (e + 4, -1), (e + 2, -1)])
        info['square'] = ('hinge', rh, x, e)
    elif d == -1:
        # the coin square: p^2 and the next three odd numbers;  (p^2)^e * 2^g = p^f * (2p)^g
        q = p * p
        f, e, g = q + 2, q + 4, q + 6
        take([q, f, e, g], "coin square")
        sqitem = dict(kind='square', cells=[q] + sqcells, levels=[0, 0, 1],
                      tile=[(e, +1), (f, -1), (g, -1)])
        info['square'] = (q, e, f, g)
    # ---------------- the fine weight (option): v - 1, v, v + 1, v + 3 for the cells 1, 2, 4, 8,
    # v = the bottom (or top) of the free run W of track V
    fw = None
    if fine:
        Vf = sorted(x for x in free if x % 2 == 0)
        if not Vf:
            raise Fail("fine weight: no free member of V")
        v = Vf[0] if vpick == "bottom" else Vf[-1] if vpick == "top" else Vf[len(Vf) // 2]
        fw = [v - 1, v, v + 1, v + 3]
        take(fw, "fine weight")
        info['fine'] = fw
    # ---------------- decreed pointers (option, for the steelyard on the free column): member number
    # k (k even: an even number of members below it) of the j-th free run of track O is taken out
    # before the closure and goes to column 1 like every leftover.
    info['pointers'] = []
    if pointers:
        RO0 = runs_of([x for x in free if x % 2], 2)
        for j_, k_ in pointers:
            lo_r, hi_r = RO0[j_]
            x = lo_r + 2 * k_
            if k_ % 2 or x > hi_r:
                raise Fail("pointer: bad index")
            take([x], "pointer")
            left.append(x)
            info['pointers'].append(x)
    # ---------------- closure: odd runs shed their tops
    RO = runs_of([x for x in free if x % 2], 2)
    RV = runs_of([x for x in free if x % 2 == 0], 4)
    info['free_O'] = [(lo, hi, (hi - lo) // 2 + 1) for lo, hi in RO]
    info['free_V'] = [(lo, hi, (hi - lo) // 4 + 1) for lo, hi in RV]
    dom2, dom4 = [], []
    RO2 = []
    for step, R, out in ((2, RO, dom2), (4, RV, dom4)):
        for lo, hi in R:
            length = (hi - lo) // step + 1
            if length % 2:
                left.append(hi)
                hi -= step
                length -= 1
            if step == 2:
                RO2.append((lo, hi))
            for i in range(0, length, 2):
                out.append((lo + step * i, lo + step * (i + 1)))
    dom2.sort()
    if len(dom2) % 2:
        left.extend(dom2.pop())                # odd number of O-dominoes: the top one is left over
    # ---------------- free sixes
    if len(dom4) < H:
        raise Fail("free sixes: not enough V-dominoes")
    if H:
        b_low = 3 * sigma + 2 * a - 2          # the lowest b of the fold
        lo23 = [r for r in RO2 if r[1] < b_low]
        if not lo23:
            raise Fail("free sixes: no O-run under the fold's b")
        top = lo23[-1][1]                      # O-blocks from the top of the run under the fold's b
        for k in range(H):
            w = dom4[k][0]
            x = top - 6 - 8 * k
            if (x, x + 2) not in dom2 or (x + 4, x + 6) not in dom2:
                raise Fail("free sixes: O-block not available")
            dom2.remove((x, x + 2))
            dom2.remove((x + 4, x + 6))
            sixes.append([(x, +1), (x + 2, -1), (w + 4, +1), (w, -1), (x + 6, -1), (x + 4, +1)])
    d4 = dom4[H:]
    # ---------------- fives
    recut = 0
    i = len(dom2) - 2
    while len(d4) < F:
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
    fives = []
    for (s, v, b4), (x, x4) in zip(fives_stub, d4):
        fives.append([(x4, +1), (x, -1), (s, +1), (b4, -1), (v, +1)])
    d4 = sorted(d4[F:])
    if len(d4) % 2:
        left.extend(d4.pop())                  # odd number of pairs of difference 4: the top one
    quads = []
    for lst in (sorted(dom2), d4):
        if len(lst) % 2:
            raise Fail("an odd number of pairs of one difference")
        for i in range(0, len(lst), 2):
            quads.append((lst[i], lst[i + 1]))
    # ---------------- packing
    heads = {3: [tile for _, tile in triples], 1: fives, 2: sixes}
    counts = {3: len(heads[3]), 1: len(heads[1]), 2: len(heads[2])}
    need = {r: sum(1 for k in L if L[k] % 4 == r) for r in (1, 2, 3)}
    if counts != need:
        raise Fail(f"inventory {counts} != demand {need}")
    items, bank = [], []
    qi = 0

    def put_quads(k, pos, top):
        nonlocal qi
        while pos < top:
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
        if pos != top:
            raise Fail(f"packing: column {k} does not come out")

    for k in sorted(L, key=lambda k: (-L[k], k)):
        pos = 0
        if L[k] % 4:
            tile = heads[L[k] % 4].pop()
            items.append(dict(col=k, pos=0, tile=tile, kind={3: 'triple', 1: 'five', 2: 'six'}[L[k] % 4]))
            pos = len(tile)
        put_quads(k, pos, L[k])
    # ---------------- column 1: the leftovers, then quads
    r = len(left)
    info['left'] = sorted(left, reverse=True)
    base = 4 if fine else 0                    # the fine weight sits on the cells 1, 2, 4, 8
    if base + r > len(cols[1]):
        raise Fail(f"column 1: {base + r} leftovers for {len(cols[1])} cells")
    lo_ = sorted(left, reverse=(order == "desc"))
    for j, e in enumerate(lo_):
        items.append(dict(kind='crumb', cells=[cols[1][base + j]], levels=[base + j], tile=[(e, +1)]))
    put_quads(1, base + r, len(cols[1]))
    if qi != len(quads):
        raise Fail("packing: quads left over")
    if sqitem is not None:
        items.append(sqitem)
    # ---------------- balance: parity switch, greedy, bank (as in build.py)
    # offset=True: the crumbs and the square are NOT turned over; their total excess E is a fixed
    # offset from which the scale starts (Lean: balance_blocks_offset).
    fixed_items = [it for it in items if it['kind'] in ('crumb', 'square')] if offset else []
    for it in fixed_items:
        it['side'] = +1
    E = sum(tq(it) for it in fixed_items)
    info['E'] = E
    if balance == "search":
        # SMALL EXAMPLES ONLY, and declared: the layout is by the rules, the balance is SEARCHED --
        # over the order of the leftovers on their cells of column 1, the two orders of each triple,
        # the four orders of each coin and the side of every item.  Not part of the candidate's rules.
        from itertools import permutations, product
        crumbs = [it for it in items if it['kind'] == 'crumb']
        rest = [it for it in items if it['kind'] != 'crumb']
        opts = []
        for it in rest:
            o = [it['tile']]
            if it['kind'] == 'triple':
                (s_, _), (b_, _), (v_, _) = it['tile']
                o.append([(b_, -1), (v_, +1), (s_, +1)])
            if it['kind'] == 'coin':
                x = it['x']
                o = [[(x + 2, -1), (x, +1), (x + 6, +1), (x + 4, -1)], [(x, +1), (x + 2, -1), (x + 4, -1), (x + 6, +1)],
                     [(x, +1), (x + 4, -1), (x + 2, -1), (x + 6, +1)], [(x + 4, -1), (x, +1), (x + 6, +1), (x + 2, -1)]]
            opts.append(o)
        exps_c = [it['tile'][0][0] for it in crumbs]
        lev_c = [it['levels'][0] for it in crumbs]
        found = None
        count = 0
        for perm in permutations(exps_c):
            for choice in product(*opts):
                ds = [torque(tl, it.get('levels')) for tl, it in zip(choice, rest)] + [l_ * e_ for l_, e_ in zip(lev_c, perm)]
                reach = {0: ()}
                for dd in ds:
                    new = {}
                    for tot_, sg in reach.items():
                        new.setdefault(tot_ + dd, sg + (1,))
                        new.setdefault(tot_ - dd, sg + (-1,))
                    reach = new
                if 0 in reach:
                    count += 1
                    if found is None:
                        found = (perm, choice, reach[0])
            if found is not None and len(exps_c) > 5:
                break
        if found is None:
            raise Fail("balance search: no balance exists with this layout")
        perm, choice, sg = found
        for it, tl in zip(rest, choice):
            it['tile'] = tl
        for it, e_ in zip(crumbs, perm):
            it['tile'] = [(e_, +1)]
        for it, s_ in zip(rest + crumbs, sg):
            it['side'] = s_
        info['searched'] = count
        lhs, rhs = [], []
        for it in items:
            if 'cells' in it:
                for cell, (e, s_) in zip(it['cells'], it['tile']):
                    (lhs if s_ * it['side'] > 0 else rhs).append((cell, e))
                continue
            col = cols[it['col']]
            for j, (e, s_) in enumerate(it['tile']):
                (lhs if s_ * it['side'] > 0 else rhs).append((col[it['pos'] + j], e))
        info['items'] = items
        return lhs, rhs, info
    if fine:
        # No bank and no parity switch: every tile keeps its written order (a coin, written upwards,
        # has torque 8), the scale leaves |residual| <= 11, and the fine weight pays it exactly:
        # a + 2b - 3c = +-residual with a, b, c on the cells 2, 4, 8 and the fourth on the cell 1.
        for it in bank:
            x = it['x']
            it['tile'] = [(x, +1), (x + 2, -1), (x + 4, -1), (x + 6, +1)]
        order_ = sorted(items, key=lambda it: -abs(tq(it)))
        tail = 0
        for it in reversed(order_):
            dd = abs(tq(it))
            if dd > 11 + tail:
                raise Fail(f"greedy hypothesis: {dd} > 11 + {tail}")
            tail += dd
        rr = 0
        for it in order_:
            dd = tq(it)
            it['side'] = -1 if (rr > 0) == (dd > 0) and dd != 0 else +1
            rr += it['side'] * dd
        info['residual'] = rr
        from itertools import permutations
        for a_, b_, c_, d_ in permutations(fw):
            if abs(a_ + 2 * b_ - 3 * c_) == abs(rr):
                break
        else:
            raise Fail(f"fine weight: residual {rr} out of reach")
        it = dict(kind='fine', cells=cols[1][:4], levels=[0, 1, 2, 3],
                  tile=[(d_, +1), (a_, +1), (b_, +1), (c_, -1)])
        it['side'] = -1 if (a_ + 2 * b_ - 3 * c_) == rr and rr != 0 else +1
        items.append(it)
        if rr + it['side'] * tq(it) != 0:
            raise Fail("fine weight: arithmetic")
        lhs, rhs = [], []
        for it in items:
            if 'cells' in it:
                for cell, (e, s_) in zip(it['cells'], it['tile']):
                    (lhs if s_ * it['side'] > 0 else rhs).append((cell, e))
                continue
            col = cols[it['col']]
            for j, (e, s_) in enumerate(it['tile']):
                (lhs if s_ * it['side'] > 0 else rhs).append((col[it['pos'] + j], e))
        info['items'] = items
        info['quads'] = len(quads)
        info['bank'] = len(bank)
        return lhs, rhs, info
    others = [it for it in items if it['kind'] != 'coin' and not (offset and it['kind'] in ('crumb', 'square'))]
    if len(bank) < 2:
        raise Fail("bank: fewer than 2 coins")
    info['switched'] = False
    if (sum(tq(it) for it in others) + E) % 2:
        for it in others:
            g = it['tile']
            if it['kind'] == 'triple' and (g[2][0] - g[0][0]) % 2:
                (s, _), (b, _), (v, _) = g
                it['tile'] = [(b, -1), (v, +1), (s, +1)]
                info['switched'] = True
                break
        else:
            raise Fail("parity switch: no triple")
    order_ = sorted(others, key=lambda it: -abs(tq(it)))
    cap = 10 * len(bank)
    tail = 0
    for it in reversed(order_):
        dd = abs(tq(it))
        if dd > cap + tail:
            raise Fail(f"greedy hypothesis: {dd} > {cap} + {tail}")
        tail += dd
    if abs(E) > cap + tail:
        raise Fail(f"offset hypothesis: |E| = {abs(E)} > {cap} + {tail}")
    rr = E
    for it in order_:
        dd = tq(it)
        it['side'] = -1 if (rr > 0) == (dd > 0) and dd != 0 else +1
        rr += it['side'] * dd
    info['residual'] = rr
    if abs(rr) > cap or rr % 2:
        raise Fail(f"residual {rr} out of the bank's reach {cap}")
    rem = -rr

    def reach(v, k):
        return v % 2 == 0 and abs(v) <= 10 * k and not (k == 1 and abs(v) in (2, 4)) and not (k == 0 and v)
    for idx, it in enumerate(bank):
        leftk = len(bank) - idx - 1
        for cand in (10, -10, 8, -8, 6, -6, 0):
            if reach(rem - cand, leftk):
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
        rem -= cand
    if rem:
        raise Fail("bank: remainder")
    info['bank'] = len(bank)
    lhs, rhs = [], []
    for it in items:
        if 'cells' in it:
            for cell, (e, s) in zip(it['cells'], it['tile']):
                (lhs if s * it['side'] > 0 else rhs).append((cell, e))
            continue
        col = cols[it['col']]
        for j, (e, s) in enumerate(it['tile']):
            (lhs if s * it['side'] > 0 else rhs).append((col[it['pos'] + j], e))
    info['items'] = items
    info['quads'] = len(quads)
    return lhs, rhs, info


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:] if not x.startswith('-')]
    flags = [x for x in sys.argv[1:] if x.startswith('-')]
    OFFSET = '--offset' in flags
    FINE = '--fine' in flags
    VP = 'top' if '--vtop' in flags else 'mid' if '--vmid' in flags else 'bottom'
    SQ = 'coin' if '--coin' in flags else 'hinge' if '--hinge' in flags else ('plainlow' if '--plainlow' in flags else 'plain')
    PICK = "S" if '--S' in flags else (3, 4)       # default: largest odd p with p^2 <= 3N/4 = 3n/2
    if len(args) == 1:
        n = args[0]
        lhs, rhs, info = build(n, pick=PICK, offset=OFFSET, sq=SQ, fine=FINE, vpick=VP)
        ok = verify(n, lhs, rhs, big=n <= 600)
        for key in ('n', 'd', 'sigma', 'tau', 'S', 'm', 'F', 'H', 'a', 'c', 'p', 'free_O', 'free_V', 'left',
                    'recut', 'quads', 'bank', 'switched', 'residual', 'fine'):
            print(f"{key} = {info.get(key)}")
        if 'square' in info:
            print("square =", info["square"])
        print("exact check against the original statement:", "OK" if ok else "FAILED")
        if '--full' in flags:
            print("LHS:", " ".join(f"{a}^{b}" for a, b in sorted(lhs)))
            print("RHS:", " ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    else:
        lo, hi = args
        fails = []
        hist = {}
        for n in range(lo, hi + 1):
            try:
                lhs, rhs, info = build(n, pick=PICK, offset=OFFSET, sq=SQ, fine=FINE, vpick=VP)
                if not verify(n, lhs, rhs):
                    raise Fail("CHECK FAILED")
                hist[len(info['left'])] = hist.get(len(info['left']), 0) + 1
            except Fail as ex:
                fails.append(n)
                if '-q' not in flags:
                    print(n, n % 8, "FAIL", ex, flush=True)
        print(f"range {lo}..{hi}: {hi - lo + 1 - len(fails)} ok, {len(fails)} failures; last failure "
              f"{fails[-1] if fails else None}; leftovers histogram {dict(sorted(hist.items()))}")
