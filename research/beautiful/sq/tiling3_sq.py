"""SQ copy of Agent G head tiling3.py (exp/beauty-g 6fa3dcc) + opts['p'] = explicit p.
Tiling v3 (Agent G, round 3): column 1 is an ordinary column; no junk.

Untrusted discovery aid + exact checker.  The construction is stated in TILING3.md.

Every column (column 1 included: levels 1..t) is a stack of zero-sum tiles: one head tile chosen
by the height mod 4 (five / six / triple), then quads.  Cell 1 (level 0) carries z, or 2^t
(n = 6 mod 8); for n = 2 mod 8 the number 1 is an exponent inside the triple {1, v | v+1}.
The free set is cut into pairs; quads are two pairs with the same difference.

Usage: python3 tiling3.py LO HI [STEP] [--big] [-q] [-v]
"""
import sys
from math import isqrt
from lite import odd, v2, check, Fail, reachable


def runs(xs, d):
    out = []
    for x in sorted(xs):
        if out and x == out[-1][1] + d:
            out[-1][1] = x
        else:
            out.append([x, x])
    return out


def build1(n, opts=None):
    opts = opts or {}
    N = 2 * n
    t = N.bit_length() - 1
    r8 = n % 8
    cols = {}
    for x in range(1, N + 1):
        k = odd(x)
        if 4 * k <= N:
            cols.setdefault(k, []).append(x)
    E = set(x for x in range(1, N + 1) if 4 * odd(x) > N)
    fixed = {}                     # base -> signed exponent (outside the tiles)
    cells = {k: list(c) for k, c in cols.items()}
    cells[1] = [1 << i for i in range(1, t + 1)]          # levels 1..t
    if r8 == 6:                    # (1, 2^t): the top of column 1 becomes the exponent of 1
        cells[1].pop()
        fixed[1] = 1 << t
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    p = None
    if n % 4 == 1:
        # p^2: the odd squares in (N/4, N], nearest to 5N/8 first; variant k takes the k-th
        ps = [q for q in range(3, isqrt(N) + 1, 2) if 4 * q * q > N]
        ps.sort(key=lambda q: (abs(8 * q * q - 5 * N), q))
        k = opts.get('pk', 0)
        if k >= len(ps):
            raise Fail("no p")
        p = ps[k]
        if 'p' in opts:            # SQ: explicit square root p (no search)
            p = opts['p']
            if not (p % 2 == 1 and 4 * p * p > N and p * p <= N):
                raise Fail("bad p")
        cells[p] = cells[p][1:]
    Ls = {k: len(c) for k, c in cells.items()}
    if min(Ls.values()) < 3:
        raise Fail("column of height < 3")
    m = sum(L % 2 for L in Ls.values())
    F = sum(L % 4 == 1 for L in Ls.values())
    H = sum(L % 4 == 2 for L in Ls.values())
    eps = 1 if p else 0
    one = 1 if r8 == 2 else 0       # the triple {1, v | v+1}
    mm = m - one                    # odd tiles from the two runs
    S = (tau - sigma) // 2 + 1
    h = opts.get('h')
    if h is None:                   # shift of the C-run's b' so that c is even
        h = (S - mm - eps) % 2
        if opts.get('r1odd'):       # SQ: make R1 (length c + 2h) ODD; the square then sits in it
            h = (S - mm - eps - 1) % 2
    c = S - mm - eps - h
    a = mm - c
    if a < F or c < 0:
        raise Fail("a < F")
    free = set(E)

    def take(xs):
        for x in xs:
            if x not in free:
                raise Fail(f"element {x} not free")
            free.discard(x)
    tiles = []                      # (kind, list of (value, sign)) ; sign pattern = one order
    fives = []
    for i in range(a):              # A-run  s + v = b
        s, v = sigma + 2 * i, 2 * sigma + 4 * (a - 1 - i)
        if i < F:                   # five  s + v + (x+4) = (b+4) + x, pair (x, x+4) later
            take([s, v, s + v + 4])
            fives.append([s, v, s + v + 4])
        else:
            take([s, v, s + v])
            tiles.append(('tri', [(s, 1), (s + v, -1), (v, 1)]))
    for j in range(c):              # C-run  s' + b' = v'
        b, v = tau + 2 + 2 * h + 2 * j, 2 * tau - 4 * (c - 1 - j)
        if one and j == c - 1:
            pass
        take([v - b, b, v])
        tiles.append(('tri', [(v - b, 1), (v, -1), (b, 1)]))
    x0 = 2 * sigma + 4 * a + 4 * eps
    y0 = x0 - 1 + opts.get('sixshift', 0)
    for j in range(H):              # sixes: the six exponents of an 8-window [y, y+7], y odd
        y = y0 + 8 * j
        if y % 4 == 1:
            take([y, y + 1, y + 2, y + 4, y + 5, y + 6])
            tiles.append(('six', [(y + 2, 1), (y, -1), (y + 4, -1), (y + 6, 1), (y + 1, 1), (y + 5, -1)]))
        else:
            take([y, y + 2, y + 3, y + 4, y + 6, y + 7])
            tiles.append(('six', [(y, 1), (y + 2, -1), (y + 3, -1), (y + 4, 1), (y + 7, 1), (y + 6, -1)]))
    pre = sorted(free)             # SQ: free set before the square / 1-triple
    if opts.get('trace') is not None:
        opts['trace'].update(pre=pre, a=a, c=c, h=h, F=F, H=H, m=m, x0=x0, sigma=sigma, tau=tau, p=p, N=N)
    if p:
        e = sigma + 2 * a
        take([e, 2 * e, p * p])
        free.discard(p * p)
        fixed[p * p] = e
        fixed[p] = -2 * e
    if one:                         # {1, v | v+1}: the number 1 is an exponent
        vs = sorted((x for x in free if x % 4 == 2 and x + 1 in free), reverse=True)
        v = vs[min(opts.get('onev', 0), len(vs) - 1)]
        take([v, v + 1])
        tiles.append(('tri', [(1, 1), (v + 1, -1), (v, 1)]))
    ncells = sum(Ls.values())
    need = ncells - sum(len(g) for _, g in tiles) - 3 * F
    extra = len(free) - need
    if extra not in (0, 1):
        raise Fail(f"count mismatch {extra}")
    zpar = None
    if extra == 1:
        if 1 in fixed:
            raise Fail("z but cell 1 taken")
        zpar = (sum(1 for x in free if x % 2) - 0) % 2   # odd free count must become even
    info = dict(N=N, t=t, m=m, F=F, H=H, a=a, c=c, h=h, p=p, zpar=zpar, sigma=sigma, tau=tau, x0=x0)
    # ---------- the free set: pairs and quads ----------
    pairs, z = tile_free(free, F, zpar, info, opts)
    if zpar is not None:
        fixed[1] = z
    # fives take pairs of difference 4
    d4 = [pq for pq in pairs if pq[1] - pq[0] == 4]
    if len(d4) < F:
        raise Fail("not enough difference-4 pairs for the fives")
    used = set()
    for fv, pq in zip(fives, d4):
        s, v, b4 = fv
        x = pq[0]
        tiles.append(('five', [(x + 4, 1), (x, -1), (s, 1), (b4, -1), (v, 1)]))
        used.add(pq)
    rest = [pq for pq in pairs if pq not in used]
    byd = {}
    for pq in rest:
        byd.setdefault(pq[1] - pq[0], []).append(pq)
    quads = []
    for d, lst in byd.items():
        if len(lst) % 2:
            raise Fail(f"odd number of pairs of difference {d}")
        lst.sort()
        for i in range(0, len(lst), 2):
            quads.append((lst[i], lst[i + 1]))
    # ---------- pack the columns ----------
    heads = {1: [g for k, g in tiles if k == 'five'], 2: [g for k, g in tiles if k == 'six'],
             3: [g for k, g in tiles if k == 'tri']}
    qi = 0
    items = []
    for k in sorted(Ls, key=lambda k: (-Ls[k], k)):
        L = Ls[k]
        cl = cells[k]
        pos = 0
        if L % 4:
            if not heads[L % 4]:
                raise Fail(f"no head tile of size {L % 4}")
            g = heads[L % 4].pop()
            items.append(dict(cells=cl[:len(g)], vals=g, quad=None))
            pos = len(g)
        while pos < L:
            if qi >= len(quads):
                raise Fail("quads exhausted")
            (A, A2), (B, B2) = quads[qi]
            qi += 1
            items.append(dict(cells=cl[pos:pos + 4], vals=[(A2, -1), (A, 1), (B2, 1), (B, -1)],
                              quad=(A, B, A2 - A)))
            pos += 4
        if pos != L:
            raise Fail("overfull column")
    if any(heads.values()) or qi != len(quads):
        raise Fail("tiles left over")
    balance(items, info)
    f = dict(fixed)
    for it in items:
        for cc, (x, sg) in zip(it['cells'], it['vals']):
            if cc in f:
                raise Fail("base used twice")
            f[cc] = it['sign'] * sg * x
    info['items'] = len(items)
    return f, info


VARIANTS = [{}, {'h': 0}, {'h': 1}] + [{'onev': k} for k in range(1, 12)] + [{'pk': k} for k in range(1, 10)]


def build(n, opts=None):
    """The construction; the variants only move the element v of {1, v | v+1} (n = 2 mod 8)
    or the square p^2 (n = 1 mod 4) down by a few steps."""
    last = None
    for var in VARIANTS:
        if var and 'onev' in var and n % 8 != 2:
            continue
        if var and 'pk' in var and n % 4 != 1:
            continue
        o = dict(opts or {})
        o.update(var)
        try:
            f, info = build1(n, o)
            info['variant'] = var
            return f, info
        except (Fail, ValueError, IndexError, KeyError) as ex:
            last = Fail(f"{type(ex).__name__}: {ex}")
    raise last


def tile_free(free, F, zpar, info, opts):
    """Layer T for the free set.  The free set of each chain is a union of runs.
    * z (if any) is the top of an odd run of the right chain;
    * every other odd run gives up one element at an even offset (a 'single'); two singles u, w
      of one chain are removed together with a pair y < y' of one even run C, taken at offsets
      (even, odd) so that C stays a union of even runs, and with
          y + y' = u + w   (quad {u, w | y, y'})   or   y' - y = |w - u|   (two equal pairs);
    * every run is now even: cut into dominoes (difference 2 in O, 4 in V); two consecutive
      O dominoes {x,x+2},{x+4,x+6} may be re-cut as the difference-4 pairs {x,x+4},{x+2,x+6};
    * fives take difference-4 pairs; the remaining pairs are matched by difference into quads."""
    R = []                                  # runs: [d, r0, L]
    for d, xs in ((2, [x for x in free if x % 2]), (4, [x for x in free if x % 2 == 0])):
        for a, b in runs(xs, d):
            R.append((d, a, (b - a) // d + 1))
    info['runsO'] = [L for d, a, L in R if d == 2]
    info['runsV'] = [L for d, a, L in R if d == 4]
    best = None
    for z, R1, pairs, notes in closures(R, zpar):
        best = (z, R1, pairs, notes)
        break
    if best is None:
        raise Fail("free set: no closure (z / repairs / swap)")
    z, R, pairs, notes = best
    info['z'] = z
    info.update(notes)
    d2, d4 = [], []
    for d, a, L in R:
        if L % 2:
            raise Fail("odd run left")
        for k in range(0, L, 2):
            x = a + d * k
            (d2 if d == 2 else d4).append((x, x + d))
    d2.sort(reverse=True)
    need = F - len(d4) - sum(1 for pq in pairs if pq[1] - pq[0] == 4)
    keep = []
    while need > 0 and len(d2) >= 2:
        p2, p1 = d2[0], d2[1]
        if p2[0] == p1[0] + 4:
            d2 = d2[2:]
            d4 += [(p1[0], p1[0] + 4), (p1[1], p1[1] + 4)]
            need -= 2
        else:
            keep.append(d2.pop(0))
    d2 += keep
    return pairs + d2 + d4, z


def matchings(xs):
    if not xs:
        yield []
        return
    a = xs[0]
    for i in range(1, len(xs)):
        if xs[i][0] != a[0]:
            continue
        for rest in matchings(xs[1:i] + xs[i + 1:]):
            yield [(a, xs[i])] + rest


def closures(R0, zpar):
    """All ways (lazily) to close the free runs: z, repairs of paired odd runs, one swap."""
    odd0 = [r for r in R0 if r[2] % 2]
    if zpar is None:
        zopts = [None]
    else:
        dz = 2 if zpar == 1 else 4
        zopts = [r for r in odd0 if r[0] == dz]
    for zr in zopts:
        R = list(R0)
        z = None
        if zr is not None:
            z = zr[1] + zr[0] * (zr[2] - 1)
            R.remove(zr)
            if zr[2] > 1:
                R.append((zr[0], zr[1], zr[2] - 1))
        odd = [r for r in R if r[2] % 2]
        for M in matchings(odd):
            for R2, pairs in do_repairs(R, M, []):
                notes = dict(repairs=len(M), swap=0)
                if sum(L for d, a, L in R2 if d == 2) % 4 == 2:
                    got = domino_swap(R2)
                    if not got:
                        continue
                    X, (x, x2), C, (y, y2) = got
                    R2 = list(R2)
                    R2.remove(X)
                    R2.extend(split(X, [x, x2]))
                    R2.remove(C)
                    R2.extend(split(C, [y, y2]))
                    pairs = pairs + [tuple(sorted((x, y))), tuple(sorted((x2, y2)))]
                    notes['swap'] = 1
                yield z, R2, pairs, notes


def do_repairs(R, M, pairs):
    if not M:
        if not any(r[2] % 2 for r in R):
            yield R, pairs
        return
    (A, B), rest = M[0], M[1:]
    for u, w, C, y, y2, kind in repair(A, B, [r for r in R if r[2] % 2 == 0 and r[2] >= 2]):
        R2 = list(R)
        for X, el in ((A, u), (B, w)):
            R2.remove(X)
            R2.extend(split(X, [el]))
        R2.remove(C)
        R2.extend(split(C, [y, y2]))
        if kind == 'sum':          # u + w = y + y2: |u - y| = |y2 - w|
            new = [tuple(sorted((u, y))), tuple(sorted((w, y2)))]
        else:                      # y2 - y = |w - u|
            new = [tuple(sorted((u, w))), (y, y2)]
        yield from do_repairs(R2, rest, pairs + new)


def pq_for_sum(run, T):
    """offsets p even < q odd in run with element sum T, or None."""
    d, r0, L = run
    s2 = T - 2 * r0
    if s2 % d:
        return None
    s = s2 // d
    if s % 2 == 0 or not (1 <= s <= 2 * L - 3):
        return None
    p = max(0, s - (L - 1))
    p += p % 2
    q = s - p
    if p < q <= L - 1:
        return r0 + d * p, r0 + d * q
    return None


def domino_swap(R):
    """An O pair and a V pair, each at offsets (even, odd) of one even run, with equal sums."""
    for X in R:
        if X[0] != 2 or X[2] < 2:
            continue
        for C in R:
            if C[0] != 4 or C[2] < 2:
                continue
            lo = max(X[1], C[1])
            hi = min(X[1] + 2 * (X[2] - 1), C[1] + 4 * (C[2] - 1))
            for T in range(2 * lo, 2 * hi + 1, 4):
                a = pq_for_sum(X, T)
                b = pq_for_sum(C, T)
                if a and b:
                    return X, a, C, b
    return None


def split(run, els):
    d, a, L = run
    ks = sorted((x - a) // d for x in els)
    out, prev = [], 0
    for k in ks:
        if k > prev:
            out.append((d, a + d * prev, k - prev))
        prev = k + 1
    if L > prev:
        out.append((d, a + d * prev, L - prev))
    return out


def repair(A, B, evens):
    """Yield (one per run C and kind) u in A, w in B (even offsets) and y < y2 in an even run C
    at offsets (even, odd) with u + w = y + y2 (quad {u, w | y, y2}) or y2 - y = |w - u|."""
    dA, a0, LA = A
    dB, b0, LB = B
    us = [a0 + dA * k for k in range(0, LA, 2)]
    ws = [b0 + dB * k for k in range(0, LB, 2)]
    for C in evens:
        d, r0, L = C
        tmin, tmax = 2 * r0 + d, 2 * r0 + d * (2 * L - 3)
        found = None
        for u in us:
            lo = max(b0, tmin - u)
            hi = min(ws[-1], tmax - u)
            if lo > hi:
                continue
            k0 = (lo - b0 + 2 * dB - 1) // (2 * dB)
            for k in range(k0, k0 + 4):
                w = b0 + 2 * dB * k
                if w > hi:
                    break
                got = pq_for_sum(C, u + w)
                if got:
                    found = (u, w, C, got[0], got[1], 'sum')
                    break
            if found:
                break
        if found:
            yield found
        found = None
        for u in us[:6] + us[-6:]:
            for w in ws[:6] + ws[-6:]:
                e2 = abs(w - u)
                if e2 % d == 0 and (e2 // d) % 2 == 1 and e2 // d <= L - 1:
                    found = (u, w, C, r0, r0 + e2, 'diff')
                    break
            if found:
                break
        if found:
            yield found


def dsum(it):
    return sum(v2(cc) * sg * x for cc, (x, sg) in zip(it['cells'], it['vals']))


def balance(items, info):
    """Layer L: greedy mirror (largest first), one parity switch, bank of odd AP quads."""
    bank = [it for it in items if it['quad'] and it['quad'][2] == 2 and it['quad'][1] == it['quad'][0] + 4]
    nonbank = [it for it in items if it not in bank]
    if len(bank) < 2:
        raise Fail("bank too small")
    if sum(dsum(it) for it in nonbank) % 2:
        for it in nonbank:
            g = it['vals']
            if len(g) == 3 and g[0][0] != 1 and g[1][1] == -1 and (g[2][0] - g[0][0]) % 2:
                (s, _), (b, _), (v, _) = g
                it['vals'] = [(b, -1), (v, 1), (s, 1)]
                break
        else:
            raise Fail("no parity switch")
        info['switched'] = True
        if sum(dsum(it) for it in nonbank) % 2:
            raise Fail("parity switch failed")
    Bcap = 10 * len(bank)
    sz = sorted((abs(dsum(it)), i) for i, it in enumerate(nonbank))
    run = 0
    for s, _ in sz:
        if s > Bcap + run:
            raise Fail(f"greedy incomplete {s} > {Bcap}+{run}")
        run += s
    r = 0
    for s, i in reversed(sz):
        it = nonbank[i]
        dd = dsum(it)
        sg = -1 if (r > 0) == (dd > 0) else 1
        if dd == 0:
            sg = 1
        r += sg * dd
        it['sign'] = sg
    if abs(r) > Bcap or r % 2:
        raise Fail(f"residual {r}")
    rem = -r
    for t, it in enumerate(bank):
        left = len(bank) - t - 1
        for cand in (10, -10, 8, -8, 6, -6, 0):
            if reachable(rem - cand, left):
                break
        else:
            raise Fail("bank")
        x = it['quad'][0]
        orders = {0: [(x + 2, -1), (x, 1), (x + 6, 1), (x + 4, -1)],
                  8: [(x, 1), (x + 2, -1), (x + 4, -1), (x + 6, 1)],
                  10: [(x, 1), (x + 4, -1), (x + 2, -1), (x + 6, 1)],
                  6: [(x + 4, -1), (x, 1), (x + 6, 1), (x + 2, -1)]}
        it['vals'] = orders[abs(cand)]
        it['sign'] = 1 if dsum(it) == cand else -1
        rem -= cand
    info['bank'] = len(bank)
    info['maxD'] = sz[-1][0]


if __name__ == "__main__":
    flags = [a for a in sys.argv[1:] if a.startswith('-')]
    args = [int(x) for x in sys.argv[1:] if not x.startswith('-')]
    big = '--big' in flags
    lo, hi = args[0], args[1]
    step = args[2] if len(args) > 2 else 1
    nfail = 0
    last = None
    byres = {}
    for n in range(lo, hi + 1, step):
        try:
            f, info = build(n)
            res = check(n, f, big)
            if res != "ok":
                raise Fail("CHECK " + res)
            if n % 1000 == 0:
                print(n, "progress ok so far; failures", nfail, flush=True)
            if '-v' in flags:
                print(n, n % 8, "ok", {k: info[k] for k in ('variant', 'repairs', 'swap', 'z')}, flush=True)
        except Fail as ex:
            nfail += 1
            last = n
            byres[n % 8] = byres.get(n % 8, 0) + 1
            if '-q' not in flags:
                print(n, n % 8, "FAIL", ex, flush=True)
    print(f"range {lo}..{hi} step {step}: failures {nfail} (last {last}) by n mod 8 {byres}")
