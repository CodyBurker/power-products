"""Agent CL: Tiling v3 with a search-free closure of the free set (design rule "every free run is even").

Untrusted discovery aid + exact checker.  Statement and proof: CLOSURE.md.

The layout is Agent G's Tiling v3 (g_tiling3.py is a verbatim copy of G's tiling3.py; `balance`
and the packing are reused unchanged), with these changes, all of them one-step slides of a block:

  (h)  the C-run's b' block starts at tau + 2 + 2h, h in {0,1}, so that c is even
       (c odd iff the square p^2 lies in the run R1, i.e. p^2 <= tau)            [G's shift]
  (t)  the six block starts at y0 in {x0 - 1, x0 - 3} with y0 = b_low (mod 4), b_low = the lowest
       b of the A-run (the other value iff the square lies in R3)                [identity I3, both forms]
  (top) the top exponent N - 1 is the loose one in the classes n = 1, 2, 4, 7 (mod 8):
       z = N - 1 for n = 1, 4, 7;  the 1-triple is {1, N-2 || N-1} for n = 2 (the C-run's v' block
       then ends at N - 6).  For n = 0, 3, 5 the loose exponent z is the top of the free V-run W.

After that every free run has even length, except the two sides of the hole p^2 when they are
odd; then the hole's neighbours {p^2 - 2, p^2 + 2} are a pair of difference 4.  The free set is
cut into dominoes; if the number of O-dominoes is odd, one "window quad" (a V-domino {w, w+4}
and the O-pair with the same midpoint) is used.  NO search, no fallback variant.

Usage: python closure.py LO HI [STEP] [--big] [-q] [-v] [--prule=NAME]
"""
import sys
from math import isqrt
from lite import odd, check, Fail
from lite import reachable
from g_tiling3 import runs, dsum


def square(N, tau, rule):
    """The odd p with p^2 the square of the gadget (p^2)^e = p^(2e).  Rules (all search-free):
    'half': the largest odd p with p^2 <= N/2 (owner's adjustment 2);
    'g'   : the odd square nearest to 5N/8 (Agent G)."""
    if isinstance(rule, int):
        return rule
    ps = [q for q in range(3, isqrt(N) + 1, 2) if 4 * q * q > N]
    if not ps:
        raise Fail("no p")
    if rule == 'half':
        ps = [q for q in ps if 2 * q * q <= N]
        if not ps:
            raise Fail("no p")
        return ps[-1]
    ps.sort(key=lambda q: (abs(8 * q * q - 5 * N), q))
    return ps[0]


def build(n, opts=None):
    """Rule 'auto' for the square (n = 1 mod 4): the largest odd square <= N/2 if it is free
    (it is, for every n >= 441 tested); otherwise the next larger odd squares in turn, the first
    one that lies in a free run R1, R2 or R3.  This is a choice of the square only (Agent SQ's
    subject); the closure itself never searches."""
    opts = dict(opts or {})
    if n % 4 == 1 and opts.get('prule', 'auto') == 'auto':
        N = 2 * n
        p0 = square(N, None, 'half')
        last = None
        for q in range(p0, isqrt(N) + 1, 2):
            opts['prule'] = q
            try:
                f, info = build1(n, opts)
                info['pstep'] = (q - p0) // 2
                return f, info
            except Fail as ex:
                last = ex
        raise last
    f, info = build1(n, opts)
    info['pstep'] = 0
    return f, info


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
    fixed = {}
    cells = {k: list(c) for k, c in cols.items()}
    cells[1] = [1 << i for i in range(1, t + 1)]
    if r8 == 6:
        cells[1].pop()
        fixed[1] = 1 << t
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    p = None
    if n % 4 == 1:
        p = square(N, tau, opts.get('prule', 'half'))
        if 4 * p * p <= N or p * p > N:
            raise Fail('no p')
        cells[p] = cells[p][1:]
    Ls = {k: len(c) for k, c in cells.items()}
    if min(Ls.values()) < 3:
        raise Fail("column of height < 3")
    m = sum(L % 2 for L in Ls.values())
    F = sum(L % 4 == 1 for L in Ls.values())
    H = sum(L % 4 == 2 for L in Ls.values())
    eps = 1 if p else 0
    one = 1 if r8 == 2 else 0
    mm = m - one
    S = (tau - sigma) // 2 + 1
    # ---- rule (h): c even, except c odd when the hole p^2 is in R1 (p^2 <= tau)
    hole_in_R1 = 1 if (p and p * p <= tau) else 0
    h = (S - mm - eps - hole_in_R1) % 2
    c = S - mm - eps - h - 2 * one
    a = mm - c
    if a < F or c < 0:
        raise Fail("a < F")
    free = set(E)

    def take(xs):
        for x in xs:
            if x not in free:
                raise Fail(f"element {x} not free")
            free.discard(x)
    tiles = []
    fives = []
    for i in range(a):              # A-run  s + v = b
        s, v = sigma + 2 * i, 2 * sigma + 4 * (a - 1 - i)
        if i < F:
            take([s, v, s + v + 4])
            fives.append([s, v, s + v + 4])
        else:
            take([s, v, s + v])
            tiles.append(('tri', [(s, 1), (s + v, -1), (v, 1)]))
    vtop = 2 * tau - 4 * one        # rule (top), n = 2 mod 8: N - 2 belongs to the 1-triple
    for j in range(c):              # C-run  s' + b' = v'
        b, v = tau + 2 + 2 * h + 2 * j, vtop - 4 * (c - 1 - j)
        take([v - b, b, v])
        tiles.append(('tri', [(v - b, 1), (v, -1), (b, 1)]))
    x0 = 2 * sigma + 4 * a + 4 * eps
    b_low = 3 * sigma + 2 * a - 2
    six_top = x0 + 8 * H            # (upper bound of the six block, any t)
    hole_in_R3 = 1 if (p and p * p > six_top) else 0
    # ---- rule (t): the six block starts at y0 = b_low (mod 4); the other value iff hole in R3
    y0 = x0 - 1
    if (y0 - b_low) % 4 != 0:
        y0 = x0 - 3
    if hole_in_R3:
        y0 = (x0 - 1) + (x0 - 3) - y0
    for j in range(H):
        y = y0 + 8 * j
        if y % 4 == 1:
            take([y, y + 1, y + 2, y + 4, y + 5, y + 6])
            tiles.append(('six', [(y + 2, 1), (y, -1), (y + 4, -1), (y + 6, 1), (y + 1, 1), (y + 5, -1)]))
        else:
            take([y, y + 2, y + 3, y + 4, y + 6, y + 7])
            tiles.append(('six', [(y, 1), (y + 2, -1), (y + 3, -1), (y + 4, 1), (y + 7, 1), (y + 6, -1)]))
    if p:
        e = sigma + 2 * a
        take([e, 2 * e, p * p])
        fixed[p * p] = e
        fixed[p] = -2 * e
    if one:                         # rule (top): {1, N-2 || N-1}
        take([N - 2, N - 1])
        tiles.append(('tri', [(1, 1), (N - 1, -1), (N - 2, 1)]))
    ncells = sum(Ls.values())
    need = ncells - sum(len(g) for _, g in tiles) - 3 * F
    extra = len(free) - need
    if extra not in (0, 1):
        raise Fail(f"count mismatch {extra}")
    zpar = None
    if extra == 1:
        if 1 in fixed:
            raise Fail("z but cell 1 taken")
        zpar = sum(1 for x in free if x % 2) % 2
    info = dict(N=N, t=t, m=m, F=F, H=H, a=a, c=c, h=h, p=p, zpar=zpar, sigma=sigma, tau=tau,
                x0=x0, six=(y0 - x0), holeR=(1 if hole_in_R1 else 3 if hole_in_R3 else 2 if p else 0))
    pairs, z = close(free, F, zpar, p * p if p else None, N, info)
    if zpar is not None:
        fixed[1] = z
    # ---------- from here on: G's code, unchanged (fives, quads by equal difference, pack, balance)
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


def close(free, F, zpar, hole, N, info):
    """The closure of the free set, with no search (CLOSURE.md, Lemma 3).
    Returns (pairs, z): pairs = a perfect matching of free - {z} in which every difference other
    than 4 occurs an even number of times and difference 4 occurs F + (even) times."""
    free = set(free)
    z = None
    if zpar == 1:                               # rule (top): the loose odd exponent is N - 1
        z = N - 1
    elif zpar == 0:                             # the loose even exponent is the top of W
        z = max(x for x in free if x % 2 == 0)
    if z is not None:
        if z not in free:
            raise Fail("z not free")
        free.discard(z)
    pairs = []
    info['holepair'] = 0
    RO = runs([x for x in free if x % 2], 2)
    RV = runs([x for x in free if x % 2 == 0], 4)
    info['runsO'] = [(lo, (hi - lo) // 2 + 1) for lo, hi in RO]
    info['runsV'] = [(lo, (hi - lo) // 4 + 1) for lo, hi in RV]
    if hole is not None and hole - 2 in free and hole + 2 in free:
        left = next(r for r in RO if r[1] == hole - 2)
        if ((left[1] - left[0]) // 2 + 1) % 2:  # both sides odd: the hole's neighbours pair up
            free.discard(hole - 2)
            free.discard(hole + 2)
            pairs.append((hole - 2, hole + 2))
            info['holepair'] = 1
            RO = runs([x for x in free if x % 2], 2)
    d2, d4 = [], []
    for d, R, out in ((2, RO, d2), (4, RV, d4)):
        for lo, hi in R:
            L = (hi - lo) // d + 1
            if L % 2:
                raise Fail(f"odd free run [{lo}, {hi}] step {d} (design rule violated)")
            for k in range(0, L, 2):
                out.append((lo + d * k, lo + d * (k + 1)))
    info['swap'] = 0
    if len(d2) % 2:                             # the window quad: V-domino {w, w+4} and the O-pair
        if not d4:                              # with the same midpoint w + 2
            raise Fail("swap: no V-domino")
        w = d4[0][0]                            # the bottom domino of W
        if (w + 1, w + 3) in d2:
            d2.remove((w + 1, w + 3))
            pairs += [(w, w + 1), (w + 3, w + 4)]
        elif (w - 1, w + 1) in d2 and (w + 3, w + 5) in d2:
            d2.remove((w - 1, w + 1))
            d2.remove((w + 3, w + 5))
            d2.append((w + 1, w + 3))
            pairs += [(w - 1, w), (w + 4, w + 5)]
        else:
            raise Fail("swap: no O-pair around the bottom V-domino")
        d4 = d4[1:]
        info['swap'] = 1
    info['z'] = z
    # fives: V-dominoes and the hole pair first, then re-cut pairs of consecutive O-dominoes
    d2.sort(reverse=True)
    need = F - len(d4) - len([pq for pq in pairs if pq[1] - pq[0] == 4])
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


def balance(items, info):   # G's balance (g_tiling3.py), verbatim except the marked line
    """Layer L: greedy mirror (largest first), one parity switch, bank of odd AP quads."""
    bank = [it for it in items if it['quad'] and it['quad'][2] == 2 and it['quad'][1] == it['quad'][0] + 4]
    bank_ids = set(id(it) for it in bank)
    nonbank = [it for it in items if id(it) not in bank_ids]   # (CL) same list, linear time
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


def show(n):
    """Print the layout and the closure for one n (worked example of CLOSURE.md)."""
    import parity
    f, info = build(n)
    assert check(n, f) == "ok"
    d = parity.design(n)
    N = 2 * n
    print(f"n = {n} (n mod 8 = {n % 8}), N = {N}: sigma = {d['sigma']}, tau = {d['tau']}, "
          f"m = {d['m']}, F = {d['F']}, H = {d['H']}, p = {info['p']}")
    print(f"slides: h = {info['h']} (c = {info['c']}, a = {info['a']}), six block starts at "
          f"y0 = x0 {info['six']:+d} = {info['x0'] + info['six']}, "
          f"top: N - 1 loose = {n % 8 in (1, 2, 4, 7)}; z = {info['z']}")
    print("free O-runs (bottom, length):", info['runsO'])
    print("free V-runs (bottom, length):", info['runsV'])
    print(f"hole pair used: {info['holepair']}; window quad used: {info['swap']}; exact check: ok")


if __name__ == "__main__":
    if '--show' in sys.argv:
        for x in sys.argv[1:]:
            if x.isdigit():
                show(int(x))
        sys.exit()
    flags = [a for a in sys.argv[1:] if a.startswith('-')]
    args = [int(x) for x in sys.argv[1:] if not x.startswith('-')]
    big = '--big' in flags
    opts = {}
    for fl in flags:
        if fl.startswith('--prule='):
            opts['prule'] = fl[8:]
            if opts['prule'].isdigit():
                opts['prule'] = int(opts['prule'])
    lo, hi = args[0], args[1]
    step = args[2] if len(args) > 2 else 1
    nfail = 0
    last = None
    byres = {}
    stats = {}
    import subprocess, os
    try:
        here = os.path.dirname(os.path.abspath(__file__))
        rev = subprocess.run(['git', 'log', '-1', '--format=%h', '--', 'closure.py'], cwd=here,
                             capture_output=True, text=True).stdout.strip()
        dirty = subprocess.run(['git', 'status', '--porcelain', '--', 'closure.py'], cwd=here,
                               capture_output=True, text=True).stdout.strip()
        rev += '+modified' if dirty else ''
    except Exception:
        rev = '?'
    print(f"# closure.py (Agent CL), last commit of the file: {rev}; arguments: {' '.join(sys.argv[1:])}")
    print(f"# range: every n in [{lo}, {hi}] step {step} (all residue classes met by the step)")
    print(f"# square rule: {opts.get('prule', 'auto')} (auto = largest odd square <= N/2, else the next larger odd"
          " squares in turn; the column 'square step' counts how far it went)")
    print("# closure: rules (h), (t), (top), hole pair, window quad; NO search, NO fallback variant")
    print("# verification of every n: lite.check = 1..2n each used exactly once as base or exponent, and the"
          " exponent of every prime balanced (exact integers)" + ("; plus products modulo 5 large primes" if big else ""))
    for n in range(lo, hi + 1, step):
        try:
            f, info = build(n, opts)
            res = check(n, f, big)
            if res != "ok":
                raise Fail("CHECK " + res)
            key = (n % 8, info['h'], info['six'], info['holeR'], info['holepair'], info['swap'], info['pstep'])
            stats[key] = stats.get(key, 0) + 1
            if n % 1000 == 0:
                print(n, "progress ok so far; failures", nfail, flush=True)
            if '-v' in flags:
                print(n, n % 8, "ok", {k: info[k] for k in ('h', 'six', 'holeR', 'holepair', 'swap', 'z', 'p')}, flush=True)
        except Fail as ex:
            nfail += 1
            last = n
            byres[n % 8] = byres.get(n % 8, 0) + 1
            if '-q' not in flags:
                print(n, n % 8, "FAIL", ex, flush=True)
    print(f"range {lo}..{hi} step {step}: failures {nfail} (last {last}) by n mod 8 {byres}")
    print(f"COMPLETED: {len(range(lo, hi + 1, step))} values of n, {nfail} failures")
    print("cases (n mod 8, h, six start - x0, run of the hole, hole pair, swap, square step): count")
    for k in sorted(stats):
        print("  ", k, stats[k])
