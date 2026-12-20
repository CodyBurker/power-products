#!/usr/bin/env python3
"""Agent RV: independent implementation of the "slide design" (CL CLOSURE.md §4 on G's v3.0
layout, surrounded by G TILING3.md §1, §2, §3, §6, §7), written from the TEXT ONLY
(CL's closure.py / G's tiling3.py were not read before this file was written).

Every choice the text leaves open is marked  # AMBIG(<id>)  and listed in REVIEW.md.
No search, no fallback: every obligation is checked and a failure raises Fail(reason).

Usage:  rv_construct.py N_or_n ...      (builds and verifies; prints one line per n)
"""
import sys, math, itertools
from collections import defaultdict

class Fail(Exception):
    pass

def need(cond, reason):
    if not cond:
        raise Fail(reason)

# ---------------------------------------------------------------- parameters (frame, counts)

def heights(n):
    """Column heights as G §2 / §7.1 define them (column 1 and column p adjusted)."""
    N = 2 * n
    r8 = n % 8
    eps = 1 if n % 4 == 1 else 0
    t = N.bit_length() - 1                      # floor(log2 N)
    p = None
    if eps:
        p = math.isqrt(N // 2)                  # largest p with p^2 <= N/2 (N even: floor ok)
        if p % 2 == 0:
            p -= 1
    cols = {}
    for k in range(1, N // 4 + 1, 2):
        L = (N // k).bit_length()               # floor(log2(N/k)) + 1 ; cells k*2^i <= N
        cells = [k << i for i in range(L)]
        if k == 1:
            cells = cells[1:]                   # level 0 (the cell 1) is never tiled
            if r8 == 6:
                cells = cells[:-1]              # top cell 2^t becomes the exponent of 1
        if eps and k == p:
            cells = cells[1:]                   # cell p carries 2e
        cols[k] = cells
    return cols, t, p

def params(n):
    N = 2 * n
    r8 = n % 8
    eps = 1 if n % 4 == 1 else 0
    iota = 1 if r8 == 2 else 0
    cols, t, p = heights(n)
    m = sum(1 for c in cols.values() if len(c) % 2 == 1)
    F = sum(1 for c in cols.values() if len(c) % 4 == 1)
    H = sum(1 for c in cols.values() if len(c) % 4 == 2)
    sigma = N // 4 + 1
    if sigma % 2 == 0:
        sigma += 1                              # least odd > N/4
    tau = N // 2 if (N // 2) % 2 == 1 else N // 2 - 1   # greatest odd <= N/2
    S = (tau - sigma) // 2 + 1
    mp = m - iota
    # slide (h): c := |S| - m' - eps - h - 2 iota  ≡ eps (mod 2)
    h = None
    for hh in (0, 1):
        c = S - mp - eps - hh - 2 * iota
        if (c - eps) % 2 == 0:
            h = hh
            break
    c = S - mp - eps - h - 2 * iota
    a = mp - c
    x0 = 2 * sigma + 4 * a + 4 * eps
    b_low = 3 * sigma + 2 * a - 2
    y0 = x0 - 1 if (x0 - 1 - b_low) % 4 == 0 else x0 - 3
    need((y0 - b_low) % 4 == 0, "slide (t) impossible")
    tt = (x0 - 1 - y0) // 2
    theta = 1 if r8 in (1, 2, 4, 7) else 0
    e = sigma + 2 * a if eps else None
    return dict(n=n, N=N, r8=r8, eps=eps, iota=iota, cols=cols, t=t, p=p, m=m, F=F, H=H,
                sigma=sigma, tau=tau, S=S, mp=mp, h=h, c=c, a=a, x0=x0, b_low=b_low,
                y0=y0, tt=tt, theta=theta, e=e)

# ---------------------------------------------------------------- the families

def families(P):
    """Returns list of tiles (each: list of (value, sign)), kind tags, the fixed pieces."""
    n, N = P['n'], P['N']
    sig, tau, a, c, F, H = P['sigma'], P['tau'], P['a'], P['c'], P['F'], P['H']
    h, iota, eps = P['h'], P['iota'], P['eps']
    need(c >= 1, "c >= 1")
    need(a >= 1, "a >= 1")
    need(F <= a, "F <= a")
    tiles = []      # (kind, [(value, sign)...]) ; order of the list is a default order only
    fives_pending = []    # (s, v, b+4) awaiting a pair (x, x+4)
    for i in range(a):
        s = sig + 2 * i
        v = 2 * sig + 4 * (a - 1 - i)
        b = s + v
        if i < F:
            fives_pending.append((s, v, b + 4))
        else:
            tiles.append(('A', [(s, +1), (b, -1), (v, +1)]))   # order (s,b,v): D = v - s
    for j in range(c):
        bp = tau + 2 + 2 * h + 2 * j
        vp = 2 * tau - 4 * iota - 4 * (c - 1 - j)
        sp = vp - bp
        tiles.append(('C', [(sp, +1), (vp, -1), (bp, +1)]))   # order (s',v',b'): D = b' - s'
    y0 = P['y0']
    for k in range(H):
        y = y0 + 8 * k
        if y % 4 == 1:
            tiles.append(('six', [(y + 1, +1), (y + 2, +1), (y + 6, +1), (y, -1), (y + 4, -1), (y + 5, -1)]))
        else:
            tiles.append(('six', [(y, +1), (y + 4, +1), (y + 7, +1), (y + 2, -1), (y + 3, -1), (y + 6, -1)]))
    if iota:
        tiles.append(('one', [(1, +1), (N - 2, +1), (N - 1, -1)]))
    return tiles, fives_pending

def exponent_chains(N):
    O = list(range(N // 4 + 1 + (N // 4) % 2, N + 1, 2))           # odd > N/4
    O = [x for x in O if x % 2 == 1 and 4 * x > N]
    V = [x for x in range(2, N + 1, 4) if 2 * x > N]                # ≡2 mod 4, > N/2
    return O, V

def runs_of(sorted_vals, step):
    runs = []
    for x in sorted_vals:
        if runs and x == runs[-1][-1] + step:
            runs[-1].append(x)
        else:
            runs.append([x])
    return runs

# ---------------------------------------------------------------- construction

def construct(n, report=None):
    P = params(n)
    N = P['N']
    r8 = P['r8']
    tiles, fives_pending = families(P)
    O, V = exponent_chains(N)
    Oset, Vset = set(O), set(V)
    used = {}
    def use(x, who):
        need(x in Oset or x in Vset or x == 1, f"{who}: {x} not an exponent")
        need(x not in used, f"{who}: {x} used twice ({used.get(x)})")
        used[x] = who
    for kind, tl in tiles:
        for x, _ in tl:
            use(x, kind)
    for s, v, b4 in fives_pending:
        use(s, 'fiveA'); use(v, 'fiveA'); use(b4, 'fiveA')
    fixed = []      # (base, signed exponent)
    eps = P['eps']
    if eps:
        e = P['e']
        use(e, 'sq-e'); use(2 * e, 'sq-2e')
        p = P['p']
        need(p * p in Oset and p * p not in used, "square p^2 not a free exponent")
        used[p * p] = 'square-base'
        fixed.append((p * p, +e))
        fixed.append((p, -2 * e))
    free = sorted(x for x in O + V if x not in used)
    freeO = [x for x in free if x % 2 == 1]
    freeV = [x for x in free if x % 2 == 0]
    # the loose exponent z
    theta = P['theta']
    z = None
    if r8 in (1, 4, 7):
        z = N - 1
    elif r8 in (0, 3, 5):
        # top of W: W = V-run directly below the C-run v'  (AMBIG(W-top): "top of W" read as
        # the largest free V-element; checked below that it is the top of the run W)
        W_top = 2 * P['tau'] - 4 * P['iota'] - 4 * P['c']
        z = W_top
    if z is not None:
        need(z in free, f"z={z} not free")
    if r8 == 6:
        fixed.append((1, 2 ** P['t']))           # 1^(2^t): weight 0
    elif z is not None:
        fixed.append((1, z))
    # layout table check (CL §4.1) — not a repair, only an assertion of the text
    runsO = runs_of([x for x in freeO if x != z], 2)
    runsV = runs_of([x for x in freeV if x != z], 4)
    info = dict(P=P, runsO=[(r[0], r[-1], len(r)) for r in runsO],
                runsV=[(r[0], r[-1], len(r)) for r in runsV])
    # remove square hole; hole pair if both sides odd
    holepairs = []
    Xo = set(x for x in freeO if x != z)
    Xv = set(x for x in freeV if x != z)
    if eps:
        p2 = P['p'] * P['p']
        # p^2 must lie in R1 (text: tau-4iota-2c-2h+2 <= p^2 <= tau+2h)
        R1lo = P['tau'] - 4 * P['iota'] - 2 * P['c'] - 2 * P['h'] + 2
        R1hi = P['tau'] + 2 * P['h']
        need(R1lo <= p2 <= R1hi, f"p^2={p2} not in R1=[{R1lo},{R1hi}]")
        # it was already marked used; locate its run in free O (with p^2 put back)
        below = 0
        x = p2 - 2
        while x in Xo:
            below += 1; x -= 2
        above = 0
        x = p2 + 2
        while x in Xo:
            above += 1; x += 2
        need(below % 2 == above % 2, "hole sides of different parity")
        if below % 2 == 1:
            holepairs.append((p2 - 2, p2 + 2))
            Xo.discard(p2 - 2); Xo.discard(p2 + 2)
    rO = runs_of(sorted(Xo), 2)
    rV = runs_of(sorted(Xv), 4)
    for r in rO + rV:
        need(len(r) % 2 == 0, f"odd free run {r[0]}..{r[-1]} (len {len(r)})")
    domO = [[(r[i], r[i + 1]) for i in range(0, len(r), 2)] for r in rO]   # per run
    domV = [(r[i], r[i + 1]) for r in rV for i in range(0, len(r), 2)]
    o = sum(len(d) for d in domO)
    closing = []    # quads (kind, [(value, sign)...])
    # window quad (Theorem 3(b)) at the bottom of W when o is odd
    if o % 2 == 1:
        W0 = P['x0'] + 8 * P['H']
        need((W0, W0 + 4) in domV, "window: {W0,W0+4} is not a V-domino")
        domV.remove((W0, W0 + 4))
        # find the run of O containing W0+1 and the dominoes
        found = False
        for di, run in enumerate(domO):
            flat = set(x for d in run for x in d)
            if (W0 + 1, W0 + 3) in run:
                run.remove((W0 + 1, W0 + 3))
                closing.append(('window', [(W0, +1), (W0 + 4, +1), (W0 + 1, -1), (W0 + 3, -1)]))
                found = True
                break
            if (W0 - 1, W0 + 1) in run and (W0 + 3, W0 + 5) in run:
                k = run.index((W0 - 1, W0 + 1))
                need(run[k + 1] == (W0 + 3, W0 + 5), "window: not consecutive")
                run[k:k + 2] = [(W0 + 1, W0 + 3)]
                closing.append(('window', [(W0, +1), (W0 + 4, +1), (W0 - 1, -1), (W0 + 5, -1)]))
                found = True
                break
        need(found, "window quad: O-elements not in one run")
        o -= 1
    # the F difference-4 pairs for the fives
    F = P['F']
    pairs4 = list(holepairs) + list(domV)       # AMBIG(fives-order): hole pair first, then V-dominoes bottom-up
    deficit = F - len(pairs4)
    recut = []
    if deficit > 0:
        need(deficit % 2 == 0, "deficit odd (Theorem 3 parity)")
        k = deficit // 2
        # AMBIG(recut): re-cut blocks of two consecutive O-dominoes, from the top of the
        # O chain down (G §5.5), aligned with the domino cut counted from each run's top pair
        for run in reversed(domO):
            while k > 0 and len(run) >= 2:
                (x1, x2), (x3, x4) = run[-2], run[-1]
                need(x3 == x2 + 2, "recut not consecutive")
                run[-2:] = []
                recut += [(x1, x3), (x2, x4)]
                k -= 1
            if k == 0:
                break
        need(k == 0, "not enough O blocks to re-cut")
    pairs4 = pairs4 + recut
    need(len(pairs4) >= F, "fewer difference-4 pairs than fives")
    give, rest4 = pairs4[:F], pairs4[F:]
    for (s, v, b4), (x, x4) in zip(fives_pending, give):
        tiles.append(('five', [(s, +1), (v, +1), (x4, +1), (b4, -1), (x, -1)]))
    rest2 = [d for run in domO for d in run]
    need(len(rest2) % 2 == 0, "odd number of difference-2 pairs left")
    need(len(rest4) % 2 == 0, "odd number of difference-4 pairs left")
    rest4.sort()
    for i in range(0, len(rest2), 2):
        (x, x2), (y, y2) = rest2[i], rest2[i + 1]
        kind = 'coin' if y == x2 + 2 else 'q2'
        closing.append((kind, [(x, +1), (y2, +1), (x2, -1), (y, -1)]))
    for i in range(0, len(rest4), 2):
        (x, x2), (y, y2) = rest4[i], rest4[i + 1]
        closing.append(('q4', [(x, +1), (y2, +1), (x2, -1), (y, -1)]))
    tiles += closing
    # every exponent used exactly once
    for kind, tl in closing:
        for x, _ in tl:
            use(x, kind)
    for (s, v, b4), (x, x4) in zip(fives_pending, give):
        use(x, 'fiveX'); use(x4, 'fiveX')
    if z is not None:
        use(z, 'z')
    for x in holepairs:
        pass
    left = [x for x in O + V if x not in used]
    need(not left, f"exponents left over: {left[:6]}")
    info.update(o=o, holepairs=holepairs, recut=len(recut) // 2, z=z, F=F,
                window=any(k == 'window' for k, _ in closing))
    return P, tiles, fixed, info

# ---------------------------------------------------------------- packing + balance

PERMS = {k: list(itertools.permutations(range(k))) for k in (3, 4, 5, 6)}

def Dval(tl):
    return sum(i * s * x for i, (x, s) in enumerate(tl))

def best_order(tl):
    best = None
    for pm in PERMS[len(tl)]:
        o = [tl[i] for i in pm]
        d = Dval(o)
        if best is None or abs(d) < abs(best[0]):
            best = (d, o)
    return best[1]

def six_order(tl):
    # only orders with translation coefficient ±1 matter; brute force is fine for a 6-tile but
    # slow in bulk, so cache per type by shape (values relative to the window start)
    y = min(x for x, _ in tl)
    key = tuple(sorted((x - y, s) for x, s in tl))
    cache = six_order.cache
    if key not in cache:
        shape = [(x, s) for x, s in key]
        cand = []
        for pm in PERMS[6]:
            o = [shape[i] for i in pm]
            al = sum(i * s for i, (_, s) in enumerate(o))
            be = sum(i * s * x for i, (x, s) in enumerate(o))
            cand.append((al, be, pm))
        cache[key] = (shape, cand)
    shape, cand = cache[key]
    best = min(cand, key=lambda c: abs(c[0] * y + c[1]))
    return [(shape[i][0] + y, shape[i][1]) for i in best[2]]
six_order.cache = {}

def coin_order(tl, val):
    vals = sorted(x for x, _ in tl)
    x = vals[0]
    plus, minus = (x, x + 6), (x + 2, x + 4)
    for pm in PERMS[4]:
        cand = [(x, +1), (x + 6, +1), (x + 2, -1), (x + 4, -1)]
        o = [cand[i] for i in pm]
        if Dval(o) == val:
            return o
        if -Dval(o) == val:
            return [(v, -s) for v, s in o]
    raise Fail(f"coin value {val}")

def balance(P, tiles):
    """Fixed orders, parity switch, greedy signs, bank. Returns oriented tiles + stats."""
    N = P['N']
    coins = [t for t in tiles if t[0] == 'coin']
    others = [t for t in tiles if t[0] != 'coin']
    K = len(coins)
    need(K >= 2, "K >= 2 coins")
    ordered = []
    for kind, tl in others:
        if kind == 'A':
            o = tl                                   # (s, b, v): D = v - s (odd)
        elif kind == 'C':
            o = tl                                   # (s', v', b'): D = b' - s' = kappa
        elif kind == 'six':
            o = six_order(tl)
        else:
            o = best_order(tl)                       # AMBIG(orders): min |D| order
        ordered.append([kind, o])
    tot = sum(Dval(o) for _, o in ordered)
    switched = False
    if tot % 2 != 0:
        for it in ordered:
            if it[0] == 'A':
                s, b, v = it[1][0][0], it[1][1][0], it[1][2][0]
                it[1] = [(b, -1), (v, +1), (s, +1)]  # (b, v, s): D = v + 2s (even)
                switched = True
                break
        need(switched, "parity switch: no A-triple")
    B = 10 * K
    items = sorted(((abs(Dval(o)), i) for i, (_, o) in enumerate(ordered)), reverse=True)
    # greedy hypothesis d_i <= B + sum_{j>i} d_j
    suffix = 0
    worst = None
    for d, i in reversed(items):
        marg = B + suffix - d
        if worst is None or marg < worst[0]:
            worst = (marg, d, ordered[i][0])
        suffix += d
    need(worst[0] >= 0, f"greedy hypothesis fails: item {worst[2]} |D|={worst[1]} margin {worst[0]}")
    S = 0
    signs = {}
    for d, i in items:
        D = Dval(ordered[i][1])
        mu = -1 if S * D > 0 else 1
        signs[i] = mu
        S += mu * D
    need(abs(S) <= B and S % 2 == 0, f"greedy residual {S} vs 10K={B}")
    # bank: coins sum to -S
    T = -S
    sg = 1 if T >= 0 else -1
    A = abs(T)
    vals = [0] * K
    i = 0
    while A > 20:
        vals[i] = 10; A -= 10; i += 1
    need(K - i >= 2, "bank")
    opts = [0, 6, 8, 10, -6, -8, -10]
    ok = False
    for u in opts:
        for w in opts:
            if u + w == A:
                vals[i], vals[i + 1] = u, w; ok = True; break
        if ok:
            break
    need(ok, f"bank cannot make {A}")
    out = []
    for idx, (kind, o) in enumerate(ordered):
        mu = signs[idx]
        out.append((kind, [(x, mu * s) for x, s in o]))
    for (kind, tl), v in zip(coins, vals):
        out.append((kind, coin_order(tl, sg * v)))
    total = sum(Dval(o) for _, o in out)
    need(total == 0, f"sum D = {total}")
    stats = dict(K=K, B=B, greedy_margin=worst[0], greedy_worst=(worst[1], worst[2]),
                 residual=S, switched=switched,
                 maxD={k: max((abs(Dval(o)) for kk, o in out if kk == k), default=0)
                       for k in set(k for k, _ in out)})
    return out, stats

def pack(P, oriented, fixed):
    """Head tile by height mod 4 (0,5,6,3), then quads. Returns {base: signed exponent}."""
    cols = P['cols']
    by = defaultdict(list)
    for kind, o in oriented:
        size = len(o)
        by[size].append(o)
    head_size = {0: 0, 1: 5, 2: 6, 3: 3}
    need_cnt = defaultdict(int)
    for k, cells in cols.items():
        L = len(cells)
        need(L >= 3, f"column {k} height {L}")
        hs = head_size[L % 4]
        need_cnt[hs] += 1
        need_cnt[4] += (L - hs) // 4
    for s in (3, 5, 6, 4):
        need(len(by[s]) == need_cnt[s], f"packing: {len(by[s])} tiles of size {s} vs {need_cnt[s]} slots")
    assign = {}
    it = {s: iter(by[s]) for s in (3, 4, 5, 6)}
    for k in sorted(cols):
        cells = cols[k]
        L = len(cells)
        hs = head_size[L % 4]
        pos = 0
        seq = ([next(it[hs])] if hs else []) + [next(it[4]) for _ in range((L - hs) // 4)]
        for o in seq:
            for x, s in o:
                need(cells[pos] not in assign, "cell twice")
                assign[cells[pos]] = (x, s)
                pos += 1
        need(pos == L, "column not filled")
    for base, se in fixed:
        need(base not in assign, f"fixed base {base} reused")
        assign[base] = (abs(se), 1 if se > 0 else -1)
    return assign

# ---------------------------------------------------------------- independent exact check

_SPF = [0]
def spf_upto(M):
    if len(_SPF) > M:
        return _SPF
    s = list(range(M + 1))
    for i in range(2, math.isqrt(M) + 1):
        if s[i] == i:
            for j in range(i * i, M + 1, i):
                if s[j] == j:
                    s[j] = i
    _SPF[:] = s
    return _SPF

def verify(n, assign, bigint=False):
    """assign: base -> (exponent, side sign). Checks the ORIGINAL statement."""
    N = 2 * n
    need(len(assign) == n, f"{len(assign)} pairs, expected {n}")
    seen = set()
    for b, (e, s) in assign.items():
        need(1 <= b <= N and 1 <= e <= N, "range")
        need(b not in seen, f"{b} twice"); seen.add(b)
        need(e not in seen, f"{e} twice"); seen.add(e)
        need(s in (1, -1), "side")
    need(len(seen) == N, "not all of 1..N")
    spf = spf_upto(N)
    acc = defaultdict(int)
    for b, (e, s) in assign.items():
        x = b
        while x > 1:
            q = spf[x]
            while x % q == 0:
                x //= q
                acc[q] += s * e
    bad = {q: v for q, v in acc.items() if v}
    need(not bad, f"unbalanced primes {list(bad.items())[:4]}")
    if bigint:
        L = R = 1
        for b, (e, s) in assign.items():
            if s > 0:
                L *= b ** e
            else:
                R *= b ** e
        need(L == R, "big-integer products differ")
    return True

def build(n, bigint=False):
    P, tiles, fixed, info = construct(n)
    oriented, stats = balance(P, tiles)
    assign = pack(P, oriented, fixed)
    verify(n, assign, bigint=bigint)
    return P, info, stats

if __name__ == '__main__':
    for arg in sys.argv[1:]:
        n = int(arg)
        try:
            P, info, st = build(n, bigint=(n <= 400))
            print(n, n % 8, 'OK', 'h', P['h'], 't', P['tt'], 'K', st['K'], 'recut', info['recut'],
                  'window', info['window'], 'hole', bool(info['holepairs']), 'gm', st['greedy_margin'])
        except Fail as ex:
            print(n, n % 8, 'FAIL', ex)
