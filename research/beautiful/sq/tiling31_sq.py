"""SQ copy of exp/beauty-g c6ad912 tiling3.py (v3.1) + opts p (explicit), trace.
Tiling v3.1 (Agent G, round 3): column 1 is an ordinary column; no junk; NO search.

Untrusted discovery aid + exact checker for the construction of TILING3.md.  Every choice below is
a rule; every 'need(...)' is a proof obligation of TILING3.md checked at this n (a violation is
reported as a failure, never repaired by trying alternatives).

Layout (fractions of N; S = odd (N/4, N/2], B = odd (N/2, N], V = 2S):
  S: [C s'][A s][free P ...      B: ... P][C b'][Q1][sixes][Q2][A b + fives (hole) up to N-1]
  V: [A v][W][six V's][C v']
Usage: python3 tiling3.py LO HI [STEP] [--big] [-q] [-v]
"""
import sys
from math import isqrt
from lite import odd, v2, check, Fail, reachable

SIX_TYPE = {0: 3, 1: 1, 2: 1, 3: 3, 4: 1, 5: 1, 6: 3, 7: 1}


def need(cond, msg):
    if not cond:
        raise Fail("obligation: " + msg)


class Runs:
    """The free set as runs of the two chains (step 2 in O, step 4 in V)."""

    def __init__(self, free):
        self.R = []
        for d, xs in ((2, sorted(x for x in free if x % 2)), (4, sorted(x for x in free if x % 2 == 0))):
            for x in xs:
                if self.R and self.R[-1][0] == d and x == self.R[-1][1] + d * self.R[-1][2]:
                    self.R[-1][2] += 1
                else:
                    self.R.append([d, x, 1])

    def find(self, x):
        for r in self.R:
            d, a, L = r
            if (x - a) % d == 0 and a <= x <= a + d * (L - 1):
                return r
        raise Fail(f"obligation: {x} is free")

    def off(self, x):
        d, a, L = self.find(x)
        return (x - a) // d

    def top(self, r):
        return r[1] + r[0] * (r[2] - 1)

    def remove(self, xs):
        for x in xs:
            r = self.find(x)
            d, a, L = r
            k = (x - a) // d
            self.R.remove(r)
            if k > 0:
                self.R.append([d, a, k])
            if L - 1 - k > 0:
                self.R.append([d, x + d, L - 1 - k])

    def odd_runs(self):
        return [r for r in self.R if r[2] % 2]


def build(n, opts=None):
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
    cells[1] = [1 << i for i in range(1, t + 1)]          # column 1: levels 1..t
    if r8 == 6:                                           # 1^(2^t)
        cells[1].pop()
        fixed[1] = 1 << t
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    eps = 1 if n % 4 == 1 else 0
    iota = 1 if r8 == 2 else 0
    p = None
    if eps:                                               # p^2 = largest odd square <= 3N/4
        p = isqrt(3 * N // 4)
        p -= (p % 2 == 0)
        if 'p' in opts:                                   # SQ: explicit square root p
            p = opts['p']
        need(p >= 3 and 4 * p * p > N, "a square exists")
        cells[p] = cells[p][1:]
    Ls = {k: len(c) for k, c in cells.items()}
    need(min(Ls.values()) >= 3, "heights >= 3")
    m = sum(L % 2 for L in Ls.values())
    F = sum(L % 4 == 1 for L in Ls.values())
    H = sum(L % 4 == 2 for L in Ls.values())
    mm = m - iota
    s0, w0 = sigma + 2 * eps, 2 * sigma + 4 * eps
    c2 = 4 * mm + s0 + w0 - N - 3                        # A-run flush with N - 1
    need(c2 % 2 == 0 and c2 >= 0, "c integral")
    c = c2 // 2
    a = mm - c
    need(a > F, "a > F")
    used = []
    tiles = []
    for j in range(c):                                    # C-run s' + b' = v'
        s, v = s0 + 2 * j, 2 * tau - 4 * (c - 1 - j)
        used += [s, v, v - s]
        tiles.append(('tri', [(s, 1), (v, -1), (v - s, 1)]))
    fives = []
    for i in range(a):                                    # A-run s + v = b
        s, v = s0 + 2 * c + 2 * i, w0 + 4 * (a - 1 - i)
        if i >= a - F:                                    # five s + v + x = (b - 4) + (x + 4)
            used += [s, v, s + v - 4]
            fives.append((s, v, s + v - 4))
        else:
            used += [s, v, s + v]
            tiles.append(('tri', [(s, 1), (s + v, -1), (v, 1)]))
    T = SIX_TYPE[r8]
    vtop6 = 2 * tau - 4 * c                               # six V block just below C v'
    y0 = vtop6 - 8 * H + (3 if T == 1 else 1)
    for j in range(H):
        y = y0 + 8 * j
        if T == 1:
            used += [y, y + 1, y + 2, y + 4, y + 5, y + 6]
            tiles.append(('six', [(y + 2, 1), (y, -1), (y + 4, -1), (y + 6, 1), (y + 1, 1), (y + 5, -1)]))
        else:
            used += [y, y + 2, y + 3, y + 4, y + 6, y + 7]
            tiles.append(('six', [(y, 1), (y + 2, -1), (y + 3, -1), (y + 4, 1), (y + 7, 1), (y + 6, -1)]))
    if eps:                                               # (p^2)^sigma = p^(2 sigma)
        used += [sigma, 2 * sigma]           # p^2 leaves the free set below (TILING3 5)
        fixed[p * p] = sigma
        fixed[p] = -2 * sigma
    us = set(used)
    need(len(us) == len(used) and us <= E, "families disjoint inside E")
    free = E - us
    X = Runs(free)
    beta = 2 * tau - 4 * c + 4 - s0                       # C b' bottom
    P = X.find(beta - 2)
    Q1 = X.find(beta + 2 * c)
    Q2 = X.find(y0 + 8 * H)
    W = [r for r in X.R if r[0] == 4]
    need(len(W) == 1 and len(X.R) == 5, "free set = P, Q1, Q2, hole, W")
    W = W[0]
    need(X.top(Q1) == y0 - 2 and Q1[1] == beta + 2 * c, "Q1 = (C b', sixes)")
    par = (P[2] % 2, Q1[2] % 2, Q2[2] % 2, W[2] % 2, P[1] % 4, Q1[1] % 4, Q2[1] % 4, W[1] % 8)
    info = dict(N=N, m=m, F=F, H=H, a=a, c=c, p=p, T=T, par=par)
    if opts.get('trace') is not None:                     # SQ: Q1 ends for the window check
        opts['trace'].update(Q1=(Q1[1], X.top(Q1), Q1[2]), m=m, H=H, c=c, N=N)
    special = []                                          # closing tiles of size 3/4 (I1, I2)
    # ---- the residue table (TILING3.md 5): z, square, 1, P-host quad ----
    z = None
    zrule = {0: 'W', 3: 'W', 5: 'W', 4: 'P', 7: 'Q1', 1: 'Q2'}.get(r8)
    if eps:                                               # neighbour quad of the square
        q = p * p
        need(Q1[1] < q < X.top(Q1) and (q - Q1[1]) % 4 == 2, "p^2 at an odd offset inside Q1")
        need(Q1[2] % 2 == 1, "Q1 odd (eps)")
    if zrule:
        r = {'W': W, 'P': P, 'Q1': Q1, 'Q2': Q2}[zrule]
        need(r[2] % 2 == 1, f"z-run {zrule} odd")
        z = X.top(r)
        X.remove([z])
        fixed[1] = z
    if eps:
        q = p * p
        X.remove([q])                                     # p^2 is a base now
        need(q - 2 in free and q + 2 in free, "neighbours of p^2 free")
        W = [r for r in X.R if r[0] == 4][0]
        yb = W[1]
        need(W[2] % 2 == 0 and W[2] >= 2, "W even")
        X.remove([q - 2, q + 2, yb, yb + 4])
        special.append(('quad', [(q + 2, -1), (q - 2, 1), (yb + 4, 1), (yb, -1)]))   # (q-2)+(y+4) = (q+2)+y
    target = None
    if iota:                                              # {1, b | b+1}: b in Q1, b+1 in W
        Wb = W[1]
        bb = next(x for x in range(Q1[1], X.top(Q1) + 1, 4) if (x + 1) % 8 == 6 and x + 1 >= Wb)
        need(bb + 1 <= X.top(W) and (bb + 1 - Wb) % 8 == 0, "1-triple: b + 1 at an even offset of W")
        X.remove([bb, bb + 1])
        special.append(('tri', [(1, 1), (bb + 1, -1), (bb, 1)]))
        target = X.find(bb + 2)
    if r8 in (0, 6):
        target = X.find(beta + 2 * c)
    if target is not None:                                # P-host quad u + w = y + y'
        P = X.find(beta - 2)
        need(P[2] % 2 == 1 and target[2] % 2 == 1, "P and target odd")
        u, y2 = P[1], X.top(P)
        Tt = X.top(target)
        d = 1
        while 2 * y2 - 2 * d - u > Tt:
            d += 2
        w = 2 * y2 - 2 * d - u
        y1 = y2 - 2 * d
        need(w >= target[1] and (w - target[1]) % 4 == 0 and y1 > u, "P-host quad lands in target")
        X.remove([u, w, y1, y2])
        special.append(('quad', [(y2, -1), (u, 1), (w, 1), (y1, -1)]))       # u + w = y1 + y2
    need(not X.odd_runs(), "all runs even")
    # ---- the domino parity: window quad {x, x+2 | x-1, x+3} or {x, x+6 | x+1, x+5} ----
    nO = sum(L for d, a_, L in X.R if d == 2)
    info['swap'] = 0
    if nO % 4 == 2:
        W = [r for r in X.R if r[0] == 4]
        done = False
        for r in sorted([r for r in X.R if r[0] == 2], key=lambda r: r[1]):
            for k in range(0, r[2] - 1, 2):
                x = r[1] + 2 * k
                for (o2, v1, v2_) in (((x + 2), x - 1, x + 3), ((x + 6), x + 1, x + 5)):
                    if o2 > X.top(r) or (o2 - x) % 4 == 0:
                        continue
                    ok = False
                    for wr in W:
                        if wr[1] <= v1 and v2_ <= X.top(wr) and (v1 - wr[1]) % 8 == 0:
                            ok = True
                    if ok:
                        X.remove([x, o2, v1, v2_])
                        special.append(('quad', [(x, 1), (v1, -1), (v2_, -1), (o2, 1)]))   # x + o2 = v1 + v2
                        done = True
                        break
                if done:
                    break
            if done:
                break
        need(done, "window quad for the domino parity")
        info['swap'] = 1
    need(not X.odd_runs(), "runs even after the window quad")
    # ---- dominoes; fives take difference-4 pairs (V first, then re-cut O 4-blocks from the top) ----
    d2, d4 = [], []
    for d, a_, L in X.R:
        for k in range(0, L, 2):
            x = a_ + d * k
            (d2 if d == 2 else d4).append((x, x + d))
    d4.sort()
    d2.sort(reverse=True)
    need_f = F - len(d4)
    keep = []
    while need_f > 0 and len(d2) >= 2:
        hi_, lo_ = d2[0], d2[1]
        if hi_[0] == lo_[0] + 4:
            d2 = d2[2:]
            d4 += [(lo_[0], lo_[0] + 4), (lo_[1], lo_[1] + 4)]
            need_f -= 2
        else:
            keep.append(d2.pop(0))
    d2 = sorted(d2 + keep)
    need(len(d4) >= F, "difference-4 pairs for the fives")
    d4.sort()
    for (s, v, b4), (x, x4) in zip(fives, d4[:F]):
        tiles.append(('five', [(x, 1), (x4, -1), (s, 1), (b4, -1), (v, 1)]))   # x + s + v = (b-4) + (x+4)
    d4 = d4[F:]
    need(len(d2) % 2 == 0 and len(d4) % 2 == 0, "pairs of each difference even")
    quads = []
    for lst in (d2, d4):
        for i in range(0, len(lst), 2):
            quads.append((lst[i], lst[i + 1]))
    tiles += special
    # ---- packing ----
    heads = {1: [g for k, g in tiles if k == 'five'], 2: [g for k, g in tiles if k == 'six'],
             3: [g for k, g in tiles if k == 'tri']}
    extra_quads = [g for k, g in tiles if k == 'quad']
    qi = 0
    items = []
    for k in sorted(Ls, key=lambda k: (-Ls[k], k)):
        L = Ls[k]
        cl = cells[k]
        pos = 0
        if L % 4:
            need(bool(heads[L % 4]), f"head tile of size {L % 4}")
            g = heads[L % 4].pop()
            items.append(dict(cells=cl[:len(g)], vals=g, quad=None))
            pos = len(g)
        while pos < L:
            if extra_quads:
                g = extra_quads.pop()
                items.append(dict(cells=cl[pos:pos + 4], vals=g, quad=None))
            else:
                need(qi < len(quads), "enough quads")
                (A, A2), (B, B2) = quads[qi]
                qi += 1
                items.append(dict(cells=cl[pos:pos + 4], vals=[(A2, -1), (A, 1), (B2, 1), (B, -1)],
                                  quad=(A, B, A2 - A)))
            pos += 4
        need(pos == L, "column filled exactly")
    need(not any(heads.values()) and qi == len(quads) and not extra_quads, "every tile placed")
    balance(items, info)
    f = dict(fixed)
    for it in items:
        for cc, (x, sg) in zip(it['cells'], it['vals']):
            need(cc not in f, "base used once")
            f[cc] = it['sign'] * sg * x
    info['z'] = z
    return f, info


def dsum(it):
    return sum(v2(cc) * sg * x for cc, (x, sg) in zip(it['cells'], it['vals']))


def balance(items, info):
    """Layer L: parity switch, greedy mirror (largest first), bank of step-2 AP quads."""
    bank = [it for it in items if it['quad'] and it['quad'][2] == 2 and it['quad'][1] == it['quad'][0] + 4]
    nonbank = [it for it in items if it not in bank]
    need(len(bank) >= 2, "K >= 2")
    info['switched'] = False
    if sum(dsum(it) for it in nonbank) % 2:
        for it in nonbank:
            g = it['vals']
            if len(g) == 3 and g[0][0] != 1 and g[1][1] == -1 and (g[2][0] - g[0][0]) % 2:
                (s, _), (b, _), (v, _) = g
                it['vals'] = [(b, -1), (v, 1), (s, 1)]
                break
        need(sum(dsum(it) for it in nonbank) % 2 == 0, "parity switch")
        info['switched'] = True
    Bcap = 10 * len(bank)
    sz = sorted((abs(dsum(it)), i) for i, it in enumerate(nonbank))
    run = 0
    for s, _ in sz:
        need(s <= Bcap + run, "greedy hypothesis")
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
    need(abs(r) <= Bcap and r % 2 == 0, "residual within the bank")
    rem = -r
    for t, it in enumerate(bank):
        left = len(bank) - t - 1
        for cand in (10, -10, 8, -8, 6, -6, 0):
            if reachable(rem - cand, left):
                break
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
                print(n, "progress; failures so far", nfail, flush=True)
            if '-v' in flags:
                print(n, n % 8, "ok", {k: info[k] for k in ('T', 'swap', 'switched', 'z')}, flush=True)
        except (Fail, StopIteration, ValueError, IndexError) as ex:
            nfail += 1
            last = n
            byres[n % 8] = byres.get(n % 8, 0) + 1
            if '-q' not in flags:
                print(n, n % 8, "FAIL", type(ex).__name__, ex, flush=True)
    print(f"range {lo}..{hi} step {step}: failures {nfail} (last {last}) by n mod 8 {byres}")
