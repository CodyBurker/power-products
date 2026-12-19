"""Design L-lite (Agent G).  Untrusted checker; the design is stated in SUMMARY.md / LITE.md.

Same skeleton as Design L v4 (research/binary_final/ref/PROOF.md on exp/binary-final), with
these concepts REMOVED:
  * the coin block (coins 1, 2, 4 and the parameter x1): the bank is the set of odd block
    quads {x, x+6 | x+2, x+4}, each of which can be placed with 2-adic size 0, 6, 8 or 10;
  * the levels 8, 16, 4c and the inequalities (K), (T): one greedy pass (largest first) plus
    the bank;
  * block quads / spare dominoes / loose quads as separate notions: each chain's free elements
    are cut into dominoes inside runs, and consecutive dominoes are paired into quads;
  * the three chains S, V, B become two: O = odd (N/4, N] and V.
Kept: A-run (with fives), C-run, sixes (8-windows), junk -> column 1, square gadget (n = 1 mod 4),
exponent 1 (n = 2 mod 4), one parity switch.

Options (command line flags) to test further removals:
  --c=K      C-run length K*N/32 (default 1; the C-run is no longer an absorber level)
  --noC      no C-run at all (expected to fail: A-run capacity is N/16)

Usage: python3 lite.py LO HI [STEP] [--big]   (--big: also compare the two products exactly)
"""
import sys
from math import isqrt


class Fail(Exception):
    pass


def odd(x):
    while x % 2 == 0:
        x //= 2
    return x


def v2(x):
    c = 0
    while x % 2 == 0:
        x //= 2
        c += 1
    return c


def build(n, opts=None):
    opts = opts or {}
    N = 2 * n
    cols = {}
    for x in range(1, N + 1):
        k = odd(x)
        if 4 * k <= N:
            cols.setdefault(k, []).append(x)
    E = set(x for x in range(1, N + 1) if 4 * odd(x) > N)
    free = set(E)
    fixed = []
    junk = []
    if n % 4 == 2:                       # one base too many: 1 becomes an exponent
        cols[1].remove(1)
        junk.append(1)
    sigma = N // 4 + 1 + (N // 4) % 2    # least odd > N/4
    tau = n - 1 + n % 2                  # greatest odd <= N/2
    p = None
    if n % 4 == 1:                       # one base too few: (p^2)^e = p^(2e)
        p = isqrt(opts.get("pnum", 87) * N // 128)
        if p % 2 == 0:
            p -= 1
        if not (4 * p * p > N and 4 * p <= N and p >= 3):
            raise Fail("no p")
    Leff = {k: len(cs) for k, cs in cols.items() if k != 1}
    if p:
        Leff[p] -= 1
    m = sum(1 for L in Leff.values() if L % 2)
    F = sum(1 for L in Leff.values() if L % 4 == 1)
    H = sum(1 for L in Leff.values() if L % 4 == 2)
    T = m - F
    c = (N // 32) * opts.get('cmul', 1) if not opts.get('noC') else 0
    if opts.get('cnat'):          # S = A-run, (e), C-run, top c elements: c = |S| - m - eps
        c = (tau - sigma) // 2 + 1 - m - (1 if p else 0)
    a = m - c
    if a < F:
        raise Fail("a < F")

    def take(xs):
        for x in xs:
            if x not in free:
                raise Fail(f"element {x} not free")
            free.discard(x)

    eps = 1 if p else 0
    x0 = 2 * sigma + 4 * a + 4 * eps
    xi = tau + 2 * c + 2
    triples, fives, sixes = [], [], []
    for i in range(a):                   # A-run: s + v = b
        s, v = sigma + 2 * i, 2 * sigma + 4 * (a - 1 - i)
        if i < F and opts.get('pooldom'):
            take([s, v, s + v + 2])        # the domino is taken from the pool later
            fives.append([None, None, (s, 1), (s + v + 2, -1), (v, 1)])
        elif i < F:
            x = xi + 4 * i
            take([s, v, s + v + 2, x, x + 2])
            fives.append([(x + 2, 1), (x, -1), (s, 1), (s + v + 2, -1), (v, 1)])
        else:
            take([s, v, s + v])
            triples.append([(s, 1), (s + v, -1), (v, 1)])            # size v - s (odd)
    for j in range(c):                   # C-run: s' + b' = v'
        b, v = tau + 2 + 2 * j, 2 * tau - 4 * (c - 1 - j)
        s = v - b
        take([s, b, v])
        triples.append([(s, 1), (v, -1), (b, 1)])                  # size 4c
    for j in range(H):                   # sixes: the six exponents of an 8-window
        y = x0 - 1 + 8 * j
        take([y, y + 1, y + 2, y + 4, y + 5, y + 6])
        sixes.append([(y + 2, 1), (y, -1), (y + 4, -1), (y + 6, 1), (y + 1, 1), (y + 5, -1)])
    if p:
        e = sigma + 2 * a
        take([e, 2 * e, p * p])
        fixed += [(p * p, e), (p, -2 * e)]
    # ---- free elements: two chains O (odd, step 2) and V (step 4); dominoes inside runs,
    #      consecutive dominoes paired into quads; leftovers are junk
    quads = []
    nbank = 0
    for d, chain in ((2, sorted(x for x in free if x % 2)), (4, sorted(x for x in free if x % 2 == 0))):
        dom = []
        i = 0
        while i < len(chain):
            if i + 1 < len(chain) and chain[i + 1] == chain[i] + d:
                dom.append(chain[i])
                i += 2
            else:
                junk.append(chain[i])
                i += 1
        if d == 2 and opts.get('pooldom'):
            if len(dom) < F:
                raise Fail("not enough dominoes for the fives")
            for fv in fives:
                x = dom.pop()
                fv[0], fv[1] = (x + 2, 1), (x, -1)
        for t in range(0, len(dom) - 1, 2):
            A, B = dom[t], dom[t + 1]
            quads.append((A, B, d))
            if d == 2 and B == A + 4:
                nbank += 1
        if len(dom) % 2:
            junk += [dom[-1], dom[-1] + d]
    cells1 = cols[1]
    if len(junk) > len(cells1):
        raise Fail(f"junk {len(junk)} exceeds column 1 ({len(cells1)} cells)")
    # ---- fill the columns: one atom of size t(L) in {0,5,6,3}, then quads
    heads = {1: fives, 2: sixes, 3: triples}
    qi = 0
    colseq = {}
    for k in sorted(Leff, reverse=True):
        L = Leff[k]
        seq = []
        if L % 4:
            if not heads[L % 4]:
                raise Fail(f"no atom of size {L % 4}")
            seq.append(('atom', heads[L % 4].pop()))
        while sum(len(g[1]) if g[0] == 'atom' else 4 for g in seq) < L:
            if qi >= len(quads):
                raise Fail("quads exhausted")
            seq.append(('quad', quads[qi]))
            qi += 1
        colseq[k] = seq
    if any(heads.values()):
        raise Fail("atoms left over")
    surplus = quads[qi:]
    col1 = sorted(junk)
    for (A, B, d) in surplus:
        col1 += [A + d, A, B + d, B]
    if len(col1) != len(cells1):
        raise Fail(f"column 1 count {len(col1)} != {len(cells1)}")
    # ---- items: (cells, signed values, kind)
    items = []      # each: dict(cells=[...], vals=[...] (signed), bank=bool)

    def quad_seq(A, B, d):
        # order (A+d, A, B+d, B), signs (-,+,+,-): size |B - A - 2d|; block quads: size 0
        return [(A + d, -1), (A, 1), (B + d, 1), (B, -1)]
    for k, seq in colseq.items():
        cells = cols[k][1:] if k == p else cols[k]
        pos = 0
        for kind, g in seq:
            if kind == 'quad':
                A, B, d = g
                vals = quad_seq(A, B, d)
                bank = (d == 2 and B == A + 4)
            else:
                vals = g
                bank = False
            items.append(dict(cells=cells[pos:pos + len(vals)], vals=vals, bank=bank, quad=g if kind == 'quad' else None))
            pos += len(vals)
    # column 1: junk as single cells, then the surplus quads (as atoms on 4 consecutive cells)
    pos = 0
    for x in sorted(junk):
        items.append(dict(cells=[cells1[pos]], vals=[(x, 1)], bank=False, quad=None))
        pos += 1
    for g in surplus:
        A, B, d = g
        items.append(dict(cells=cells1[pos:pos + 4], vals=quad_seq(A, B, d),
                          bank=(d == 2 and B == A + 4), quad=g))
        pos += 4

    def dsum(it):
        return sum(v2(cc) * sg * x for cc, (x, sg) in zip(it['cells'], it['vals']))
    nonbank = [it for it in items if not it['bank']]
    bank = [it for it in items if it['bank']]
    if len(bank) < 2:
        raise Fail("bank too small")
    # parity switch: if the total is odd, reorder one A-triple (s, b, v) -> (b, v, s): size 2s+v
    switched = bool(sum(dsum(it) for it in nonbank) % 2)
    if switched:
        for it in nonbank:
            g = it['vals']
            if len(g) == 3 and g[1][1] == -1 and g[0][1] == 1 and (g[2][0] - g[0][0]) % 2:
                (s, _), (b, _), (v, _) = g
                it['vals'] = [(b, -1), (v, 1), (s, 1)]
                break
        else:
            raise Fail("no parity switch")
        if sum(dsum(it) for it in nonbank) % 2:
            raise Fail("parity switch failed")
    Bcap = 10 * len(bank)
    # greedy, largest first; completeness w.r.t. the bank: each size <= Bcap + sum of smaller
    sz = sorted(((abs(dsum(it)), idx) for idx, it in enumerate(nonbank)))
    run = 0
    worst_ratio = 0
    for s, idx in sz:
        if s > Bcap + run:
            raise Fail(f"incomplete: size {s} > bank {Bcap} + {run}")
        run += s
    r = 0
    for s, idx in reversed(sz):
        it = nonbank[idx]
        dd = dsum(it)
        sg = -1 if (r > 0) == (dd > 0) else 1
        if dd == 0:
            sg = 1
        r += sg * dd
        it['sign'] = sg
    if abs(r) > Bcap or r % 2:
        raise Fail(f"residual {r} not absorbable (bank {Bcap})")
    # bank: choose for each block quad a size in {0, +-6, +-8, +-10} summing to -r
    target = -r
    choice = []
    rem = target
    for t in range(len(bank)):
        left = len(bank) - t - 1
        best = None
        for cand in (10, -10, 8, -8, 6, -6, 0):
            if reachable(rem - cand, left):
                best = cand
                break
        if best is None:
            raise Fail(f"bank cannot reach {rem}")
        choice.append(best)
        rem -= best
    if rem:
        raise Fail("bank residual")
    for it, want in zip(bank, choice):
        A, B, d = it['quad']
        x = A          # block quad x, x+2, x+4, x+6
        orders = {0: [(x + 2, -1), (x, 1), (x + 6, 1), (x + 4, -1)],
                  8: [(x, 1), (x + 2, -1), (x + 4, -1), (x + 6, 1)],
                  10: [(x, 1), (x + 4, -1), (x + 2, -1), (x + 6, 1)],
                  6: [(x + 4, -1), (x, 1), (x + 6, 1), (x + 2, -1)]}
        vals = orders[abs(want)]
        it['vals'] = vals
        it['sign'] = 1
        got = dsum(it)
        if abs(got) != abs(want):
            raise Fail(f"bank order wrong {got} {want}")
        if got != want:
            it['sign'] = -1
    f = dict(fixed)
    for it in items:
        for cc, (x, sg) in zip(it['cells'], it['vals']):
            if cc in f:
                raise Fail("base used twice")
            f[cc] = it['sign'] * sg * x
    L1 = len(cols[1])
    paper = dict(bank=(4 * c <= 10 * len(bank)), top=(sz[-1][0] <= L1 * N),
                 level=(L1 * N <= 10 * len(bank) + 4 * c * c),
                 junk=(len(junk) <= 12 + (1 if p else 0)))
    S_size = (tau - sigma) // 2 + 1
    if opts.get('cnat'):
        # the chain inequalities of LITE.md, literally
        paper.update(
            V=(m + 2 * H + eps <= S_size),
            O1=(tau + 2 * c + 2 <= x0 - 1 and (not p or tau + 2 * c + 2 <= p * p <= x0 - 3)),
            O2=(2 * a + 8 * H + 4 * eps + 1 <= sigma),
            O3=(4 * a <= N + 1 - 3 * sigma),
            F=(F <= a))
    if opts.get('strict') and not all(paper.values()):
        raise Fail(f"paper condition violated {paper}")
    info = dict(paper_ok=all(paper.values()), switched=switched, N=N, m=m, F=F, H=H, a=a, c=c, junk=len(junk), L1=len(cells1), bank=len(bank),
                Bcap=Bcap, maxsize=sz[-1][0], quads=len(quads), surplus=len(surplus))
    return f, info


def reachable(t, k):
    """t even reachable as a sum of k terms from {0, +-6, +-8, +-10}?"""
    if t % 2:
        return False
    t = abs(t)
    if k == 0:
        return t == 0
    if k == 1:
        return t in (0, 6, 8, 10)
    return t <= 10 * k


_spf = [0, 1]


def spf_upto(N):
    global _spf
    if len(_spf) > N:
        return _spf
    spf = list(range(N + 1))
    for i in range(2, isqrt(N) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    _spf = spf
    return spf


def check(n, f, big=False):
    """Independent check: f maps base -> signed exponent; 1..2n used once; all primes balance."""
    N = 2 * n
    if len(f) != n:
        return f"{len(f)} pairs"
    if sorted(list(f) + [abs(v) for v in f.values()]) != list(range(1, N + 1)):
        return "not a permutation"
    spf = spf_upto(N)
    bal = {}
    for b, e in f.items():
        while b > 1:
            q = spf[b]
            bal[q] = bal.get(q, 0) + e
            b //= q
    bad = [q for q, v in bal.items() if v]
    if bad:
        return f"primes unbalanced {bad[:5]}"
    if big:
        # independent of the factorisation: compare the two products modulo five large primes
        # (the exact test is the prime-exponent balance above; full big-int products are too
        # slow for n in the thousands)
        for P in (2305843009213693951, 4611686018427387847, 9223372036854775783,
                  1000000000000000003, 999999999999999989):
            L = R = 1
            for b, e in f.items():
                if e > 0:
                    L = L * pow(b, e, P) % P
                else:
                    R = R * pow(b, -e, P) % P
            if L != R:
                return f"products differ mod {P}"
    return "ok"


if __name__ == "__main__":
    flags = [a for a in sys.argv[1:] if a.startswith('-')]
    args = [int(x) for x in sys.argv[1:] if not x.startswith('-')]
    opts = {}
    for fl in flags:
        if fl.startswith('--c='):
            opts['cmul'] = int(fl[4:])
        if fl.startswith('--p='):
            opts['pnum'] = int(fl[4:])
        if fl == '--v2':
            opts.update(pooldom=True, cnat=True, pnum=84, strict=True)
        if fl == '--cnat':
            opts['cnat'] = True
        if fl == '--pooldom':
            opts['pooldom'] = True
        if fl == '--noC':
            opts['noC'] = True
    big = '--big' in flags
    lo, hi = args[0], args[1]
    step = args[2] if len(args) > 2 else 1
    nfail = 0
    worst = 0
    firstfail = None
    lastfail = None
    for n in range(lo, hi + 1, step):
        try:
            f, info = build(n, opts)
            res = check(n, f, big)
            worst = max(worst, info['junk'])
            if res != "ok":
                nfail += 1
                print(n, n % 4, res, info, flush=True)
            elif step > 1 or n % 1000 == 0:
                print(n, n % 4, res, info, flush=True)
        except Fail as ex:
            nfail += 1
            lastfail = n
            if firstfail is None:
                firstfail = n
            if '-q' not in sys.argv:
                print(n, n % 4, "FAIL", ex, flush=True)
    print(f"range {lo}..{hi} step {step}: failures {nfail} (first {firstfail}, last {lastfail}), max junk {worst}")
