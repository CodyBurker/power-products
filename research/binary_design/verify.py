"""Design L ("two Langford runs"): a search-free binary design.  Untrusted checker.

N = 2n.  Bases: x <= N with odd part <= N/4 (column k = odd part).  Exponents: the rest,
  S = odd (N/4, N/2],  V = 2S,  B = odd (N/2, N].
sigma = min S, tau = max S.  m = number of columns k >= 3 of odd length, F = number with
length = 1 (mod 4), H = number with length = 2 (mod 4).  c = floor(N/32), a = m - c.

  A-run (i < a):  s_i = sigma + 2i, v_i = 2 sigma + 4(a-1-i), b_i = s_i + v_i
        i >= F: triple {s_i, v_i | b_i};  i < F: five {s_i, v_i, x+2 | b_i + 2, x}
  C-run (j < c):  b'_j = tau + 2 + 2j, v'_j = 2 tau - 4(c-1-j), s'_j = v'_j - b'_j
        triple {s'_j, b'_j | v'_j}   (2-adic defect exactly 4c)
  coin block: three (1,3)-squares {x, x+4 | x+1, x+3} (defect 1) on six consecutive free V
  everything else: dominoes (x, x+2) of odd numbers, (v, v+4) of V; two equal dominoes make a
        quad, two odd dominoes and one V domino make a six.
  n = 2 (mod 4): base 1 becomes an exponent (junk).
  n = 1 (mod 4): extra base p^2 with exponent e, cell p carries 2e on the other side
        ((p^2)^e = p^(2e)); column p loses its first cell.
Column of length L: one atom of size 4, 5, 6, 3 for L = 0, 1, 2, 3 (mod 4), then quads.
Column 1 takes everything left (it is unconstrained).
(D): items = atoms and the single cells of column 1; sizes sorted must be complete
(each <= 1 + sum of the smaller ones) and of even total; then signs are chosen greedily.

The final check is independent of the design: 1..N used exactly once and, for every prime q,
sum over pairs of side * v_q(base) * exponent = 0.

Usage: python3 verify.py LO HI [STEP]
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


def build(n):
    N = 2 * n
    cols = {}
    for x in range(1, N + 1):
        k = odd(x)
        if 4 * k <= N:
            cols.setdefault(k, []).append(x)
    free = set(x for x in range(1, N + 1) if 4 * odd(x) > N)
    fixed = []          # pairs that are never flipped (defect 0)
    junk = []
    if n % 4 == 2:
        cols[1].remove(1)
        junk.append(1)
    p = None
    if n % 4 == 1:
        p = isqrt(5 * N // 8)
        if p % 2 == 0:
            p -= 1
        if not (4 * p * p > N and 4 * p <= N and p >= 3):
            raise Fail("no p")
        free.discard(p * p)
    sigma = min(x for x in range(1, N, 2) if 4 * x > N)
    tau = max(x for x in range(1, N, 2) if 2 * x <= N)
    Leff = {k: len(cs) for k, cs in cols.items() if k != 1}
    if p:
        Leff[p] -= 1
    m = sum(1 for L in Leff.values() if L % 2)
    F = sum(1 for L in Leff.values() if L % 4 == 1)
    H = sum(1 for L in Leff.values() if L % 4 == 2)
    T = m - F
    Qdem = sum((L - {0: 4, 1: 5, 2: 6, 3: 3}[L % 4]) // 4 for L in Leff.values())
    Q0 = sum(1 for L in Leff.values() if L % 4 == 0)
    c = N // 32
    a = m - c
    if a < F:
        raise Fail("a < F")

    def take(xs):
        for x in xs:
            if x not in free:
                raise Fail(f"element {x} not free")
            free.discard(x)

    triples, fivecores, coins1, quads = [], [], [], []
    for i in range(a):
        s, v = sigma + 2 * i, 2 * sigma + 4 * (a - 1 - i)
        if i < F:
            take([s, v, s + v + 2])
            fivecores.append((s, v))
        else:
            take([s, v, s + v])
            triples.append([(s, 1), (s + v, -1), (v, 1)])            # defect v - s
    ctr = []
    for j in range(c):
        b, v = tau + 2 + 2 * j, 2 * tau - 4 * (c - 1 - j)
        s = v - b
        take([s, b, v])
        ctr.append([(s, 1), (v, -1), (b, 1)])                        # defect b - s = 4c
    if p:
        e = sigma + 2 * a
        take([e, 2 * e])
        fixed += [(p * p, e), (p, -2 * e)]
    x = 2 * sigma + 4 * a + (4 if p else 0)
    for y in (x, x + 8, x + 16):
        take([y, y + 1, y + 3, y + 4])
        coins1.append([(y + 3, -1), (y + 4, 1), (y, 1), (y + 1, -1)])   # defect 1
    take([x + 5, x + 7, x + 13, x + 15])
    quads.append([(x + 7, -1), (x + 5, 1), (x + 15, 1), (x + 13, -1)])  # defect 4

    # ---- runs and dominoes
    def dominoes(elems, step):
        out, single = [], []
        i = 0
        while i < len(elems):
            if i + 1 < len(elems) and elems[i + 1] == elems[i] + step:
                out.append(elems[i])
                i += 2
            else:
                single.append(elems[i])
                i += 1
        return out, single
    D2, s2 = dominoes(sorted(x for x in free if x % 2), 2)
    D4, s4 = dominoes(sorted(x for x in free if x % 2 == 0), 4)
    junk += s2 + s4
    if len(D2) < F + 2 * H or len(D4) < H:
        raise Fail("not enough dominoes")
    fives = []
    for i, (s, v) in enumerate(fivecores):
        x = D2[i]
        fives.append([(x + 2, 1), (x, -1), (s, 1), (s + v + 2, -1), (v, 1)])
    sixes = []
    for i in range(H):
        A, Bq, C = D2[F + 2 * i], D2[F + 2 * i + 1], D4[i]
        sixes.append([(A + 2, 1), (A, -1), (Bq, -1), (Bq + 2, 1), (C, 1), (C + 4, -1)])
    loose = []
    for D, d in ((D2[F + 2 * H:], 2), (D4[H:], 4)):
        i = 0
        while i + 1 < len(D):
            blk = D[i:i + 4]
            if len(blk) == 4 and blk[3] - blk[0] == 6 * d:
                for A, Bq in ((blk[0], blk[2]), (blk[1], blk[3])):
                    quads.append([(A + d, -1), (A, 1), (Bq + d, 1), (Bq, -1)])   # defect 2d
                i += 4
            else:
                A, Bq = D[i], D[i + 1]
                loose.append([(A + d, -1), (A, 1), (Bq + d, 1), (Bq, -1)])
                i += 2
        if i < len(D):
            junk += [D[i], D[i] + d]
    allq = coins1 + loose + quads
    if len(allq) < Qdem + Q0:
        raise Fail(f"too few quads: {len(allq)} < {Qdem + Q0}")
    if len(triples) + len(ctr) != T:
        raise Fail("triple count")
    nat = len(junk)
    # ---- fill the columns
    heads = {1: fives, 2: sixes, 3: ctr + triples, 0: allq}
    colseq = {}
    for k in sorted(Leff, reverse=True):
        L = Leff[k]
        seq = [heads[L % 4].pop(0)]
        while sum(len(g) for g in seq) < L:
            seq.append(heads[0].pop(0))
        colseq[k] = seq
    if heads[1] or heads[2] or heads[3]:
        raise Fail("atoms left over")
    cells1 = cols[1]
    if len(junk) + 4 * len(allq) != len(cells1):
        raise Fail(f"column 1: junk {len(junk)} + 4*{len(allq)} != {len(cells1)}")

    # ---- items with 2-adic defects
    def place(cells, seq):
        return [(cc, sg * xx) for cc, (xx, sg) in zip(cells, seq)]
    items = []
    switch = None
    for k, seq in colseq.items():
        cells = cols[k][1:] if k == p else cols[k]
        pos = 0
        for g in seq:
            items.append(place(cells[pos:pos + len(g)], g))
            if switch is None and len(g) == 3 and g[1][1] == -1 and g[2][0] - g[0][0] == 4 * c:
                switch = (len(items) - 1, cells[pos:pos + 3], g)
            pos += len(g)
    for cc, xx in zip(cells1, sorted(junk)):
        items.append([(cc, xx)])
    pos = len(junk)
    for g in allq:
        items.append(place(cells1[pos:pos + 4], g))
        pos += 4

    def size(it):
        return abs(sum(v2(b) * fx for b, fx in it))
    if sum(size(it) for it in items) % 2:
        idx, cells, g = switch
        (s, _), (v, _), (b, _) = g
        items[idx] = place(cells, [(v, -1), (b, 1), (s, 1)])          # defect b + 2s (odd)
    sizes = [size(it) for it in items]
    order = sorted(range(len(items)), key=lambda i: sizes[i])
    run = 0
    for i in order:
        if sizes[i] > run + 1:
            raise Fail(f"incomplete at size {sizes[i]}, sum below {run}")
        run += sizes[i]
    t = 0
    f = dict(fixed)
    for i in reversed(order):
        d = sum(v2(b) * fx for b, fx in items[i])
        sg = 1 if (d >= 0) == (t >= 0) else -1
        t -= sg * d
        for b, fx in items[i]:
            if b in f:
                raise Fail("base used twice")
            f[b] = sg * fx
    if t:
        raise Fail(f"D = {t}")
    small = sum(s for s in sizes if s in (1, 4, 8))
    big = max(s for s in sizes if s != 4 * c)
    info = dict(N=N, m=m, F=F, H=H, a=a, c=c, natjunk=nat, L1=len(cells1), surplusQ=len(allq),
                loose=len(loose), coin4=sizes.count(4), coin8=sizes.count(8),
                coinsum=small, need=4 * c, maxsize=big, tier2=sizes.count(4 * c) * 4 * c)
    return f, info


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


def check(n, f):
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
    return "ok" if not bad else f"primes unbalanced {bad[:5]}"


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:]]
    lo, hi = args[0], args[1]
    step = args[2] if len(args) > 2 else 1
    worst = 0
    nfail = 0
    minmargin = None
    for n in range(lo, hi + 1, step):
        try:
            f, info = build(n)
            res = check(n, f)
            worst = max(worst, info['natjunk'])
            mg = info['coinsum'] - info['need']
            minmargin = mg if minmargin is None else min(minmargin, mg)
            if res != "ok":
                nfail += 1
            if res != "ok" or step > 1 or n % 500 == 0:
                print(n, n % 4, res, info, flush=True)
        except Fail as ex:
            nfail += 1
            print(n, n % 4, "FAIL", ex, flush=True)
    print(f"range {lo}..{hi} step {step}: failures {nfail}, max natural junk {worst}, "
          f"min (coin sum - 4c) {minmargin}")
