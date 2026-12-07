"""Design L ("two Langford runs"): a search-free binary design.  Untrusted checker.
The design and its proof are in PROOF.md (same directory); the names below follow it.

N = 2n >= 8192.  Bases: x <= N with odd part <= N/4 (column k = odd part).  Exponents: the rest,
  S = odd [sigma, tau],  V = 2S,  B = odd [tau+2, N-1].
m, F, H = number of columns k >= 3 of odd length, of length 1 (mod 4), of length 2 (mod 4)
(for n = 1 mod 4, column p counts with its shortened length).
c = floor(N/32), a = m - c, eps = [n = 1 mod 4], x0 = 2 sigma + 4a + 4 eps, x1 = x0 + 8H.

  A-run (i < a):  s_i = sigma + 2i, v_i = 2 sigma + 4(a-1-i), b_i = s_i + v_i
        i >= F: triple {s_i, v_i | b_i};  i < F: five {s_i, v_i, xi_i+2 | b_i+2, xi_i},
        xi_i = tau + 2c + 2 + 4i
  C-run (j < c):  b'_j = tau+2+2j, v'_j = 2 tau - 4(c-1-j), s'_j = v'_j - b'_j;
        triple {s'_j, b'_j | v'_j}, 2-adic size exactly 4c
  sixes (j < H):  {y+1, y+2, y+6 | y, y+4, y+5}, y = x0 - 1 + 8j
  coin block:     {x1, x1+4 | x1+1, x1+3} (size 1), {x1+9, x1+17 | x1+11, x1+15} (size 2),
                  {x1-1, x1+13 | x1+5, x1+7} (size 4)
  free runs R1, R2, M', M'', U (odd) and W (V), cut into block quads {x, x+3d | x+d, x+2d}
        (size 4d = 8 or 16); spare dominoes pair into loose quads; the rest is junk.
  n = 2 (mod 4): base 1 becomes an exponent (junk).
  n = 1 (mod 4): (p^2)^e = p^(2e), e = sigma + 2a, p = greatest odd with p^2 <= 87N/128.
Column of length L: one atom of size 4, 5, 6, 3 for L = 0, 1, 2, 3 (mod 4), then quads.
Column 1 takes the junk and the surplus quads.
(D): items = atoms and the single cells of column 1; the sorted sizes must be complete
(each <= 1 + sum of the smaller ones) with even total; then signs are chosen greedily.

Checks: the free set equals the named runs exactly; the inequalities of PROOF.md hold
literally (`paper`); and, independently of the design, 1..N is used exactly once and for
every prime q the sum over pairs of side * v_q(base) * exponent is 0.
Column 1 is treated as in the Lean interface (research/binary_final/Obligations.lean on
exp/binary-final): single cells only; the fields bank1, bank2, bank4, chain, maxBound, parity
of `LayoutOK` are checked with m = 1 and levels (K8, 8), (K16, 16), (c', 4c) (`iface`).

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
    E = set(x for x in range(1, N + 1) if 4 * odd(x) > N)
    free = set(E)
    fixed = []          # pairs that are never flipped (2-adic defect 0)
    junk = []
    if n % 4 == 2:      # base 1 becomes an exponent
        cols[1].remove(1)
        junk.append(1)
    sigma = N // 4 + 1 + (N // 4) % 2          # least odd > N/4
    tau = n - 1 + n % 2                        # greatest odd <= N/2
    assert sigma == min(x for x in E if x % 2) and tau == max(x for x in E if x % 2 and 2 * x <= N)
    p = None
    if n % 4 == 1:      # square gadget (p^2)^e = p^(2e)
        p = isqrt(87 * N // 128)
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
    Qneed = sum((L - {0: 0, 1: 5, 2: 6, 3: 3}[L % 4]) // 4 for L in Leff.values())
    c = N // 32
    a = m - c
    if a < F:
        raise Fail("a < F")

    def take(xs):
        for x in xs:
            if x not in free:
                raise Fail(f"element {x} not free")
            free.discard(x)

    # ---- the explicit pieces (every formula is affine in the index)
    shift = 1 if p else 0
    x0 = 2 * sigma + 4 * a + 4 * shift                    # coin block
    xi = tau + 2 * c + 2                                  # five dominoes
    x1 = x0 + 8 * H                                       # coin block (after the H sixes)
    triples, fives, ctr, sixes, coins1, quads, loose = [], [], [], [], [], [], []
    for i in range(a):
        s, v = sigma + 2 * i, 2 * sigma + 4 * (a - 1 - i)
        if i < F:
            x = xi + 4 * i
            take([s, v, s + v + 2, x, x + 2])
            fives.append([(x + 2, 1), (x, -1), (s, 1), (s + v + 2, -1), (v, 1)])
        else:
            take([s, v, s + v])
            triples.append([(s, 1), (s + v, -1), (v, 1)])            # defect v - s
    for j in range(c):
        b, v = tau + 2 + 2 * j, 2 * tau - 4 * (c - 1 - j)
        s = v - b
        take([s, b, v])
        ctr.append([(s, 1), (v, -1), (b, 1)])                        # defect b - s = 4c
    for j in range(H):
        y = x0 - 1 + 8 * j                                # window y..y+7, y = 1 (mod 4)
        w = y + 1
        take([y, y + 2, y + 4, y + 6, w, w + 4])
        sixes.append([(y + 2, 1), (y, -1), (y + 4, -1), (y + 6, 1), (w, 1), (w + 4, -1)])
    take([x1 + t for t in (-1, 0, 1, 3, 4, 5, 7, 9, 11, 13, 15, 17)])
    coins1.append([(x1 + 3, -1), (x1 + 4, 1), (x1, 1), (x1 + 1, -1)])            # defect 1
    coins1.append([(x1 + 11, -1), (x1 + 9, 1), (x1 + 17, 1), (x1 + 15, -1)])     # defect 2
    coin4 = [(x1 + 5, -1), (x1 - 1, 1), (x1 + 13, 1), (x1 + 7, -1)]              # defect 4
    hole = 3 * sigma + 4 * a - 2 * F - 2
    take([hole])
    junk.append(hole)
    if p:
        e = sigma + 2 * a
        take([e, 2 * e, p * p])
        fixed += [(p * p, e), (p, -2 * e)]
    # ---- the free runs: (lo, hi, step); what is left must be exactly these intervals
    runs = [(sigma + 2 * a + 2 * shift, tau - 4 * c, 2),                 # R1
            (tau - 2 * c + 2, tau, 2),                                   # R2
            (3 * sigma + 4 * a, N - 1, 2),                               # U
            (x1 + 19, 3 * sigma + 2 * a - 4, 2),                         # M''
            (x1 + 8, 2 * tau - 4 * c, 4)]                                # W
    if p:
        runs += [(xi + 4 * F, p * p - 2, 2), (p * p + 2, x0 - 3, 2)]     # M' split at the hole p^2
    else:
        runs += [(xi + 4 * F, x0 - 3, 2)]                                # M'
    if sorted(free) != sorted(x for lo, hi, d in runs for x in range(lo, hi + 1, d)):
        raise Fail("free set is not the union of the named runs")
    if any(hi < lo - d for lo, hi, d in runs):
        raise Fail("a run has negative length")
    spare = {2: [], 4: []}
    for lo, hi, d in runs:
        x = lo
        while x + 3 * d <= hi:
            quads.append([(x, 1), (x + d, -1), (x + 2 * d, -1), (x + 3 * d, 1)])   # defect 4d
            x += 4 * d
        if x + d <= hi:
            spare[d].append(x)
            x += 2 * d
        if x <= hi:
            junk.append(x)
    for d in (2, 4):
        D = sorted(spare[d])
        while len(D) >= 2:
            A, Bq = D.pop(0), D.pop(0)
            loose.append([(A + d, -1), (A, 1), (Bq + d, 1), (Bq, -1)])
        junk += [y for A in D for y in (A, A + d)]
    K8_all = sum(1 for g in quads if g[0][0] % 2)          # odd block quads formed
    allq = coins1 + [coin4] + loose + quads
    nat = len(junk)
    cells1 = cols[1]
    if nat > len(cells1):
        raise Fail(f"junk {nat} exceeds column 1 ({len(cells1)} cells)")
    if len(triples) + len(ctr) != T:
        raise Fail("triple count")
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
    # column 1 as in the Lean interface (Obligations.lean, `Layout.junk`): single cells only,
    # the junk in increasing order and then the elements of the surplus quads
    surplus = len(allq)
    col1 = sorted(junk) + [xx for g in allq for xx, _ in g]
    for cc, xx in zip(cells1, col1):
        items.append([(cc, xx)])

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
    # ---- the inequalities used in the paper proof (PROOF.md), checked literally
    L1 = len(cols[1])
    tier3 = max(s for s in sizes if s not in (1, 2, 4, 8, 16, 4 * c))
    # the fields of `LayoutOK` (Obligations.lean, interface v4) with m = 1 and three levels
    levels = [(sizes.count(8), 8), (sizes.count(16), 16), (sizes.count(4 * c), 4 * c)]
    bank, chain_ok = 8, True
    for cnt, w in levels:
        chain_ok = chain_ok and 4 < w <= bank
        bank += cnt * w
    paper = dict(
        counts=(5 * N <= 64 * (m + 3) and 128 * (m - 4) <= 11 * N and 512 * (F - 3) <= 9 * N
                and 1024 * (H - 3) <= 9 * N and 16 * (T + 2) >= N),
        I1=(a >= F), I2=(a <= N // 16 - 2), I3=(2 * a + 4 * c <= N // 4 - 5),
        I4=(4 * a + 4 * c + 8 * H <= N // 2 - 30), I5=(2 * c + 4 * F + 2 <= 4 * a),
        I6=(2 * a + 8 * H <= N // 4 - 31),
        junk=(nat <= 12 and nat <= L1),
        base=(sizes.count(1) >= 1 and sizes.count(2) >= 1 and sizes.count(4) >= 1),
        coins=(8 + 8 * sizes.count(8) >= 4 * c and 17 * N <= 64 * (8 * K8_all + 116)
               and sizes.count(8) >= K8_all - surplus and 4 * surplus <= L1),
        iface=(1 in sizes and 2 in sizes and sizes.count(4) >= 1 and chain_ok
               and len({w for _, w in levels}) == 3 and max(sizes) <= bank
               and sum(sizes) % 2 == 0),
        psq=(p is None or 81 * N + 16 * 128 <= 128 * p * p <= 87 * N),
        tier2=(4 * c * (sizes.count(4 * c)) >= tier3 - 1 and sizes.count(4 * c) >= c - 1),
        tier3=(tier3 <= (L1 + 1) * N))
    info = dict(N=N, m=m, F=F, H=H, a=a, c=c, junk=nat, L1=L1, coin8=sizes.count(8),
                coin16=sizes.count(16), loose=len(loose), maxsize=tier3,
                paper_ok=all(paper.values()), paper_bad=[k for k, v in paper.items() if not v])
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
    minmargin = 0
    for n in range(lo, hi + 1, step):
        try:
            f, info = build(n)
            res = check(n, f)
            worst = max(worst, info['junk'])
            if not info['paper_ok']:
                minmargin += 1
            if res != "ok":
                nfail += 1
            if res != "ok" or step > 1 or n % 500 == 0 or not info['paper_ok']:
                print(n, n % 4, res, info, flush=True)
        except Fail as ex:
            nfail += 1
            print(n, n % 4, "FAIL", ex, flush=True)
    print(f"range {lo}..{hi} step {step}: failures {nfail}, max junk {worst}, "
          f"paper inequalities violated for {minmargin} values of n")
