"""Agent D6: a literal Python port of the Lean Free Sixes rules (exp/free6-lean @ 2307610:
`Slide/Layout.lean` + `Free6/Layout.lean`, `Free6/Spec.lean`; LN blocks) -- a discovery tool,
NOT a proof.  Every Nat subtraction is truncated (`sub`), every division is floor, exactly as in
Lean.  `evaluate(n)` returns the values of the specs' fields and of the hypotheses of
`solution_of_inventory_unsorted` (with the greedy hypothesis `hg` tested directly, as in agent N's
`lean/Dump.lean` `works`).  Cross-checked against N's Lean evaluation
`n/data/lean_rules_work_3_4095.txt` by `crosscheck.py`.

Optional `mods` (a set of strings) switch on rule modifications (see MODS below); with no mods
the port is the Lean definition.
"""
from math import isqrt


def sub(a, b):
    return a - b if a > b else 0


def log2(x):
    return x.bit_length() - 1 if x > 0 else 0


def height(N, k):
    return log2(N // k) + 1


def sqp(n):
    s = isqrt(n)
    return s if s % 2 == 1 else sub(s, 1)


# ---------------------------------------------------------------- LN blocks (lists of (e, sign))
T, Fa = True, False


def tripleBlock(s, v):
    return [(s, T), (s + v, Fa), (v, T)]


def tripleBlock_(s, v):
    return [(s + v, Fa), (v, T), (s, T)]


def fiveBlock(s, v, x):
    return [(s, T), (s + v + 4, Fa), (v, T), (x + 4, T), (x, Fa)]


def pairBlock(d, x, y):
    return [(x, T), (x + d, Fa), (y, Fa), (y + d, T)]


def apBlock(x):
    return pairBlock(2, x, x + 4)


def winLA0(r):
    return [(r, Fa), (r + 1, T), (r + 5, T), (r + 6, Fa)]


def winLA1(r):
    return [(r + 3, T), (r + 4, Fa), (r + 6, Fa), (r + 7, T)]


def freeSix(w, x):
    return [(x, T), (x + 2, Fa), (w + 4, T), (w, Fa), (x + 6, Fa), (x + 4, T)]


def pairUp(d, l):
    return [pairBlock(d, l[i], l[i + 1]) for i in range(0, len(l) - 1, 2)]


def apStarts(a, k):
    return [a + 8 * j for j in range(k // 2)]


def leftover(a, k):
    return [a + 4 * (k - 1)] if k % 2 == 1 else []


def domBottoms(a, d, k):
    return [a + 2 * d * i for i in range(k)]


def aPairs(s0, vb, k):
    return [(s0 + 2 * i, vb + 4 * (k - 1 - i)) for i in range(k)]


def sgn(s, e):
    return e if s else -e


def ssum(b):
    return sum(sgn(s, e) for e, s in b)


def wsum0(b):
    return sum(j * sgn(s, e) for j, (e, s) in enumerate(b))


def isBase(N, x):
    return x % 4 == 0 or (x % 4 == 2 and 2 * x <= N) or (x % 2 == 1 and 4 * x <= N)


class P:
    pass


def params(n, mods=frozenset(), p_over=None):
    N = 2 * n
    p = P()
    p.n, p.N = n, N
    p.sigma = 2 * ((N // 4 + 1) // 2) + 1
    p.tau = sub(2 * ((N // 2 + 1) // 2), 1)
    p.p = sqp(n) if p_over is None else p_over
    p.tl = log2(N)
    p.cols = [k for k in range(1, N // 4 + 1) if k % 2 == 1]

    def start(k):
        return 1 if k == 1 or (n % 4 == 1 and k == p.p) else 0

    def use(k):
        return sub(sub(height(N, k), start(k)), 1 if (k == 1 and n % 8 == 6) else 0)
    p.start, p.use = start, use
    us = [use(k) for k in p.cols]
    p.m = sum(1 for u in us if u % 4 in (1, 3))
    p.F = sum(1 for u in us if u % 4 == 1)
    p.H = sum(1 for u in us if u % 4 == 2)
    p.T3need = sum(1 for u in us if u % 4 == 3)
    return p


def layout(p, mods=frozenset(), h_flip=False, h_delta=0):
    n, N, sg, tau = p.n, p.N, p.sigma, p.tau
    m, F, H = p.m, p.F, p.H
    p.S = sub(tau, sg) // 2 + 1
    p.eps = 1 if n % 4 == 1 else 0
    p.iota = 1 if n % 8 == 2 else 0
    p.theta = 1 if n % 8 in (1, 2, 4, 7) else 0
    p.zv = 1 if n % 8 in (0, 3, 5) else 0
    eps, iota, theta, zv = p.eps, p.iota, p.theta, p.zv
    p.h = (p.S + m + iota) % 2
    if h_flip:
        p.h = 1 - p.h
    p.h += h_delta          # generalised slide (h): may be negative (D6 modification 'hk')
    h = p.h
    p.c = sub(p.S, m + eps + h + iota)
    c = p.c
    p.a = sub(sub(m, iota), c)
    a = p.a
    p.x0 = 2 * sg + 4 * a + 4 * eps
    p.bLow = sub(3 * sg + 2 * a, 2)
    p.cS0 = sg + 2 * a + 2 * eps
    p.cB0 = tau + 2 + 2 * h
    p.sF = sg + 2 * F
    p.vF = 2 * sg + 4 * sub(sub(a, F), 1)
    aRest = [tripleBlock(s, v) for s, v in aPairs(sg + 2 * F + 2, 2 * sg, sub(sub(a, F), 1))]
    cRun = [tripleBlock(p.cS0 + 2 * j, p.cB0 + 2 * j) for j in range(c)]
    oneTriple = tripleBlock(1, sub(2 * n, 2))
    p.r1Start = p.cS0 + 2 * c
    p.r1Len = c + 2 * h + 2 * iota
    p.domStart = p.bLow + 2 * sub(a, F)
    p.r4Start = 3 * sg + 4 * a + 2
    p.r4Len = sub(sub(2 * n + 1, 2 * theta), p.r4Start) // 2
    p.sq = p.p * p.p
    p.holeOff = sub(p.sq, p.r1Start) // 2
    if eps == 1:
        p.r1Pieces = [(p.r1Start, p.holeOff // 2),
                      (p.sq + 2 + 2 * (p.holeOff % 2), sub(sub(p.r1Len, 1), p.holeOff) // 2)]
    else:
        p.r1Pieces = [(p.r1Start, p.r1Len // 2)]
    p.holePairs = [sub(p.sq, 2)] if (eps == 1 and p.holeOff % 2 == 1) else []
    T3rest = aRest + cRun + ([oneTriple] if iota == 1 else [])
    # slide design's wStart / wLen inside z
    wStartS = p.x0 + 8 * H
    wLenS = sub(sub(c + h + iota, 2 * H), zv)
    p.z = 2 * n - 1 if theta == 1 else wStartS + 4 * wLenS
    p.e = sg + 2 * a
    pieces = []   # (cells, exps)
    if n % 8 == 6:
        pieces.append(([1], [2 ** p.tl]))
    elif n % 8 != 2:
        pieces.append(([1], [p.z]))
    if eps == 1:
        pieces.append(([p.sq, p.p], [p.e, 2 * p.e]))
    p.pieces = pieces
    p.M = 6 * n
    # ---------------- Free6
    p.r23Start = p.cB0 + 2 * c
    p.r23Len = sub(p.bLow, p.r23Start) // 2
    p.wLen = sub(c + h + iota, zv)
    p.q = sub(sub(p.x0, 1), p.r23Start) // 2
    p.oDom0 = sum(k for _, k in p.r1Pieces) + p.r23Len // 2 + 1 + p.r4Len // 2
    p.win = p.oDom0 % 2
    q = p.q
    p.windowBlock = winLA0(sub(p.x0, 1)) if q % 2 == 0 else winLA1(sub(p.x0, 3))
    if p.win == 1:
        if q % 2 == 0:
            p.r23Pieces = [(p.r23Start, q // 2), (p.x0 + 1, 1),
                           (p.x0 + 7, sub(sub(p.r23Len // 2, q // 2), 2))]
        else:
            p.r23Pieces = [(p.r23Start, (q + 1) // 2),
                           (p.x0 + 5, sub(sub(p.r23Len // 2, (q + 1) // 2), 1))]
        p.wPieces = [(p.x0 + 8, sub(p.wLen // 2, 1))]
    else:
        p.r23Pieces = [(p.r23Start, p.r23Len // 2)]
        p.wPieces = [(p.x0, p.wLen // 2)]
    p.Os = p.r1Pieces + p.r23Pieces + [(p.domStart, 1)] + [(p.r4Start, p.r4Len // 2)]
    p.Vs = p.wPieces
    p.apA = [x for r in p.Os for x in apStarts(*r)]
    p.left2 = [x for r in p.Os for x in leftover(*r)]
    p.pairs4 = [x for r in p.Vs for x in domBottoms(r[0], 4, r[1])] + p.holePairs
    p.recuts = sub(F + H, len(p.pairs4)) // 2
    p.d4 = p.pairs4[:F + H] + [y for x in p.apA[:p.recuts] for y in (x, x + 2)]
    p.fivePairs = p.d4[:F]
    p.sixPairs = p.d4[F:]
    p.sixBlocks = p.apA[p.recuts:][:H]
    p.bank = p.apA[p.recuts + H:]
    p.T6 = [freeSix(w, x) for w, x in zip(p.sixPairs, p.sixBlocks)]
    p.Qrest = ([p.windowBlock] if p.win == 1 else []) + pairUp(4, p.pairs4[F + H:]) + \
        pairUp(2, p.left2)
    p.Qa = [apBlock(x) for x in p.bank]
    p.Q = p.Qrest + p.Qa
    vb = 2 * sg + 4 * sub(a, F)
    p.T5 = [fiveBlock(s, v, x) for (s, v), x in zip(aPairs(sg, vb, len(p.fivePairs)), p.fivePairs)]
    core = T3rest + p.T5 + p.T6 + p.Qrest
    tb = tripleBlock(p.sF, p.vF)
    if (sum(wsum0(b) for b in core) + wsum0(tb)) % 2 == 0:
        p.switch = tb
    else:
        p.switch = tripleBlock_(p.sF, p.vF)
    p.T3 = [p.switch] + T3rest
    p.Fl = p.T3 + p.T5 + p.T6 + p.Qrest
    return p


def position6(p):
    """the nine fields of Position6, in the Lean order"""
    n = p.n
    return [
        ('c_pos', 1 <= p.c),
        ('F_lt_a', p.F + 1 <= p.a),
        ('r23', p.r23Start + 1 <= p.x0),
        ('room', p.x0 + 7 <= p.bLow),
        ('r4', p.r4Start <= sub(2 * n + 1, 2 * p.theta)),
        ('w', 2 * p.H + p.zv + 2 <= p.c + p.h + p.iota),
        ('sq', p.eps != 1 or p.r1Start <= p.sq),
        ('pairs', p.F + p.H <= len(p.pairs4) + 2 * len(p.apA)),
        ('blocks', p.recuts + p.H <= len(p.apA)),
    ]


def parity6(p):
    return [
        ('r1', p.r1Len % 2 == p.eps),
        ('r23p', p.r23Len % 2 == 0),
        ('r4p', p.r4Len % 2 == 0),
        ('wp', p.wLen % 2 == 0),
        ('quads', (p.oDom0 + p.wLen // 2 + len(p.holePairs) + p.F + p.H) % 2 == 0),
    ]


def countspec(p):
    n, F, H, m = p.n, p.F, p.H, p.m
    L = log2(2 * n)
    return (60 * F <= 2 * n + 60 * (L // 4) + 120 and 2 * n <= 60 * F + 60 * (L // 4) + 183) and \
        (120 * H <= 2 * n + 120 * (sub(L + 5, 6) // 4) + 240 and
         2 * n <= 120 * H + 120 * (sub(L + 5, 6) // 4) + 367) and \
        (15 * m <= 15 * F + 2 * n + 15 * ((L + 2) // 4) + 30 and
         2 * n + 15 * F <= 15 * m + 15 * ((L + 2) // 4) + 45)


def board(p):
    """uncovered cells, frame bases/exps"""
    N = p.N
    unc = []
    for k in p.cols:
        s, u, hgt = p.start(k), p.use(k), height(N, k)
        unc += [k * 2 ** j for j in range(s)]
        unc += [k * 2 ** (s + u + j) for j in range(sub(sub(hgt, s), u))]
    bases = [x for x in range(1, N + 1) if isBase(N, x)]
    exps = [x for x in range(1, N + 1) if not isBase(N, x)]
    return unc, bases, exps


def hypotheses(p):
    """the hypotheses of solution_of_inventory_unsorted, in N's Dump order, plus hg"""
    n, N = p.n, p.N
    unc, bases, exps = board(p)
    pc = [x for c_, _ in p.pieces for x in c_]
    pe = [x for _, e_ in p.pieces for x in e_]
    K = len(p.bank)
    absD = [abs(wsum0(b)) for b in p.Fl]
    out = [
        ('huse', all(3 <= p.use(k) and p.start(k) + p.use(k) <= height(N, k) for k in p.cols)),
        ('l3', all(len(b) == 3 for b in p.T3)),
        ('l5', all(len(b) == 5 for b in p.T5)),
        ('l6', all(len(b) == 6 for b in p.T6)),
        ('l4', all(len(b) == 4 for b in p.Q)),
        ('c3', len(p.T3) == p.T3need),
        ('c5', len(p.T5) == p.F),
        ('c6', len(p.T6) == p.H),
        ('hcount', len(bases) + len(pc) + len(pe) == 2 * len(unc) + len(exps)),
        ('hnum', sorted(pc + [e for b in p.T3 + p.T5 + p.T6 + p.Q for e, _ in b] + pe) ==
         sorted(unc + exps)),
        ('hexc', True),
        ('hF', all(ssum(b) == 0 for b in p.Fl)),
        ('hQ', True),
        ('hK', 2 <= K),
        ('hM', all(d <= p.M for d in absD)),
        ('hsmall', p.M <= 10 * K + sum(d for d in absD if d <= 10 * K)),
        ('hpar', sum(wsum0(b) for b in p.Fl) % 2 == 0),
    ]
    ds = sorted(absD, reverse=True)
    tail = sum(ds)
    hg = True
    for d in ds:
        tail -= d
        if d > 10 * K + tail:
            hg = False
            break
    out.append(('hg', hg))
    return out


def bankspec(p):
    K = len(p.bank)
    kappa = p.cB0 - p.cS0
    return 2 <= K and abs(kappa) <= 10 * K and p.M <= 10 * K + p.c * abs(kappa)


def evaluate(n):
    p = layout(params(n))
    hyp = hypotheses(p)
    works = all(v for k, v in hyp if k != 'hsmall')
    return p, dict(position=position6(p), parity=parity6(p), hyp=hyp, works=works,
                   count=countspec(p), bank=bankspec(p))


if __name__ == '__main__':
    import sys
    n = int(sys.argv[1])
    p, r = evaluate(n)
    print(n, 'works' if r['works'] else 'FAILS')
    for key in ('position', 'parity', 'hyp'):
        print(key, [k for k, v in r[key] if not v])
    print('count', r['count'], 'bank', r['bank'])
    for k in ('m', 'F', 'H', 'S', 'c', 'a', 'h', 'x0', 'bLow', 'r23Start', 'r23Len', 'wLen', 'q', 'win',
              'r1Start', 'r1Len', 'sq', 'holeOff', 'r4Start', 'r4Len', 'recuts'):
        print(k, getattr(p, k), end='; ')
    print()
    print('pairs4', len(p.pairs4), 'apA', len(p.apA), 'bank', len(p.bank))
