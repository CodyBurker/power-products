"""Transcription of A's Lean draft origin/exp/binary-final:research/binary_final/DesignL.lean
(8753637) and of PartitionOK (PartitionPart.lean, interface v4: bank2 = 2 in sizes OR count(1) >= 3),
with L2's ruleL (origin/exp/binary-residues:research/binary_residues/Demand.lean).

Nat subtraction is truncated exactly as in Lean (function `sub`).  Evaluates every PartitionOK field
on `designL n` and compares the pieces with my independent builder design_l.py (VERSION 4).

usage: designL_lean.py --sample | designL_lean.py n [n ...]
"""
import sys
import time
from math import isqrt
from collections import Counter
import lean_defs_v3 as LD
import design_l as DL


def sub(a, b):
    return a - b if a >= b else 0


# ---- group shapes (side True = lhs)
def tri(s, v): return [(s, False), (s + v, True), (v, False)]
def five(x, s, v): return [(x + 2, False), (x, True), (s, False), (s + v + 2, True), (v, False)]
def ctr(s, v, b): return [(s, False), (v, True), (b, False)]
def ctrSw(s, v, b): return [(v, True), (b, False), (s, False)]
def six(y): return [(y + 2, False), (y, True), (y + 4, True), (y + 6, False), (y + 1, False), (y + 5, True)]
def quad(x, d): return [(x, False), (x + d, True), (x + 2 * d, True), (x + 3 * d, False)]
def loose(A, B, d): return [(A + d, True), (A, False), (B + d, False), (B, True)]


def sig(n): return 2 * n // 4 + 1 + (2 * n // 4) % 2
def tau(n): return sub(n, 1) + n % 2


def pD(n):
    s = isqrt(87 * (2 * n) // 128)
    return s if s % 2 == 1 else sub(s, 1)


def gad(n): return 1 if n % 4 == 1 else 0
def leff(n, k): return sub(LD.colLen(n, k), 1 if (n % 4 == 1 and k == pD(n)) else 0)


class D:
    """all parameters of DesignL.lean for one n (memoised)"""

    def __init__(self, n):
        self.n = n
        self.keys = LD.colKeys(n)
        self.leff = {k: leff(n, k) for k in self.keys}
        self.m = sum(1 for k in self.keys if self.leff[k] % 2 == 1)
        self.F = sum(1 for k in self.keys if self.leff[k] % 4 == 1)
        self.H = sum(1 for k in self.keys if self.leff[k] % 4 == 2)
        self.c = 2 * n // 32
        self.a = sub(self.m, self.c)
        self.sig, self.tau, self.p, self.gad = sig(n), tau(n), pD(n), gad(n)
        self.x0 = 2 * self.sig + 4 * self.a + 4 * self.gad
        self.xi = self.tau + 2 * self.c + 2
        self.x1 = self.x0 + 8 * self.H
        self.hole = sub(sub(3 * self.sig + 4 * self.a, 2 * self.F), 2)
        self.e = self.sig + 2 * self.a

    def triples(self):
        return [tri(self.sig + 2 * (self.F + t), 2 * self.sig + 4 * sub(sub(self.a, 1), self.F + t))
                for t in range(sub(self.a, self.F))]

    def fives(self):
        return [five(self.xi + 4 * i, self.sig + 2 * i, 2 * self.sig + 4 * sub(sub(self.a, 1), i))
                for i in range(self.F)]

    def cB(self, j): return self.tau + 2 + 2 * j
    def cV(self, j): return sub(2 * self.tau, 4 * sub(sub(self.c, 1), j))
    def cS(self, j): return sub(self.cV(j), self.cB(j))

    def ctrs(self, sw):
        return [ctrSw(self.cS(j), self.cV(j), self.cB(j)) if (sw and j == 0)
                else ctr(self.cS(j), self.cV(j), self.cB(j)) for j in range(self.c)]

    def sixes(self):
        return [six(sub(self.x0, 1) + 8 * j) for j in range(self.H)]

    def coins(self):
        x1 = self.x1
        return [loose(x1, x1 + 3, 1), loose(x1 + 9, x1 + 15, 2), loose(sub(x1, 1), x1 + 7, 6)]

    def runs(self):
        n, s, t, a, c, x1, x0, p = self.n, self.sig, self.tau, self.a, self.c, self.x1, self.x0, self.p
        r = [(s + 2 * a + 2 * self.gad, sub(t, 4 * c), 2), (sub(t, 2 * c) + 2, t, 2),
             (3 * s + 4 * a, sub(2 * n, 1), 2), (x1 + 8, sub(2 * t, 4 * c), 4),
             (x1 + 19, sub(3 * s + 2 * a, 4), 2)]
        if n % 4 == 1:
            r += [(self.xi + 4 * self.F, sub(p * p, 2), 2), (p * p + 2, sub(x0, 3), 2)]
        else:
            r += [(self.xi + 4 * self.F, sub(x0, 3), 2)]
        return r


def runCount(r): return sub(r[1], r[0]) // r[2] + 1
def runQuads(r): return [quad(r[0] + 4 * r[2] * t, r[2]) for t in range(runCount(r) // 4)]
def runRest(r): return r[0] + 4 * r[2] * (runCount(r) // 4)
def runSpare(r): return [runRest(r)] if 2 <= runCount(r) % 4 else []


def runJunk(r):
    if runCount(r) % 4 == 1:
        return [runRest(r)]
    if runCount(r) % 4 == 3:
        return [runRest(r) + 2 * r[2]]
    return []


def pairUp(d, l):
    gs, junk = [], []
    i = 0
    while len(l) - i >= 2:
        gs.append(loose(l[i], l[i + 1], d))
        i += 2
    if len(l) - i == 1:
        junk = [l[i], l[i] + d]
    return gs, junk


def demandOf(L):
    if L % 4 == 1:
        return [5] + [4] * (sub(L, 5) // 4)
    if L % 4 == 2:
        return [6] + [4] * (sub(L, 6) // 4)
    if L % 4 == 3:
        return [3] + [4] * (sub(L, 3) // 4)
    return [4] * (L // 4)


def ruleL(L):          # L2's Demand.lean
    if L % 4 == 0:
        return [4] * (L // 4)
    if L % 4 == 1:
        return [5] + [4] * (sub(L, 5) // 4)
    if L % 4 == 2:
        return [6] + [4] * (sub(L, 6) // 4)
    return [3] + [4] * (sub(L, 3) // 4)


def designL0(d, sw):
    n = d.n
    runs = d.runs()
    sp2 = [x for r in runs if r[2] == 2 for x in runSpare(r)]
    sp4 = [x for r in runs if r[2] == 4 for x in runSpare(r)]
    l2, j2 = pairUp(2, sp2)
    l4, j4 = pairUp(4, sp4)
    looses = l2 + l4
    quads = [g for r in runs for g in runQuads(r)]
    allq = d.coins() + looses + quads
    junkRaw = ([1] if n % 4 == 2 else []) + [d.hole] + [x for r in runs for x in runJunk(r)] + j2 + j4
    qNeed = sum(sum(1 for z in demandOf(d.leff[k]) if z == 4) for k in d.keys)
    atoms = d.fives() + d.sixes() + d.ctrs(sw) + d.triples()
    junk1 = sorted(junkRaw) + [e for g in allq[qNeed:] for e, _ in g]
    P = dict(groups=atoms + allq[:qNeed], demand={k: demandOf(d.leff[k]) for k in d.keys},
             junk=junk1, j=d.p, e=d.e)
    raw = dict(atoms=atoms, coins=d.coins(), blocks=quads, looses=looses, junkRaw=junkRaw, qNeed=qNeed,
               nallq=len(allq))
    return P, raw


def partSizes(n, P):
    return [abs(LD.gDefect(g)) for g in P['groups']] + LD.junkSizes(LD.start1(n), P['junk'])


def designL(n):
    d = D(n)
    P0, _ = designL0(d, False)
    needSw = sum(partSizes(n, P0)) % 2 == 1
    P, raw = designL0(d, needSw)
    return d, P, raw, needSw


def partitionOK_fields(n, P, m, levels):
    res = {}
    keys = LD.colKeys(n)
    frame = dict(groups={}, junk=P['junk'], j=P['j'], e=P['e'])
    bad = [k for k in keys if LD.colStart(n, frame, k) + sum(P['demand'][k]) != LD.colLen(n, k)]
    res['len'] = (not bad and LD.start1(n) + len(P['junk']) == LD.colLen(n, 1),
                  (bad[:5], LD.start1(n), len(P['junk']), LD.colLen(n, 1)))
    a = Counter(len(g) for g in P['groups'])
    b = Counter(z for k in keys for z in P['demand'][k])
    res['sizesMatch'] = (a == b, (dict(a), dict(b)))
    if n % 4 == 1:
        j = P['j']
        res['ghost'] = (j in keys and 2 * n < 4 * (j * j) and j * j <= 2 * n, j)
    else:
        res['ghost'] = (True, 'vacuous')
    badz = [g for g in P['groups'] if not LD.ZeroSum(g)]
    res['zero'] = (not badz, badz[:2])
    exps = [e for g in P['groups'] for e, _ in g] + list(P['junk']) + ([P['e'], 2 * P['e']] if n % 4 == 1 else [])
    ca, cb = Counter(exps), Counter(LD.expList(n, P['j']))
    res['cover'] = (ca == cb, dict(extra=sorted((ca - cb).elements())[:8], missing=sorted((cb - ca).elements())[:8]))
    sizes = partSizes(n, P)
    c = Counter(sizes)
    res['bank1'] = (1 in c, c[1])
    res['bank2'] = (2 in c or c[1] >= 3, (c[2], c[1]))
    res['bank4'] = (m <= c[4], c[4])
    ws = [w for _, w in levels]
    res['lvDistinct'] = (len(set(ws)) == len(ws), ws)
    badl = [(cc, w, c[w]) for cc, w in levels if cc > c[w]]
    res['bankLv'] = (not badl, badl)
    res['chain'] = (LD.LevelChain(4 * m + 4, levels), (4 * m + 4, levels))
    mx = max(sizes)
    res['maxBound'] = (mx <= 4 * m + 4 + LD.levelTotal(levels), (mx, 4 * m + 4 + LD.levelTotal(levels)))
    res['parity'] = (sum(sizes) % 2 == 0, sum(sizes) % 2)
    return res, sizes


def canon(g):
    return (frozenset(e for e, b in g if b), frozenset(e for e, b in g if not b))


def canon_unsided(g):
    a, b = canon(g)
    return frozenset((a, b))


def compare_with_referee(n, d, raw):
    """piece sets of A's Lean definitions vs my builder (sides ignored: a group and its flip agree)"""
    DL.VERSION = 4
    try:
        Lay, info, ctriples = DL.build(n)
    except DL.Fail as ex:
        return f"referee builder failed: {ex}"
    mine = Counter()
    for k, gs in Lay['groups'].items():
        for g in gs:
            mine[canon_unsided(g)] += 1
    theirs_atoms = Counter(canon_unsided(g) for g in raw['atoms'])
    theirs_cb = Counter(canon_unsided(g) for g in raw['coins'] + raw['blocks'])
    diffs = []
    miss_atoms = theirs_atoms - mine
    if miss_atoms:
        diffs.append(f"{sum(miss_atoms.values())} Lean atoms not among my column groups")
    mine_all = set(mine)
    # my surplus quads sit in my junk; compare element sets instead for 4-groups
    my_junk = Counter(Lay['junk'])
    their_rest = Counter(e for g in raw['looses'] for e, _ in g) + Counter(raw['junkRaw'])
    their_cb_elems = Counter(e for g in raw['coins'] + raw['blocks'] for e, _ in g)
    my_q_elems = Counter(e for gs in Lay['groups'].values() for g in gs if len(g) == 4 for e, _ in g) + my_junk
    if my_q_elems != their_cb_elems + their_rest:
        diffs.append("4-group + junk element multisets differ")
    cb_not_mine = [g for g in theirs_cb if g not in mine_all and not all(my_junk[e] for part in g for e in part)]
    if cb_not_mine:
        diffs.append(f"{len(cb_not_mine)} Lean coins/block quads are neither my groups nor inside my junk")
    params = dict(m=d.m, F=d.F, H=d.H, c=d.c, a=d.a, x0=d.x0, p=d.p if n % 4 == 1 else 0,
                  e=d.e if n % 4 == 1 else 0, sigma=d.sig, tau=d.tau)
    pdiff = {k: (v, info[k]) for k, v in params.items() if info[k] != v}
    if pdiff:
        diffs.append(f"parameters differ {pdiff}")
    return diffs or "same pieces"


def run(n):
    d, P, raw, needSw = designL(n)
    sizes = partSizes(n, P)
    cnt = Counter(sizes)
    m4 = cnt[4]
    c4 = 4 * d.c
    levels = [(cnt[w], w) for w in (8, 16, c4) if cnt[w] > 0]
    res, sizes = partitionOK_fields(n, P, m4, levels)
    failed = {f: dd for f, (ok, dd) in res.items() if not ok}
    rule_ok = all(demandOf(L) == ruleL(L) for L in range(0, 200))
    return dict(n=n, r=n % 4, failed=failed, ones=cnt[1], twos=cnt[2], m4=m4, levels=levels,
                total_over_max=round((4 * m4 + 4 + LD.levelTotal(levels)) / max(sizes), 2),
                needSw=needSw, qNeed=raw['qNeed'], surplus=raw['nallq'] - raw['qNeed'],
                junkRaw=len(raw['junkRaw']), demandOf_eq_ruleL=rule_ok,
                vs_referee=compare_with_referee(n, d, raw))


if __name__ == "__main__":
    t0 = time.time()
    if sys.argv[1] == '--sample':
        DL.VERSION = 4
        ns = DL.SAMPLE + DL.gadget_boundaries()
    else:
        ns = [int(x) for x in sys.argv[1:]]
    for n in ns:
        print(run(n), f"[{time.time() - t0:.0f}s]", flush=True)
