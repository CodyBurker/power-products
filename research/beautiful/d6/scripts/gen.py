"""Agent D6: the Free Sixes closure computed *generically* from the free set (maximal runs),
instead of from the run formulas of `Free6/Layout.lean`.  On the Lean rules it reproduces the
Lean lists (apA, left2, pairs4, window) exactly wherever Position6 holds (checked by
`python3 gen.py check LO HI`).  It then allows rule modifications (MODS) to be tested with the
same frame hypotheses (f6.hypotheses: those of the LEAN theorem solution_of_inventory_unsorted,
with hg).  Discovery tool, not a proof.

MODS
  sq23   n = 1 (mod 4) and p^2 < r1Start: flip slide (h) (R23 becomes the odd run; c + h is
         unchanged) and take for p the largest odd number with p^2 inside R23 and outside the
         window cells [x0 - 1, x0 + 5].
  sqfree n = 1 (mod 4): p = the largest odd number such that p^2 lies in a free O-run of the
         same parity class as required (R1 with the standard h, else R23 with h flipped);
         i.e. sq23 but also used when the standard square works (not needed; for comparison).
  center generalised slide (h) chosen so that the fold length a is the integer nearest n/12
         with the parity of the Lean a (a no longer depends on m; c = m - iota - a).
  hk     the fold run is too long (R4 < 0): generalised slide (h): h := h - 2k with the least
         k >= 0 that makes |R4| >= 0 (moves 2k triples from the fold run to the slide run;
         c + h, kappa = 4(c + h + iota) and all parities are unchanged; R1 shrinks by 2k).
"""
import sys, os
from math import isqrt
sys.path.insert(0, os.path.dirname(__file__))
import f6
from f6 import (sub, params, layout, freeSix, apBlock, pairUp, apStarts, leftover, domBottoms,
                aPairs, fiveBlock, tripleBlock, tripleBlock_, winLA0, winLA1, wsum0, isBase,
                position6, hypotheses)


class Fail(Exception):
    pass


def runs(xs, step):
    xs = sorted(xs)
    out = []
    for x in xs:
        if out and x == out[-1][0] + step * out[-1][1]:
            out[-1][1] += 1
        else:
            out.append([x, 1])
    return [tuple(r) for r in out]


def closure(p):
    """recompute Os, Vs, holePairs, window from the free set; then the Lean inventory rules"""
    n, N = p.n, p.N
    F, H = p.F, p.H
    # exponents used by the fixed families and the pieces
    used = set()
    T3rest = [b for b in p.T3[1:]]
    for b in T3rest + [tripleBlock(p.sF, p.vF)]:
        used.update(e for e, _ in b if not isBase(N, e))
    sg, a = p.sigma, p.a
    vb = 2 * sg + 4 * sub(a, F)
    for s, v in aPairs(sg, vb, F):
        used.update((s, v, s + v + 4))
    for cells, exps_ in p.pieces:
        used.update(x for x in exps_ if not isBase(N, x))
        used.update(c for c in cells if not isBase(N, c))
    exps = set(x for x in range(1, N + 1) if not isBase(N, x))
    if not used <= exps:
        raise Fail("a fixed exponent is not an exponent")
    free = exps - used
    fO = sorted(x for x in free if x % 2 == 1)
    fV = sorted(x for x in free if x % 2 == 0)
    holePairs = []
    if p.eps == 1:
        q = p.sq
        if q - 2 in free and q + 2 in free:
            below = [r for r in runs(fO, 2) if r[0] + 2 * (r[1] - 1) == q - 2][0]
            if below[1] % 2 == 1:
                holePairs = [q - 2]
                fO.remove(q - 2); fO.remove(q + 2)
    RO, RV = runs(fO, 2), runs(fV, 4)
    for r in RO + RV:
        if r[1] % 2:
            raise Fail(f"odd free run {r}")
    oDom0 = sum(r[1] // 2 for r in RO)
    win = oDom0 % 2
    window = None
    if win:
        if not RV or RV[0][0] != p.x0:
            raise Fail("window: W does not start at x0")
        x0 = p.x0
        r = [r for r in RO if r[0] <= x0 - 1 < r[0] + 2 * r[1]]
        if not r:
            raise Fail("window: x0 - 1 not free")
        off = (x0 - 1 - r[0][0]) // 2
        if off % 2 == 0:
            need = [x0 - 1, x0 + 1, x0 + 3, x0 + 5]
            take = [x0 - 1, x0 + 5]
            window = winLA0(x0 - 1)
        else:
            need = [x0 + 1, x0 + 3]
            take = [x0 + 1, x0 + 3]
            window = winLA1(x0 - 3)
        if any(x not in fO for x in need):
            raise Fail("window: partner not free")
        for x in take:
            fO.remove(x)
        fV.remove(x0); fV.remove(x0 + 4)
        RO, RV = runs(fO, 2), runs(fV, 4)
    Os = [(r[0], r[1] // 2) for r in RO]
    Vs = [(r[0], r[1] // 2) for r in RV]
    g = type('G', (), {})()
    g.Os, g.Vs, g.holePairs, g.win, g.windowBlock = Os, Vs, holePairs, win, window
    g.apA = [x for r in Os for x in apStarts(*r)]
    g.left2 = [x for r in Os for x in leftover(*r)]
    g.pairs4 = [x for r in Vs for x in domBottoms(r[0], 4, r[1])] + holePairs
    return g


def assemble(p, g):
    """the Lean inventory rules (Free6/Layout.lean) on the generic closure g; writes into p"""
    F, H = p.F, p.H
    p.apA, p.left2, p.pairs4, p.win = g.apA, g.left2, g.pairs4, g.win
    p.recuts = sub(F + H, len(p.pairs4)) // 2
    p.d4 = p.pairs4[:F + H] + [y for x in p.apA[:p.recuts] for y in (x, x + 2)]
    p.fivePairs = p.d4[:F]
    p.sixPairs = p.d4[F:]
    p.sixBlocks = p.apA[p.recuts:][:H]
    p.bank = p.apA[p.recuts + H:]
    p.T6 = [freeSix(w, x) for w, x in zip(p.sixPairs, p.sixBlocks)]
    p.Qrest = ([g.windowBlock] if g.win == 1 else []) + pairUp(4, p.pairs4[F + H:]) + \
        pairUp(2, p.left2)
    p.Qa = [apBlock(x) for x in p.bank]
    p.Q = p.Qrest + p.Qa
    sg = p.sigma
    vb = 2 * sg + 4 * sub(p.a, F)
    p.T5 = [fiveBlock(s, v, x) for (s, v), x in zip(aPairs(sg, vb, len(p.fivePairs)), p.fivePairs)]
    T3rest = p.T3[1:]
    core = T3rest + p.T5 + p.T6 + p.Qrest
    tb = tripleBlock(p.sF, p.vF)
    p.switch = tb if (sum(wsum0(b) for b in core) + wsum0(tb)) % 2 == 0 else tripleBlock_(p.sF, p.vF)
    p.T3 = [p.switch] + T3rest
    p.Fl = p.T3 + p.T5 + p.T6 + p.Qrest
    return p


def run(n, p_over=None, h_flip=False, h_delta=0):
    p = layout(params(n, p_over=p_over), h_flip=h_flip, h_delta=h_delta)
    g = closure(p)
    assemble(p, g)
    hyp = hypotheses(p)
    works = all(v for k, v in hyp if k != 'hsmall')
    return p, g, hyp, works


def r23_range(p):
    return p.r23Start, sub(p.bLow, 2)


def rule(n, mods=()):
    """Lean rules, with modifications; returns (works, how, failing hypotheses or error).
    Order: (1) the square (sq23), (2) the generalised slide (hk) on the resulting layout."""
    p0 = layout(params(n))
    sq_ok = p0.eps == 0 or p0.r1Start <= p0.sq
    how = 'std'
    p_over, h_flip = None, False
    if 'sq23' in mods and not sq_ok:
        N = 2 * n
        q = isqrt(N)
        q -= (q % 2 == 0)
        while q * q > N // 4:
            if 4 * q <= N:
                pt = layout(params(n, p_over=q), h_flip=True)
                lo, hi = r23_range(pt)
                if lo <= q * q <= hi and ('sqwin' in mods or not (pt.x0 - 1 <= q * q <= pt.x0 + 5)):
                    p_over, h_flip = q, True
                    break
            q -= 2
        if p_over is None:
            return False, 'sq23', 'no odd square in R23'
        how = f'sq23 p={p_over}'
    hd = 0
    if 'center' in mods:
        pt = layout(params(n, p_over=p_over), h_flip=h_flip)
        t = round(n / 12)
        if (t - pt.a) % 2:
            t += 1
        hd = t - pt.a
        if hd:
            how += f' center h{hd:+d}'
    if 'hk' in mods:
        pt = layout(params(n, p_over=p_over), h_flip=h_flip)
        s4 = 2 * n + 1 - 2 * pt.theta - pt.r4Start
        s23 = pt.x0 - pt.r23Start - 1
        if s4 < 0:
            hd = -2 * ((-s4 + 7) // 8)
        elif s23 < 0:
            hd = 2 * ((-s23 + 7) // 8)
        if hd:
            how += f' hk h{hd:+d}'
    try:
        p, g, hyp, works = run(n, p_over=p_over, h_flip=h_flip, h_delta=hd)
    except Fail as ex:
        return False, how, str(ex)
    return works, how, [k for k, v in hyp if not v]


if __name__ == '__main__':
    if sys.argv[1] == 'check':
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        bad = cnt = 0
        for n in range(lo, hi + 1):
            pl = layout(params(n))
            if not all(v for _, v in position6(pl)):
                continue
            cnt += 1
            try:
                p, g, hyp, works = run(n)
                same = (g.apA == pl.apA and g.left2 == pl.left2 and g.pairs4 == pl.pairs4 and
                        g.win == pl.win and (g.win == 0 or g.windowBlock == pl.windowBlock))
                lw = all(v for k, v in hypotheses(pl) if k != 'hsmall')
                if not same or works != lw:
                    bad += 1; print(n, 'MISMATCH', same, works, lw)
            except Fail as ex:
                bad += 1; print(n, 'FAIL', ex)
        print(f'generic closure vs Lean lists, n = {lo}..{hi} with Position6: {cnt} values, {bad} mismatches')
    else:
        lo, hi = int(sys.argv[1]), int(sys.argv[2])
        mods = tuple(sys.argv[3:])
        fails = []
        for n in range(lo, hi + 1):
            w, how, info = rule(n, mods)
            if not w:
                fails.append(n)
                print(n, n % 8, how, info, flush=True)
        print(f'rules {mods}: n = {lo}..{hi}: {hi - lo + 1 - len(fails)} work, {len(fails)} fail; last {fails[-1] if fails else None}')
