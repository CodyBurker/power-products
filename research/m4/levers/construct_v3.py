"""Construction M3, v3 (research/m4/levers/report.md): v2 (research/scratch/m3/proof/construct_m3_v2.py)
plus two levers, switchable by environment variables:
  M4_PATCH_SPLIT=1 (default): patch region 68 if E has no consecutive gap > 10, else 108 (lever c2);
  M4_QUADS=1 (default): zero-sum quads (lever b1): twinless gap squares of one gap family with
    q_a + q_b = q_c + q_d go to two same-type non-AB pairs, oriented (g, q_a), (g, q_b), (-g, -q_c),
    (-g, -q_d) (total defect 0); the twin pairs they free go to the absorber.
Everything else as v2: fixed core J = 4, filler for |X| <= 47 always, B >= Atop only (exact Atop).

Construction M3 (class-free exponent partition), research prototype.

Bases: unchanged from M2 (`m3_layout.layout`, a verbatim copy of M2's first part = Lean `layout`).

Exponents E (all of them lie in (A/6, hi], hi = N - j, and E contains every rough number of
(A/6, hi] and every integer of (A + 100, hi]):
  D. designed region R0 = (B, hi], |R0| = 0 mod 4, at the top of the top interval, from below:
     rung 0 (one block), rungs (Q_i, j_i) of the e1 ladder (2 j_i consecutive integers, a gap of
     Q_i - 2 j_i integers cut into filler blocks, 2 j_i consecutive integers; j_i squares (1, Q_i)),
     extra filler blocks, and the patch region P (PATCH = 72 integers, 104 if E has a gap > 10).
  1. E' = E cap [1, B]: sort, pair consecutive elements, group the pairs by gap g (1 <= g <= 10),
     join consecutive equal-gap pairs into squares (a, g, a' - a). Per gap value with an odd count,
     the last pair is a leftover pair.
  2. leftover pairs: odd g -> odd window (length 2g); even g -> sorted, consecutive couples ->
     double window (table in windows.py, length <= 12). Windows are placed from the bottom of P; the
     rest of P is cut into blocks.
Balance (Z):
  - X: one gadget per non-AB type with odd count, plus two gadgets of an odd-weight type if
    needed (as M2); each gets a filler block.
  - non-AB gadgets in same-type pairs get equal-shape square pairs (twins) with opposite
    orientation (exact cancellation).
  - every AB gadget (types (e1,e2), (d5,e1), (d7,e1)) is in the absorber W. Ladder squares (and
    rung 0) give their large coefficient to e1; their 1 to the other direction. Every other W
    square gives max(p, q) to e1 and min(p, q) (<= 10) to the other direction.
    The ladder is a complete multiset with sum S >= NEED = hi - ceil(A/6) >= every e1 coefficient,
    so e1 is complete (extension lemma); every other direction b has >= C1 ones from ladder
    squares and all its other coefficients are <= 10 < C1 + 1, so it is complete.
  - targets t = -(X defect) in basis coordinates; parity fixed by flipping <= 3 filler blocks on
    W (one per AB family) and the block of one odd-weight X gadget; signs by descending greedy.
Usage: python3 research/scratch/m3/construct_m3.py n [n2 step]
"""
import os
import sys
import time
from collections import defaultdict, Counter
from itertools import product
from math import ceil, gcd, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path[:0] = [HERE, os.path.join(ROOT, 'research/scratch/m3'), os.path.join(ROOT, 'research/scratch/m3/proof'),
               os.path.join(ROOT, 'scripts'), os.path.join(ROOT, 'research/scratch'), os.path.join(ROOT, 'research/scratch/m1')]
PATCH_SPLIT = os.environ.get('M4_PATCH_SPLIT', '1') == '1'
USE_QUADS = os.environ.get('M4_QUADS', '1') == '1'
from m3_layout import layout  # noqa: E402
import square_construct as sc  # noqa: E402
from windows import get_table  # noqa: E402
from verify import check  # noqa: E402

BASIS = {'e1': (1, 0, 0, 0), 'e2': (0, 1, 0, 0), 'd5': (-2, 0, 1, 0), 'd7': (0, 2, 0, -1)}
BNAMES = ['e1', 'e2', 'd5', 'd7']
FAM_OTHER = {'e1e2': 'e2', 'd5e1': 'd5', 'd7e1': 'd7'}
PATCH72 = 72        # worst case, all gaps <= 10: odd windows 18+14+10+6 + 2 double windows of 12
PATCH104 = 104      # worst case if E has one consecutive gap in 11..20 (rough swap cell k missing):
#                     odd windows 38+18+14+10 + 2 double windows of 12, or 18+14+10+6 + 24 + 12
C1 = 11             # ones per non-e1 direction (all other coefficients there are <= 10)
XMAX = 47           # |X| <= (#non-AB types = 45) + 2, rounded up; filler blocks reserved for X
NFLIP = 3


def as_basis(d):
    for k, b in BASIS.items():
        if d == b:
            return k, 1
        if d == tuple(-x for x in b):
            return k, -1
    return None


def to_basis(w):
    t5, t7 = w[2], -w[3]
    return {'e1': w[0] + 2 * t5, 'e2': w[1] - 2 * t7, 'd5': t5, 'd7': t7}


def vadd(a, b, m=1):
    return tuple(x + m * y for x, y in zip(a, b))


# ---------------------------------------------------------------- ladder
SMALL = [(2, 1), (4, 2), (12, 6)]      # contiguous full segments after rung 0: S = 1, 3, 11, 83


def ladder_plan(need, fill_need, j4, PATCH):
    """Designed region R0 for the e1 ladder (deterministic given j4):
    core = rung 0 (one block) + SMALL + rung (84, j4) (gap 84 - 2 j4 = filler) + extra filler
           + patch region;
    nest = rungs i = 1, 2, ... around the core: lower block of 2 j_i integers to the left of
           everything inside, upper block of 2 j_i to the right; Q_i = (inner length) + 2 j_i,
           j_i as large as Q_i <= S + 1 allows, the last one only as large as needed.
    Returns dict or None if infeasible."""
    S, clen = 1, 4
    small = list(SMALL) + [(84, j4)]
    for Q, j in small:
        assert Q <= S + 1 and (Q - 2 * j) % 4 == 0
        S += Q * j
        clen += Q + 2 * j
    inner_fill = sum(Q - 2 * j for Q, j in small)
    extra = max(0, -(-(fill_need - inner_fill) // 4) * 4)
    c = clen + extra + PATCH
    nest, inner = [], c
    while S < need:
        jmax = (S + 1 - inner) // 2
        if jmax < 1:
            return None
        jneed = -(-(need - S) // (inner + 2))           # enough if Q >= inner + 2
        j = jmax
        for jj in range(1, jmax + 1):                   # smallest j that reaches need
            if S + jj * (inner + 2 * jj) >= need:
                j = jj
                break
        Q = inner + 2 * j
        nest.append((Q, j))
        S += Q * j
        inner += 4 * j
        if len(nest) > 20:
            return None
    return dict(small=small, extra=extra, core=c, nest=nest, S=S, length=inner,
                nsq=1 + sum(j for _, j in small) + sum(j for _, j in nest), j4=j4)


def best_ladder(need, fill_need, PATCH=PATCH72):
    best = None
    for j4 in (4,):
        lp = ladder_plan(need, fill_need, j4, PATCH)
        if lp is None:
            continue
        key = (lp['length'], lp['nsq'])
        if best is None or key < best[0]:
            best = (key, lp)
    return best[1] if best else None


def construct(n, stats=None):
    Lay = layout(n)
    N, A, Atop, G, bs, E, hi = Lay['N'], Lay['A'], Lay['Atop'], Lay['G'], Lay['bs'], Lay['E'], Lay['hi']
    cL, cR = Lay['cL'], Lay['cR']
    st = stats if stats is not None else {}
    minE = min(E)
    st.update(A=A, N=N, I=hi - A, Atop=Atop, swap=Atop != A, minE_over_A6=round(minE / (A / 6), 4))
    assert 6 * minE >= A, "min E < A/6"
    # ---- gadget types and X (depend on the bases only)
    def dirs(t):
        return sc.sub(sc.vec(t[1]), sc.vec(t[0])), sc.sub(sc.vec(t[2]), sc.vec(t[0]))
    gt = [dirs(t) for t, k in bs]
    fam = {}
    for g, (u, v) in enumerate(gt):
        bu, bv = as_basis(u), as_basis(v)
        if bu and bv:
            fam[g] = ''.join(sorted((bu[0], bv[0])))
    bytype = defaultdict(list)
    for g in range(G):
        bytype[fam.get(g, gt[g])].append(g)
    nonab = [ty for ty in bytype if not isinstance(ty, str)]
    oddw = lambda ty: sum((a + b) % 2 for a, b in zip(*ty)) % 2
    X = []
    for ty in nonab:
        if len(bytype[ty]) % 2:
            X.append(bytype[ty].pop())
    if not any(oddw(gt[g]) for g in X):
        tstar = next(ty for ty in nonab if oddw(ty) and len(bytype[ty]) >= 2)
        X += [bytype[tstar].pop(), bytype[tstar].pop()]
    assert len(X) <= XMAX
    NEED = hi - (A + 5) // 6          # every coefficient q = y - x with A/6 < x < y <= hi
    fill_need = 4 * (XMAX + NFLIP)
    Es = sorted(E)
    maxgap = max(b - a for a, b in zip(Es, Es[1:]))
    assert maxgap <= 20, "consecutive gap of E > 20"
    PATCH = 68 if (PATCH_SPLIT and maxgap <= 10) else 108
    lp = best_ladder(NEED, fill_need, PATCH)
    if lp is None:
        raise RuntimeError("no ladder")
    D = lp['length']
    B = hi - D
    st.update(maxgapE=maxgap, PATCH=PATCH, NEED=NEED, small=lp['small'], nest=lp['nest'], Slad=lp['S'], R0=D, core=lp['core'],
              step1_room=B - Atop)
    if B < Atop:
        raise RuntimeError("designed region does not fit: R0=%d, hi-Atop=%d" % (D, hi - Atop))
    Eset = set(E)
    assert all(x in Eset for x in range(B + 1, hi + 1)), "designed region not inside E"
    squares = []       # (x, p, q, tag)
    # ---- D: designed region: lower nest blocks (outermost first), core, upper nest blocks
    nest = lp['nest']
    x = B + 1
    lows = {}
    for Q, j in reversed(nest):
        lows[Q] = x
        x += 2 * j
    for Q, j in nest:
        for i in range(j):
            squares.append((lows[Q] + 2 * i, 1, Q, 'lad'))
    x = B + 1 + sum(2 * j for _, j in nest)
    squares.append((x, 1, 2, 'lad0'))          # rung 0: one block, 1 -> e1
    x += 4
    filler = []
    for Q, j in lp['small']:
        for i in range(j):
            squares.append((x + 2 * i, 1, Q, 'lad'))
        for y in range(x + 2 * j, x + Q, 4):
            filler.append((y, 1, 2, 'fill'))
        x += Q + 2 * j
    for y in range(x, x + lp['extra'], 4):
        filler.append((y, 1, 2, 'fill'))
    x += lp['extra']
    P0 = x
    assert P0 + PATCH + sum(2 * j for _, j in nest) - 1 == hi
    # ---- 1: gap pairing of E' = E cap [1, B]
    Ep = sorted(e for e in E if e <= B)
    assert len(Ep) % 4 == 0
    pairs = defaultdict(list)
    for a, b in zip(Ep[0::2], Ep[1::2]):
        pairs[b - a].append(a)
    assert max(pairs) <= 20, "gap > 20"
    left = []
    gapsq = Counter()
    for g, xs in sorted(pairs.items()):
        if len(xs) % 2:
            left.append((xs.pop(), g))
        for a, b in zip(xs[0::2], xs[1::2]):
            squares.append((a, g, b - a, 'gap'))
            gapsq[g] += 1
    st.update(ngaps=len(pairs), gaps=dict(sorted((g, len(v)) for g, v in pairs.items())),
              leftover=sorted(g for _, g in left))
    # ---- 2: leftover pairs -> windows in the patch region
    W = get_table()
    oddl = [(a, g) for a, g in left if g % 2]
    evenl = sorted((a, g) for a, g in left if g % 2 == 0)
    assert len(oddl) % 2 == 0 and len(evenl) % 2 == 0
    x = P0
    for a, g in oddl:
        Lw, pp, sq = W[(g,)]
        (t, _), = pp
        squares.append((a, g, x + t - a, 'patch'))
        squares += [(x + s, p, q, 'win') for s, p, q in sq]
        x += Lw
    for (a1, g1), (a2, g2) in zip(evenl[0::2], evenl[1::2]):
        if g1 > g2:
            (a1, g1), (a2, g2) = (a2, g2), (a1, g1)
        Lw, pp, sq = W[(g1, g2)]
        (t1, _), (t2, _) = pp
        squares.append((a1, g1, x + t1 - a1, 'patch'))
        squares.append((a2, g2, x + t2 - a2, 'patch'))
        squares += [(x + s, p, q, 'win') for s, p, q in sq]
        x += Lw
    assert x <= P0 + PATCH and (P0 + PATCH - x) % 4 == 0
    for y in range(x, P0 + PATCH, 4):
        squares.append((y, 1, 2, 'pblk'))
    squares += filler
    allx = sorted(z for x_, p, q, _ in squares for z in (x_, x_ + p, x_ + q, x_ + p + q))
    assert allx == sorted(E), "not a partition of E"
    assert len(squares) == G
    st.update(patch_used=x - P0)

    gpairs = []
    gp_by_type = {}
    for ty in nonab:
        l = bytype[ty]
        gp_by_type[ty] = [(l[i], l[i + 1]) for i in range(0, len(l), 2)]
        gpairs += gp_by_type[ty]
    W_by = {k: list(bytype.get(k, [])) for k in FAM_OTHER}
    nAB = sum(len(v) for v in W_by.values())
    # reserved squares
    lad = [s for s in squares if s[3] in ('lad0', 'lad')]
    fil = [s for s in squares if s[3] == 'fill']
    Xb = [fil.pop() for _ in X]
    flipb = [fil.pop() for _ in range(NFLIP)]
    rest = fil + [s for s in squares if s[3] not in ('lad0', 'lad', 'fill')]
    byshape = defaultdict(list)
    for s in rest:
        byshape[(min(s[1], s[2]), max(s[1], s[2]))].append(s)
    twins, twinless = [], []
    for sh in sorted(byshape, key=lambda sh: -sh[1]):     # large q first to the non-AB pairs
        l = byshape[sh]
        if len(l) % 2:
            twinless.append(l.pop())
        twins += [(l[i], l[i + 1]) for i in range(0, len(l), 2)]
    # ---- lever b1: zero-sum quads among the twinless gap squares of each gap family
    quads = []
    tw_before = len(twinless)
    if USE_QUADS:
        famq = defaultdict(list)
        for s_ in twinless:
            if s_[3] == 'gap' and min(s_[1], s_[2]) <= 10:
                famq[min(s_[1], s_[2])].append(s_)
        cands = []
        for g_, lst in famq.items():
            alive = {max(s_[1], s_[2]): s_ for s_ in lst}
            assert len(alive) == len(lst)
            while True:
                qs = sorted(alive)
                sums, found = {}, None
                for i in range(len(qs)):
                    for j in range(i + 1, len(qs)):
                        t_ = qs[i] + qs[j]
                        if t_ in sums and len({*sums[t_], qs[i], qs[j]}) == 4:
                            found = (sums[t_], (qs[i], qs[j]))
                            break
                        sums.setdefault(t_, (qs[i], qs[j]))
                    if found:
                        break
                if not found:
                    break
                (a_, b_), (c_, d_) = found
                assert a_ + b_ == c_ + d_
                cands.append((alive.pop(a_), alive.pop(b_), alive.pop(c_), alive.pop(d_)))
        slots = []
        for ty in nonab:
            l = gp_by_type[ty]
            slots += [(l[i], l[i + 1]) for i in range(0, len(l) - 1, 2)]
        used = set()
        for qd, (pa, pb) in zip(cands, slots):
            quads.append((qd, pa, pb))
            used.update((pa, pb))
            for s_ in qd:
                twinless.remove(s_)
        gpairs = [pr for pr in gpairs if pr not in used]
    tw_by_gap = Counter(min(s[1], s[2]) for s in twinless)
    st.update(quads=len(quads), twinless_before_quads=tw_before)
    st.update(G=G, nonAB_pairs=len(gpairs), X=len(X), AB=nAB,
              AB_fam={k: len(v) for k, v in W_by.items()}, twinless=len(twinless),
              twinless_by_gap=dict(sorted(tw_by_gap.items())),
              tw_gap_maxq={g: max(max(s[1], s[2]) for s in twinless if s[3] == 'gap' and min(s[1], s[2]) == g)
                           for g in sorted({min(s[1], s[2]) for s in twinless if s[3] == 'gap'})},
              tw_gap_sumq={g: sum(max(s[1], s[2]) for s in twinless if s[3] == 'gap' and min(s[1], s[2]) == g)
                           for g in sorted({min(s[1], s[2]) for s in twinless if s[3] == 'gap'})},
              twinless_by_tag=dict(Counter(s[3] for s in twinless)), ladder_sq=len(lad),
              twin_pairs=len(twins), margin_twins=len(twins) - len(gpairs),
              margin_AB=nAB - len(twinless) - len(lad) - NFLIP)
    if len(twins) < len(gpairs):
        raise RuntimeError("not enough twin pairs: %d < %d" % (len(twins), len(gpairs)))
    PQ = {}
    for (sa, sb, sc_, sd), (g1, g2), (g3, g4) in quads:
        assert sa[1] == sb[1] == sc_[1] == sd[1] and sa[2] + sb[2] == sc_[2] + sd[2]
        assert gt[g1] == gt[g2] == gt[g3] == gt[g4]
        PQ[g1] = (sa, sa[1], sa[2])
        PQ[g2] = (sb, sb[1], sb[2])
        PQ[g3] = (sc_, -sc_[1], -sc_[2])
        PQ[g4] = (sd, -sd[1], -sd[2])
    for (g1, g2), (s1, s2) in zip(gpairs, twins):
        PQ[g1] = (s1, s1[1], s1[2])
        PQ[g2] = (s2, -s2[1], -s2[2])
    wsq = [s for pr in twins[len(gpairs):] for s in pr] + twinless
    # W assignment: ladder squares spread over the families (>= C1 per family), the rest anyhow
    plan = []    # [g, sq, coef to e1, coef to other]

    def put(g, sq, kind):
        p, q = sq[1], sq[2]
        lo_, hi_ = min(p, q), max(p, q)
        if kind == 'one_to_e1':
            plan.append([g, sq, 1, 2])
        else:
            plan.append([g, sq, hi_, lo_])
    gl = {k: list(v) for k, v in W_by.items()}
    fams = list(FAM_OTHER)
    lad0 = [s for s in lad if s[3] == 'lad0']
    ladr = [s for s in lad if s[3] == 'lad']
    for k in fams:
        assert len(gl[k]) >= C1 + 1, ("AB family too small", k)
    put(gl['e1e2'].pop(), lad0[0], 'one_to_e1')
    for i in range(C1):
        for k in fams:
            put(gl[k].pop(), ladr.pop(0), 'big_to_e1')
    flipidx = {}
    for k, s in zip(fams, flipb):
        flipidx[k] = len(plan)
        put(gl[k].pop(), s, 'big_to_e1')
    restg = gl['e1e2'] + gl['d5e1'] + gl['d7e1']
    restsq = ladr + wsq
    assert len(restg) == len(restsq), (len(restg), len(restsq))
    for g, s in zip(restg, restsq):
        put(g, s, 'big_to_e1')
    xflip = {g: False for g in X}

    def Xsum():
        r = (0, 0, 0, 0)
        for g in X:
            P, Q = (2, 1) if xflip[g] else (1, 2)
            u, v = gt[g]
            r = vadd(vadd(r, v, P), u, Q)
        return r

    def coefs():
        Cb = defaultdict(list)
        for i, (g, sq, ce1, co) in enumerate(plan):
            Cb['e1'].append((ce1, i, 'e1'))
            Cb[FAM_OTHER[fam[g]]].append((co, i, 'o'))
        return Cb
    star = next(g for g in X if oddw(gt[g]))
    done = False
    for fs, fw in product((False, True), product((False, True), repeat=3)):
        xflip[star] = fs
        for k, f in zip(fams, fw):
            if f:
                pl = plan[flipidx[k]]
                pl[2], pl[3] = pl[3], pl[2]
        tgt = to_basis(tuple(-z for z in Xsum()))
        Cb = coefs()
        if all((tgt[b] - sum(c for c, _, _ in Cb[b])) % 2 == 0 for b in BNAMES):
            done = True
            break
        for k, f in zip(fams, fw):
            if f:
                pl = plan[flipidx[k]]
                pl[2], pl[3] = pl[3], pl[2]
    if not done:
        raise RuntimeError("parity not fixable")
    sign = {}
    sums = {}
    for b in BNAMES:
        Lb = sorted(Cb[b], key=lambda z: z[0])
        acc = 0
        for c, _, _ in Lb:
            assert c <= acc + 1, ("not complete", b, c, acc)
            acc += c
        sums[b] = acc
        r = tgt[b]
        assert abs(r) <= acc
        for c, i, w_ in reversed(Lb):
            e = 1 if r > 0 else -1
            sign[(i, w_)] = e
            r -= e * c
        assert r == 0, ("target missed", b, r)
    st.update(targets={b: tgt[b] for b in BNAMES}, sums=sums,
              ones={b: sum(1 for c, _, _ in Cb[b] if c == 1) for b in BNAMES},
              maxcoef={b: max(c for c, _, _ in Cb[b]) for b in BNAMES})
    for i, (g, sq, ce1, co) in enumerate(plan):
        u, v = gt[g]
        bu, bv = as_basis(u), as_basis(v)
        # coefficient on u / v: the e1 slot goes to whichever of u, v is e1 (for e1e2: u = e1)
        if bu[0] == 'e1':
            cu, su_, cv, sv_ = ce1, sign[(i, 'e1')], co, sign[(i, 'o')]
        else:
            cv, sv_, cu, su_ = ce1, sign[(i, 'e1')], co, sign[(i, 'o')]
        PQ[g] = (sq, sv_ * cv * bv[1], su_ * cu * bu[1])
    for g, s in zip(X, Xb):
        PQ[g] = (s, (2 if xflip[g] else 1), (1 if xflip[g] else 2))
    tot = (0, 0, 0, 0)
    Lh, Rh = list(cL), list(cR)
    for g, (t, k) in enumerate(bs):
        sq, P, Q = PQ[g]
        u, v = gt[g]
        tot = vadd(vadd(tot, v, P), u, Q)
        x_, p, q = sq[:3]
        x0 = next(x0 for x0, PP, QQ in sc.orientations(x_, p, q) if PP == P and QQ == Q)
        for i in (0, 1):
            for j in (0, 1):
                (Lh if (i + j) % 2 == 0 else Rh).append((t[i + 2 * j] * k, x0 + i * P + j * Q))
    assert tot == (0, 0, 0, 0), tot
    return Lh, Rh


def run(n, verbose=True):
    t0 = time.time()
    st = {}
    try:
        L, R = construct(n, st)
        ok, why = check(n, L, R, 0)
    except (AssertionError, RuntimeError, StopIteration) as e:
        ok, why = False, repr(e)[:300]
        st["why"] = why
    if verbose:
        print(n, 'OK' if ok else 'FAIL', why if not ok else '', st, f"{time.time() - t0:.1f}s",
              flush=True)
    return ok, st


if __name__ == '__main__':
    a = int(sys.argv[1])
    b = int(sys.argv[2]) if len(sys.argv) > 2 else a
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    for n in range(a, b + 1, step):
        run(n)
