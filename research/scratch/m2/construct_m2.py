"""Construction M2 (M1 + difference-matched singletons), research prototype.
Construction M1 (large n), research prototype; see research/asymptotic_proof.md.

Designed so that every step is a local rule whose correctness needs only
"linear room versus polylogarithmic demand":
  (B) bases: the first G non-core gadgets by max cell; parity swap with a {1,2,3,6} or
      {4,5,8,10} gadget.
  (E) exponents:
      1. classes s >= 2: maximal runs of rough indices, cut into 96-chunks,
         squares {s r_i, s r_{i+1}, s r_{i+48}, s r_{i+49}}, shape (s g_i, 210 s); leftovers -> S;
      2. each e in S gets a near rough cell o(e) (7 <= |o - e| <= DMAX) and a partner pair
         (t, t + |o - e|) in the top interval I;
      3. rough class minus the o(e): rows mod 210 paired consecutively; pairs grouped by
         difference; leftover pairs get partner pairs in I; odd row tops (T) get triples in I;
      4. I minus the partner cells: Lemma H.
  (Z) balance: class squares of equal shape and blocks are paired and put on pairs of gadgets of
      equal type with opposite orientation (exact cancellation). The absorber W (gadgets of the
      all-basis types) takes every other square: row squares (>= ceil(N/210)+2 coefficients 210 per
      basis direction), partner/T/straddle squares, one class square per odd shape, and 220 blocks
      per AB type. X = one gadget per non-AB type of odd count (plus a parity gadget) gets a block.
      Signs on W: complete multisets per basis direction (Lemma C), parity fixed by <= 4 flips.
Usage: python3 research/scratch/m1/construct_m1.py n [n2 step]
"""
import sys
import time
from collections import defaultdict
from itertools import product
from math import gcd, ceil

sys.path[:0] = ['scripts', 'research/scratch', 'research/scratch/m1']
import explicit_construct as ec  # noqa: E402
import square_construct as sc  # noqa: E402
from holes_lemma import interval_with_holes  # noqa: E402
from verify import check  # noqa: E402

BASIS = {'e1': (1, 0, 0, 0), 'e2': (0, 1, 0, 0), 'd5': (-2, 0, 1, 0), 'd7': (0, 2, 0, -1)}
BNAMES = ['e1', 'e2', 'd5', 'd7']
import os
CHUNK, HALF, NBLK = 96, 48, int(os.environ.get("NBLK", "4"))


def smooth_part(x):
    s = 1
    for p in (2, 3, 5, 7):
        while x % p == 0:
            x //= p
            s *= p
    return s


def as_basis(d):
    for k, b in BASIS.items():
        if d == b:
            return k, 1
        if d == tuple(-x for x in b):
            return k, -1
    return None


def to_basis(w):
    """Coordinates of w in the basis (e1, e2, d5, d7) (unimodular)."""
    t5, t7 = w[2], -w[3]
    return {'e1': w[0] + 2 * t5, 'e2': w[1] - 2 * t7, 'd5': t5, 'd7': t7}


def vadd(a, b, m=1):
    return tuple(x + m * y for x, y in zip(a, b))


class Holes:
    """Holes in the top interval [lo, hi]: inside [lo+3, hi-3], pairwise >= 7 apart."""

    def __init__(self, lo, hi):
        self.lo, self.hi, self.h = lo, hi, set()

    def ok(self, x, extra=()):
        if not (self.lo + 3 <= x <= self.hi - 3):
            return False
        if any(abs(x - y) < 7 for y in extra):
            return False
        return all(y not in self.h for y in range(x - 6, x + 7))

    def pair(self, D):
        assert D >= 7
        t = self.lo + 3
        while t + D <= self.hi - 3:
            if self.ok(t) and self.ok(t + D, (t,)):
                self.h |= {t, t + D}
                return t
            t += 1
        raise RuntimeError("no partner pair in I")

    def triple(self, y):
        a = self.lo + 3
        while a <= self.hi:
            if self.ok(a):
                b = a + 7
                while b <= self.hi:
                    c = a + b - y
                    if c > self.hi - 3:
                        break
                    if self.ok(b, (a,)) and self.ok(c, (a, b)):
                        self.h |= {a, b, c}
                        return a, b
                    b += 1
            a += 1
        fr = [x for x in range(self.lo, self.hi + 1) if self.ok(x)]
        raise RuntimeError("no triple in I for y=%d lo=%d hi=%d holes=%d free=%d first=%s" % (y, self.lo, self.hi, len(self.h), len(fr), fr[:5]))


def construct(n, stats=None):
    N = 2 * n
    cL, cR, C, top, ncore = ec.core_pairs(n)
    G = (n - ncore) // 4
    first = {tuple(tl) for tl in ec.TILES[:len(C) // 4]}
    sc.TILING[0] = 'hybrid'
    every = sorted((tk for tk in sc.base_squares(N - len(top) - 1)
                    if not (tk[1] == 1 and tuple(tk[0]) in first)), key=lambda tk: tk[0][3] * tk[1])
    gmax = lambda g: g[0][3] * g[1]
    bs = every[:G]
    A = gmax(bs[-1])
    cells = {s * k for t, k in bs for s in t}
    oddt = lambda t: sum(x % 2 for x in t) % 2
    nodd = sum(1 for x in range(1, N + 1, 2) if x not in cells and x not in C and x not in top)
    Atop = A
    if nodd % 2:
        last = bs[-1]
        alt = next(g for g in every[G:] if tuple(g[0]) in ((1, 2, 3, 6), (4, 5, 8, 10))
                   and g[1] > 1 and oddt(g[0]) != oddt(last[0]))
        bs = bs[:-1] + [alt]
        Atop = gmax(alt)
        cells = {s * k for t, k in bs for s in t}
    E = set(range(1, N + 1)) - cells - C - top
    assert len(E) == 4 * G and len(cells) == 4 * G
    # ---------------- (E) ----------------
    rho = [k for k in range(1, N + 1) if gcd(k, 210) == 1]
    idx = {k: i for i, k in enumerate(rho)}
    lo, hi = Atop + 1, N - len(top)
    H = Holes(lo, hi)
    squares = []          # (x, p, q, category)
    S, R = [], set()
    classes = defaultdict(list)
    for x in E:
        if x > A:
            if x < Atop:
                S.append(x)
            continue
        s = smooth_part(x)
        if s == 1:
            R.add(x)
        else:
            classes[s].append(idx[x // s])
    lp = defaultdict(list)
    for s, ii in classes.items():
        ii.sort()
        runs, cur = [], [ii[0]]
        for i in ii[1:]:
            if i == cur[-1] + 1:
                cur.append(i)
            else:
                runs.append(cur)
                cur = [i]
        runs.append(cur)
        for run in runs:
            m = len(run) // CHUNK * CHUNK
            for c in range(0, m, CHUNK):
                b = run[c]
                for i in range(b, b + HALF, 2):
                    squares.append((s * rho[i], s * (rho[i + 1] - rho[i]), 210 * s, 'class'))
            rest = run[m:]
            for i in range(0, len(rest) - 1, 2):
                lp[s * (rho[rest[i + 1]] - rho[rest[i]])].append(s * rho[rest[i]])
            if len(rest) % 2:
                S.append(s * rho[rest[-1]])
    for d, xs in lp.items():     # leftover class pairs, grouped globally by difference
        xs.sort()
        if len(xs) % 2:
            y = xs.pop()
            S += [y, y + d]
        for a, b in zip(xs[0::2], xs[1::2]):
            squares.append((a, d, b - a, 'cls2'))
    DMAX = (hi - lo) // 8
    if stats is not None:
        stats.update(A=A, N=N, S=len(S), I=hi - lo + 1, R=len(R), classes=len(classes))
    sq0 = len(squares)
    for attempt in range(8):
        del squares[sq0:]
        used = set()
        pend = []
        Rset = set(R)
        DLIM = int(os.environ.get("DLIMF", "4")) * DMAX
        openp = {}          # difference -> unmatched pair (a) waiting for a twin
        nmatch = 0
        for e in sorted(S):
            cands = []
            for d in range(7, DLIM + 1):
                for o in (e + d, e - d):
                    if o in Rset and o not in used and A // 6 < o <= A:
                        cands.append((d, o))
                if len(cands) >= 12:
                    break
            assert cands, (e, 'no near rough')
            pick = next(((d, o) for d, o in cands if d in openp), cands[0])
            if pick[0] > DMAX and pick[0] not in openp:
                pick = next(((d, o) for d, o in cands if d <= DMAX), pick)
            d, o = pick
            used.add(o)
            a = min(e, o)
            if d in openp:
                b = openp.pop(d)
                x, y = min(a, b), max(a, b)
                squares.append((x, d, y - x, 'spair'))
                nmatch += 1
            else:
                openp[d] = a
        for d, a in openp.items():
            pend.append((a, d))
        if stats is not None:
            stats.update(smatch=nmatch, sopen=len(openp))
        rows = defaultdict(list)
        for x in sorted(R):
            if x not in used:
                rows[x % 210].append(x)
        T, bydiff = [], defaultdict(list)
        for r, xs in rows.items():
            for i in range(0, len(xs) - 1, 2):
                bydiff[xs[i + 1] - xs[i]].append(xs[i])
            if len(xs) % 2:
                T.append(xs[-1])
        nlp = 0
        for d, xs in bydiff.items():
            xs.sort()
            if len(xs) % 2:
                y = xs.pop()
                pend.append((y, d))
                nlp += 1
            for a, b in zip(xs[0::2], xs[1::2]):
                squares.append((a, d, b - a, 'row210' if d == 210 else 'row'))
        if stats is not None:
            stats.update(T=len(T), LP=nlp, holes=len(H.h), ndiff=len(bydiff))
        T.sort()
        if len(T) % 2:
            y = T.pop(0)          # the lowest odd row top keeps a triple
            a, b = H.triple(y)
            squares.append((y, a - y, b - y, 'T'))
        tp = defaultdict(list)
        h = len(T) // 2
        for y1, y2 in zip(T[:h], T[h:]):
            tp[y2 - y1].append(y1)
        for d, xs in tp.items():
            xs.sort()
            if len(xs) % 2:
                pend.append((xs.pop(), d))
            for a, b in zip(xs[0::2], xs[1::2]):
                squares.append((a, b - a, d, 'Tpair'))
        big = [(y, d) for y, d in pend if d > hi - lo - 20 or d < 7]
        if not big:
            break
        for y, d in big:
            for z in (y, y + d):
                R.discard(z)
                S.append(z)
    else:
        raise RuntimeError("big pending pairs persist")
    if stats is not None:
        stats.update(pendD=sorted(d for _, d in pend))
    for y, d in sorted(pend, key=lambda p: -p[1]):
        t = H.pair(d)
        squares.append((y, d, t - y, 'partner'))
    for x, p, q in interval_with_holes(lo, hi, H.h):
        squares.append((x, p, q, 'block' if (p, q) == (1, 2) else 'H'))
    allx = sorted(z for x, p, q, _ in squares for z in (x, x + p, x + q, x + p + q))
    assert allx == sorted(E), "not a partition of E"
    assert len(squares) == G
    # ---------------- (Z) ----------------
    def dirs(t):
        return sc.sub(sc.vec(t[1]), sc.vec(t[0])), sc.sub(sc.vec(t[2]), sc.vec(t[0]))  # u, v
    gt = [dirs(t) for t, k in bs]
    abname = {}
    for g, (u, v) in enumerate(gt):
        bu, bv = as_basis(u), as_basis(v)
        if bu and bv:
            abname[g] = ''.join(sorted((bu[0], bv[0])))
    bytype = defaultdict(list)
    for g in range(G):
        bytype[abname.get(g, gt[g])].append(g)
    X = []
    nonab = [ty for ty in bytype if not isinstance(ty, str)]
    oddw = lambda ty: sum((a + b) % 2 for a, b in zip(*ty)) % 2
    for ty in nonab:
        if len(bytype[ty]) % 2:
            X.append(bytype[ty].pop())
    if not any(oddw(gt[g]) for g in X):
        tstar = next(ty for ty in nonab if oddw(ty) and len(bytype[ty]) >= 2)
        X += [bytype[tstar].pop(), bytype[tstar].pop()]
    blocks = [s_ for s_ in squares if s_[3] == 'block']
    Wsq = [s_ for s_ in squares if s_[3] not in ('block', 'class')]
    byshape = defaultdict(list)
    for s_ in squares:
        if s_[3] == 'class':
            byshape[(min(s_[1], s_[2]), max(s_[1], s_[2]))].append(s_)
    for sh, l in byshape.items():
        if len(l) % 2:
            Wsq.append(l.pop())
    Xb = [blocks.pop() for _ in X]
    nWb = 3 * NBLK + (len(blocks) - 3 * NBLK) % 2
    Wb = [blocks.pop() for _ in range(nWb)]
    K210 = ceil(N / 210) + 2
    r210 = [s_ for s_ in Wsq if s_[3] == 'row210']
    other = [s_ for s_ in Wsq if s_[3] != 'row210']
    # W gadget counts per AB type
    cnt = {k: len(bytype.get(k, [])) for k in ('e1e2', 'd5e1', 'd7e1')}
    total = len(Wsq) + len(Wb)
    w = {}
    CH = int(os.environ.get("CH", "16"))
    for k in ('d5e1', 'd7e1'):
        w[k] = NBLK + K210 + CH + (NBLK + K210 + CH + cnt[k]) % 2
    w['e1e2'] = total - w['d5e1'] - w['d7e1']
    assert (w['e1e2'] - cnt['e1e2']) % 2 == 0, "parity of W count"
    for k in ('d5e1', 'd7e1'):
        while w['e1e2'] > cnt['e1e2'] and w[k] + 2 <= cnt[k]:
            w['e1e2'] -= 2
            w[k] += 2
    for k in w:
        assert NBLK <= w[k] <= cnt[k], ("W too large", k, w[k], cnt[k], stats)
    Wg = {k: [bytype[k].pop() for _ in range(w[k])] for k in w}
    # coefficient plan: assign (gadget, square, coefficient on u, coefficient on v)
    plan = []   # (g, square, cu, cv)

    def put(g, sq, want_dir=None, want_coef=None):
        u, v = gt[g]
        p, q = sq[1], sq[2]
        cu, cv = p, q
        if want_dir is not None:
            bu = as_basis(u)[0]
            if (bu == want_dir) != (cu == want_coef):
                cu, cv = q, p
        plan.append([g, sq, cu, cv])
    gl = {k: list(Wg[k]) for k in Wg}
    for k in ('e1e2', 'd5e1', 'd7e1'):
        for i in range(NBLK):
            put(gl[k].pop(), Wb.pop(), as_basis(gt[gl[k][-1]][0])[0], 1 + i % 2)
    # dyadic chains: medium squares whose small coefficient goes to the given direction,
    # each small coefficient <= (sum so far) + 1, until the sum reaches 210
    def dsum(d):
        tot = 0
        for g, sq, cu, cv in plan:
            u, v = gt[g]
            if as_basis(u)[0] == d:
                tot += cu
            if as_basis(v)[0] == d:
                tot += cv
        return tot
    chain = {}
    for k, d in (('d7e1', 'd7'), ('d5e1', 'd5'), ('e1e2', 'e2'), ('e1e2', 'e1')):
        acc = dsum(d)
        chain[d] = 0
        while acc < 209:
            best = None
            for j, sq in enumerate(other):
                m = min(sq[1], sq[2])
                if m <= acc + 1 and (best is None or m > min(other[best][1], other[best][2])):
                    best = j
            assert best is not None, ("no chain square", d, acc)
            sq = other.pop(best)
            m = min(sq[1], sq[2])
            put(gl[k].pop(), sq, d, m)
            acc += m
            chain[d] += 1
    for k, d in (('d5e1', 'd5'), ('d7e1', 'd7'), ('e1e2', 'e2'), ('e1e2', 'e1')):
        for _ in range(K210):
            put(gl[k].pop(), r210.pop(), d, 210)
    rest = r210 + other + Wb
    restg = gl['e1e2'] + gl['d5e1'] + gl['d7e1']
    assert len(rest) == len(restg)
    for g, sq in zip(restg, rest):
        put(g, sq)
    # non-W: exact cancellation
    sqpairs = [(l[i], l[i + 1]) for l in byshape.values() for i in range(0, len(l), 2)]
    assert len(blocks) % 2 == 0
    sqpairs += [(blocks[i], blocks[i + 1]) for i in range(0, len(blocks), 2)]
    gpairs = []
    for ty, l in bytype.items():
        assert len(l) % 2 == 0, ty
        gpairs += [(l[i], l[i + 1]) for i in range(0, len(l), 2)]
    assert len(gpairs) == len(sqpairs)
    PQ = {}     # g -> (square, P, Q): contribution P*v + Q*u
    for (g1, g2), (s1, s2) in zip(gpairs, sqpairs):
        PQ[g1] = (s1, s1[1], s1[2])
        PQ[g2] = (s2, -s2[1], -s2[2])
    # X: blocks, contribution P*v + Q*u with (P, Q) = (1, 2) or (2, 1)
    xflip = {g: False for g in X}

    def Xsum():
        r = (0, 0, 0, 0)
        for g in X:
            P, Q = (2, 1) if xflip[g] else (1, 2)
            u, v = gt[g]
            r = vadd(vadd(r, v, P), u, Q)
        return r
    # W multisets per basis direction: entries (plan index, 'u'/'v')
    def coefs():
        Cb = defaultdict(list)
        for i, (g, sq, cu, cv) in enumerate(plan):
            u, v = gt[g]
            Cb[as_basis(u)[0]].append((cu, i, 'u'))
            Cb[as_basis(v)[0]].append((cv, i, 'v'))
        return Cb
    star = next(g for g in X if oddw(gt[g]))
    flipW = {k: next(i for i, pl in enumerate(plan) if pl[1][3] == 'block' and abname[pl[0]] == k)
             for k in ('e1e2', 'd5e1', 'd7e1')}
    for fs, fw in product((False, True), product((False, True), repeat=3)):
        xflip[star] = fs
        for (k, i), f in zip(flipW.items(), fw):
            pl = plan[i]
            if f:
                pl[2], pl[3] = pl[3], pl[2]
        tgt = to_basis(tuple(-x for x in Xsum()))
        Cb = coefs()
        if all((tgt[b] - sum(c for c, _, _ in Cb[b])) % 2 == 0 for b in BNAMES):
            break
        for (k, i), f in zip(flipW.items(), fw):
            pl = plan[i]
            if f:
                pl[2], pl[3] = pl[3], pl[2]
    else:
        raise RuntimeError("parity not fixable")
    # signs per direction: descending greedy (exact for complete multisets)
    sign = {}
    for b in BNAMES:
        L = sorted(Cb[b], key=lambda z: z[0])
        acc = 0
        for c, _, _ in L:
            assert c <= acc + 1, ("not complete", b, c, acc)
            acc += c
        r = tgt[b]
        for c, i, w_ in reversed(L):
            e = 1 if r > 0 else -1
            sign[(i, w_)] = e
            r -= e * c
        assert r == 0, ("target missed", b, r)
    for i, (g, sq, cu, cv) in enumerate(plan):
        u, v = gt[g]
        su, sv_ = as_basis(u)[1], as_basis(v)[1]
        PQ[g] = (sq, sign[(i, 'v')] * cv * sv_, sign[(i, 'u')] * cu * su)
    for g in X:
        PQ[g] = (Xb[X.index(g)], (2 if xflip[g] else 1), (1 if xflip[g] else 2))
    tot = (0, 0, 0, 0)
    L, Rr = list(cL), list(cR)
    for g, (t, k) in enumerate(bs):
        sq, P, Q = PQ[g]
        u, v = gt[g]
        tot = vadd(vadd(tot, v, P), u, Q)
        x, p, q = sq[:3]
        x0 = next(x0 for x0, PP, QQ in sc.orientations(x, p, q) if PP == P and QQ == Q)
        for i in (0, 1):
            for j in (0, 1):
                (L if (i + j) % 2 == 0 else Rr).append((t[i + 2 * j] * k, x0 + i * P + j * Q))
    assert tot == (0, 0, 0, 0), tot
    if stats is not None:
        stats.update(A=A, swap=Atop != A, S=len(S), T=len(T), LP=nlp, holes=len(H.h),
                     classes=len(classes), Wsq=len(Wsq), X=len(X), I=hi - lo + 1, w=w, cnt=cnt,
                     shapes=len(byshape), DMAX=DMAX)
    return L, Rr


if __name__ == '__main__':
    a = int(sys.argv[1])
    b = int(sys.argv[2]) if len(sys.argv) > 2 else a
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    for n in range(a, b + 1, step):
        t0 = time.time()
        st = {}
        try:
            L, R = construct(n, st)
            ok, why = check(n, L, R, 0)
        except (AssertionError, RuntimeError, StopIteration) as e:
            ok, why = False, repr(e)[:300]
        print(n, 'OK' if ok else 'FAIL', why if not ok else '', st, f"{time.time() - t0:.1f}s", flush=True)
