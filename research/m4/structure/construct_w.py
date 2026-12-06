"""Design W0 ("natural absorber"): M3 bases, gap squares, NO designed region (no ladder,
no filler, no patch).  Untrusted discovery aid; every output is checked by scripts/verify.py.

  1. layout(n) (Lean `layout`); E paired consecutively, odd gap groups fixed by local
     re-pairing (construct_nt.pair_E); consecutive equal-gap pairs joined into squares.
  2. Gadgets by exact type; one per odd type = X (gets the smallest squares).
  3. Non-AB gadget pairs get exact twins (equal shape, opposite orientation: zero defect),
     largest q first (as M3).
  4. Every AB gadget gets one remaining square: coefficient max(p, q) to the e1 slot and min to
     the other slot (M3's rule), except K1 blocks that give 1 to e1.  The absorber multiset is the
     *natural* one: no ladder.  Completeness + parity + sum >= |target| are checked per direction.
Usage: python3 construct_w.py n [n2 [step]]
"""
import os
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import construct_nt as nt  # noqa: E402  (sets cwd = repo root and sys.path)
from construct_nt import as_basis, to_basis, sc, check, vadd, gadget_types, fam, BN  # noqa: E402

K1 = 6


def make_squares(E):
    pairs, fixes = nt.pair_E(E)
    groups = defaultdict(list)
    for a, b in pairs:
        groups[b - a].append(a)
    squares = []
    for g, xs in groups.items():
        xs.sort()
        for a1, a2 in zip(xs[0::2], xs[1::2]):
            d = a2 - a1
            squares.append((a1, g, d) if d > g else (a1, d, g))
    return squares, fixes


def construct(n, st, Lay=None):
    Lay = Lay or nt.layout(n)
    last = None
    for k1 in (6, 12, 24, 48, 10**6):
        try:
            return construct_k(n, st, Lay, k1)
        except RuntimeError as e:
            last = e
            if 'not complete' not in str(e):
                raise
    raise last


def construct_k(n, st, Lay, K1):
    A, G, bs, E, hi = Lay['A'], Lay['G'], Lay['bs'], Lay['E'], Lay['hi']
    st.update(A=A, hi_A=hi - A, G=G)
    squares, fixes = make_squares(E)
    assert len(squares) == G
    gt = gadget_types(bs)
    bytype = defaultdict(list)
    for i, t in enumerate(gt):
        bytype[t].append(i)
    X = [l.pop() for l in bytype.values() if len(l) % 2]
    gp_non, ab = [], []
    for t, l in bytype.items():
        if fam(*t):
            ab += l
        else:
            gp_non += [(l[i], l[i + 1]) for i in range(0, len(l), 2)]
    # X: smallest squares
    squares.sort(key=lambda s: (s[2], s[1]))
    xsq, rest = squares[:len(X)], squares[len(X):]
    byshape = defaultdict(list)
    for s in rest:
        byshape[(s[1], s[2])].append(s)
    twins, singles = [], []
    for sh in sorted(byshape, key=lambda sh: -sh[1]):
        l = byshape[sh]
        if len(l) % 2:
            singles.append(l.pop())
        twins += [(l[i], l[i + 1]) for i in range(0, len(l), 2)]
    st.update(X=len(X), nonAB_pairs=len(gp_non), AB=len(ab), twins=len(twins), singles=len(singles), fixes=fixes)
    if len(twins) < len(gp_non):
        raise RuntimeError("twin supply")
    plan = {}
    for (g1, g2), (s1, s2) in zip(gp_non, twins):
        plan[g1] = (s1, s1[1], s1[2])
        plan[g2] = (s2, -s2[1], -s2[2])
    absq = [s for pr in twins[len(gp_non):] for s in pr] + singles
    assert len(absq) == len(ab)
    # X orientation: (1st, 2nd) = (p, q) default
    for g, s in zip(X, xsq):
        plan[g] = (s, s[1], s[2])
    # AB: slots. info[i] = [g, sq, swap]; swap=0: max -> e1 slot, min -> other; swap=1 reversed
    absq.sort(key=lambda s: (s[2], s[1]))
    info = [[g, s, 0] for g, s in zip(sorted(ab, key=lambda g: fam(*gt[g])[0][0] + fam(*gt[g])[1][0]), absq)]
    # spread: assign squares to gadgets round-robin over families so that every family gets small ones
    byfam = defaultdict(list)
    for g in ab:
        f = fam(*gt[g])
        byfam[frozenset((f[0][0], f[1][0]))].append(g)
    order = []
    keys = sorted(byfam, key=lambda k: -len(byfam[k]))
    while any(byfam.values()):
        for k in keys:
            if byfam[k]:
                order.append(byfam[k].pop())
    info = [[g, s, 0] for g, s in zip(order, absq)]
    k1 = 0
    for it in info:
        if k1 < K1 and it[1][1] == 1 and it[1][2] <= 3:
            it[2] = 1
            k1 += 1

    def slots(it):
        g, s, sw = it
        u, v = gt[g]
        bu, bv = as_basis(u), as_basis(v)
        big, small = (s[2], s[1]) if not sw else (s[1], s[2])
        # the e1 slot: whichever of u, v is e1 (for AB1 = (e1, e2) take u)
        if bu[0] == 'e1':
            return [(bu, big, 'u'), (bv, small, 'v')]
        return [(bv, big, 'v'), (bu, small, 'u')]

    def xsum():
        r = (0, 0, 0, 0)
        for g in X:
            s, P, Q = plan[g]
            u, v = gt[g]
            r = vadd(vadd(r, v, P), u, Q)
        return r

    def coefs():
        C = defaultdict(list)
        for i, it in enumerate(info):
            for b, c, w in slots(it):
                C[b[0]].append((c, i, w))
        return C

    def mism():
        t = to_basis(tuple(-z for z in xsum()))
        C = coefs()
        return tuple((t[b] - sum(c for c, _, _ in C[b])) % 2 for b in BN)
    ops = [('ab', i) for i, it in enumerate(info) if (it[1][1] + it[1][2]) % 2] + \
          [('x', g) for g, s in zip(X, xsq) if (s[2] - s[1]) % 2]

    def apply(op):
        if op[0] == 'ab':
            info[op[1]][2] ^= 1
        else:
            s, P, Q = plan[op[1]]
            plan[op[1]] = (s, Q, P)
    m0 = mism()
    eff = {}
    for op in ops:
        apply(op)
        e = tuple(a ^ b for a, b in zip(mism(), m0))
        apply(op)
        if any(e) and e not in eff:
            eff[e] = op
    done = not any(m0)
    for r in range(1, 5):
        if done:
            break
        for es in combinations(list(eff), r):
            acc = (0, 0, 0, 0)
            for e in es:
                acc = tuple(a ^ b for a, b in zip(acc, e))
            if acc == m0:
                for e in es:
                    apply(eff[e])
                done = True
                break
    if not done or any(mism()):
        raise RuntimeError("parity")
    tgt = to_basis(tuple(-z for z in xsum()))
    C = coefs()
    sign = {}
    sums = {}
    for b in BN:
        Lb = sorted(C[b])
        acc = 0
        for c, _, _ in Lb:
            if c > acc + 1:
                raise RuntimeError(f"{b} not complete at {c} (prefix {acc})")
            acc += c
        sums[b] = acc
        r = tgt[b]
        if abs(r) > acc:
            raise RuntimeError(f"{b}: target {r} > {acc}")
        for c, i, w in reversed(Lb):
            e = 1 if r > 0 else -1
            sign[(i, w)] = e
            r -= e * c
        assert r == 0
    st.update(target=tgt, sums=sums, maxq=max(s[2] for s in absq))
    for i, it in enumerate(info):
        g, s, sw = it
        PQ = {}
        for b, c, w in slots(it):
            PQ[w] = sign[(i, w)] * b[1] * c
        # defect = P v + Q u : P is the coefficient on v, Q on u
        plan[g] = (s, PQ['v'], PQ['u'])
    Lh, Rh = list(Lay['cL']), list(Lay['cR'])
    tot = (0, 0, 0, 0)
    for g, (t, k) in enumerate(bs):
        s, P, Q = plan[g]
        u, v = gt[g]
        tot = vadd(vadd(tot, v, P), u, Q)
        x0 = next(x0 for x0, PP, QQ in sc.orientations(*s) if PP == P and QQ == Q)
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
        ok, why = False, repr(e)[:200]
    if verbose:
        print(n, 'OK' if ok else 'FAIL', '' if ok else why, st, f"{time.time() - t0:.1f}s", flush=True)
    return ok, st


if __name__ == '__main__':
    a = int(sys.argv[1])
    b = int(sys.argv[2]) if len(sys.argv) > 2 else a
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    for n in range(a, b + 1, step):
        run(n)
