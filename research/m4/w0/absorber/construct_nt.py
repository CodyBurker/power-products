"""Design NT ("near twins"): M3 base layout + an exponent partition with NO ladder.

Untrusted discovery aid (research/m4/structure). Every output is checked by scripts/verify.py.

Idea. Two gadgets of the same type (u, v) carrying squares of shapes (p1, q1), (p2, q2) with
orientations (s1 p1, s2 q1) and (-s1 p2, -s2 q2) have total defect
    s1 (p1 - p2) v + s2 (q1 - q2) u          (s1, s2 = +-1 free, roles of p, q swappable).
So if squares are paired by *nearly* equal shape, every gadget pair leaves a small residual,
and AB gadget pairs (u, v unit basis vectors) give free signed *small* coefficients
|p1 - p2|, |q1 - q2| in their two basis directions. M3 needs exact twins on non-AB pairs and a
ladder because its absorber squares carry coefficients up to hi - A/6; here the coefficients
are differences of neighbouring shapes, so the absorber is the natural multiset itself.

Steps for n:
  1. layout(n) (= Lean `layout`, M3 bases, core, E).
  2. E sorted, paired consecutively; group pairs by gap; fix odd groups by local re-pairing of
     2 or 3 consecutive pairs (any perfect matching of those 4 or 6 elements).
  3. In each gap group (sorted by position) join consecutive pairs into squares (a, g, a' - a).
  4. Gadgets grouped by exact type; one gadget of each odd type is an X gadget and receives a
     single square with the smallest q. Other squares are sorted by shape and paired with the
     next one (near twins). Pairs with the smallest residual go to non-AB gadget pairs.
  5. Signs: X gadgets and non-AB pairs greedily (vector balancing in Z^4), giving a target; the
     AB pairs' coefficients (complete multisets per basis direction) hit it exactly.
Usage: python3 construct_nt.py n [n2 [step]]
"""
import os
import sys
import time
from collections import Counter, defaultdict
from itertools import permutations, product

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '../../../..'))
os.chdir(ROOT)
sys.path[:0] = ['research/scratch/m3', 'research/scratch/m3/proof', 'scripts', 'research/scratch',
                'research/scratch/m1']
from m3_layout import layout  # noqa: E402
import square_construct as sc  # noqa: E402
from construct_m3_v2 import as_basis, to_basis  # noqa: E402
from verify import check  # noqa: E402

BN = ['e1', 'e2', 'd5', 'd7']


def matchings(xs):
    if not xs:
        yield []
        return
    a = xs[0]
    for i in range(1, len(xs)):
        rest = xs[1:i] + xs[i + 1:]
        for m in matchings(rest):
            yield [(a, xs[i])] + m


def pair_E(E, maxgap=30):
    """Consecutive pairing, then local re-pairing until every gap group has even size."""
    Es = sorted(E)
    pairs = [(a, b) for a, b in zip(Es[0::2], Es[1::2])]
    cnt = Counter(b - a for a, b in pairs)
    odd = {g for g, c in cnt.items() if c % 2}
    used = set()
    fixes = 0
    for w in (2, 3):
        i = len(pairs) - w
        while odd and i >= 0:
            if any(j in used for j in range(i, i + w)):
                i -= 1
                continue
            old = Counter(b - a for a, b in pairs[i:i + w])
            xs = sorted(z for pr in pairs[i:i + w] for z in pr)
            best = None
            for m in matchings(xs):
                new = Counter(b - a for a, b in m)
                if max(new) > maxgap:
                    continue
                tog = {g for g in set(old) | set(new) if (old[g] + new[g]) % 2}
                if tog and tog <= odd:
                    if best is None or len(tog) > len(best[0]):
                        best = (tog, m)
            if best:
                tog, m = best
                pairs[i:i + w] = m
                odd ^= tog
                used.update(range(i, i + w))
                fixes += 1
            i -= 1
    if odd:
        # second stage: two disjoint windows whose toggles combine to a subset of `odd`
        cands = []
        for w in (2, 3):
            for i in range(len(pairs) - w, -1, -1):
                if any(j in used for j in range(i, i + w)):
                    continue
                old_ = Counter(b - a for a, b in pairs[i:i + w])
                xs = sorted(z for pr in pairs[i:i + w] for z in pr)
                for m in matchings(xs):
                    new_ = Counter(b - a for a, b in m)
                    if max(new_) > maxgap:
                        continue
                    tog = frozenset(g for g in set(old_) | set(new_) if (old_[g] + new_[g]) % 2)
                    if tog:
                        cands.append((i, w, tog, m))
                if len(cands) > 4000:
                    break
        bytog = {}
        for c in cands:
            bytog.setdefault(c[2], c)
        found = None
        tl = list(bytog.values())
        for x in range(len(tl)):
            for y in range(x + 1, len(tl)):
                c1, c2 = tl[x], tl[y]
                if c1[0] + c1[1] <= c2[0] or c2[0] + c2[1] <= c1[0]:
                    t = c1[2] ^ c2[2]
                    if t and t <= odd:
                        found = (c1, c2)
                        break
            if found:
                break
        if found:
            for i, w, tog, m in sorted(found, key=lambda c: -c[0]):
                pairs[i:i + w] = m
                odd ^= tog
                fixes += 1
        if odd:
            return pair_E_retry(pairs, odd, used, fixes, maxgap)
    return pairs, fixes


def pair_E_retry(pairs, odd, used, fixes, maxgap):
    """Repeat single-window fixes on the updated pairing (toggles may now fit)."""
    for _ in range(6):
        if not odd:
            break
        for w in (2, 3):
            for i in range(len(pairs) - w, -1, -1):
                if not odd:
                    break
                old = Counter(b - a for a, b in pairs[i:i + w])
                xs = sorted(z for pr in pairs[i:i + w] for z in pr)
                for m in matchings(xs):
                    new = Counter(b - a for a, b in m)
                    if max(new) > maxgap:
                        continue
                    tog = {g for g in set(old) | set(new) if (old[g] + new[g]) % 2}
                    if tog and tog <= odd:
                        pairs[i:i + w] = m
                        odd ^= tog
                        fixes += 1
                        break
    if odd:
        raise RuntimeError(f"parity fix failed: {sorted(odd)}")
    return pairs, fixes


def gadget_types(bs):
    out = []
    for t, k in bs:
        out.append((sc.sub(sc.vec(t[1]), sc.vec(t[0])), sc.sub(sc.vec(t[2]), sc.vec(t[0]))))
    return out


def fam(u, v):
    bu, bv = as_basis(u), as_basis(v)
    return (bu, bv) if bu and bv else None


def vadd(a, b, m=1):
    return tuple(x + m * y for x, y in zip(a, b))


def construct(n, st):
    Lay = layout(n)
    N, A, G, bs, E, hi = Lay['N'], Lay['A'], Lay['G'], Lay['bs'], Lay['E'], Lay['hi']
    st.update(A=A, hi_A=hi - A, G=G)
    pairs, fixes = pair_E(E)
    groups = defaultdict(list)
    for a, b in pairs:
        groups[b - a].append(a)
    squares = []
    for g, xs in groups.items():
        xs.sort()
        for a1, a2 in zip(xs[0::2], xs[1::2]):
            d = a2 - a1
            squares.append((a1, min(g, d), max(g, d)) if d > g else (a1, d, g))
    assert len(squares) == G
    gt = gadget_types(bs)
    bytype = defaultdict(list)
    for i, t in enumerate(gt):
        bytype[t].append(i)
    X = [l.pop() for l in bytype.values() if len(l) % 2]
    gp_ab, gp_non = [], []
    for t, l in bytype.items():
        for i in range(0, len(l), 2):
            (gp_ab if fam(*t) else gp_non).append((l[i], l[i + 1]))
    # squares for X: smallest q
    squares.sort(key=lambda s: (s[2], s[1]))
    xsq, rest = squares[:len(X)], squares[len(X):]
    rest.sort(key=lambda s: (s[1], s[2]))
    sqp = [(rest[i], rest[i + 1]) for i in range(0, len(rest), 2)]
    res = lambda pr: abs(pr[0][1] - pr[1][1]) + abs(pr[0][2] - pr[1][2])
    sqp.sort(key=res)
    nonsq, absq = sqp[:len(gp_non)], sqp[len(gp_non):]
    st.update(X=len(X), nonAB_pairs=len(gp_non), AB_pairs=len(gp_ab), fixes=fixes,
              exact_twins=sum(1 for p in sqp if res(p) == 0),
              non_res_max=max([res(p) for p in nonsq] or [0]), ab_res_max=max([res(p) for p in absq] or [0]))
    # ---- orientation plan: plan[g] = (square, P, Q) with defect P v + Q u
    plan = {}
    tot = (0, 0, 0, 0)
    # X: choose orientation greedily (smallest norm)
    for g, s in zip(X, xsq):
        u, v = gt[g]
        best = None
        for P, Q in [(s1 * a, s2 * b) for a, b in ((s[1], s[2]), (s[2], s[1])) for s1 in (1, -1) for s2 in (1, -1)]:
            t2 = vadd(vadd(tot, v, P), u, Q)
            key = sum(abs(z) for z in to_basis(t2).values())
            if best is None or key < best[0]:
                best = (key, P, Q, t2)
        _, P, Q, tot = best
        plan[g] = (s, P, Q)
    # non-AB pairs: s1 (p1 - p2) v + s2 (q1 - q2) u, or roles swapped
    for (g1, g2), (S1, S2) in zip(gp_non, nonsq):
        u, v = gt[g1]
        best = None
        for sw in (0, 1):
            a1, b1 = (S1[1], S1[2]) if not sw else (S1[2], S1[1])
            a2, b2 = (S2[1], S2[2]) if not sw else (S2[2], S2[1])
            for s1, s2 in product((1, -1), repeat=2):
                t2 = vadd(vadd(tot, v, s1 * (a1 - a2)), u, s2 * (b1 - b2))
                key = sum(abs(z) for z in to_basis(t2).values())
                if best is None or key < best[0]:
                    best = (key, (S1, s1 * a1, s2 * b1), (S2, -s1 * a2, -s2 * b2), t2)
        _, plan[g1], plan[g2], tot = best
    base_non = tot
    for g in X:
        s_, P_, Q_ = plan[g]
        u_, v_ = gt[g]
        base_non = vadd(vadd(base_non, v_, -P_), u_, -Q_)
    # ---- AB pairs: coefficient slots. Each pair has two directions (dir(u), dir(v)).
    # Assign pairs to directions so that every direction gets coefficients.
    slots = []   # (coef, pair index, which) ; which in ('u','v')
    abinfo = []
    for idx, ((g1, g2), (S1, S2)) in enumerate(zip(gp_ab, absq)):
        u, v = gt[g1]
        bu, bv = as_basis(u), as_basis(v)
        dp, dq = abs(S1[1] - S2[1]), abs(S1[2] - S2[2])
        abinfo.append([g1, g2, S1, S2, bu, bv, 0])   # last: swap flag (q-role on v instead of u)
    tgt = to_basis(tuple(-z for z in tot))

    def coef_lists():
        C = defaultdict(list)
        for idx, (g1, g2, S1, S2, bu, bv, sw) in enumerate(abinfo):
            dp, dq = abs(S1[1] - S2[1]), abs(S1[2] - S2[2])
            cu, cv = (dq, dp) if not sw else (dp, dq)
            C[bu[0]].append((cu, idx, 'u'))
            C[bv[0]].append((cv, idx, 'v'))
        return C
    # balance the direction loads: swap where it helps parity / supply.  Try parity fix:
    def parity_ok(C):
        return all((tgt[b] - sum(c for c, _, _ in C[b])) % 2 == 0 for b in BN)
    # parity fix over GF(2): toggles from AB role swaps and X orientation swaps
    def mism():
        C = coef_lists()
        t = to_basis(tuple(-z for z in xsum()))
        return tuple((t[b] - sum(c for c, _, _ in C[b])) % 2 for b in BN)
    xorient = {g: plan[g] for g in X}

    def xsum():
        r = base_non
        for g in X:
            s, P, Q = plan[g]
            u, v = gt[g]
            r = vadd(vadd(r, v, P), u, Q)
        return r
    ops = []
    for i, a in enumerate(abinfo):
        if (abs(a[2][1] - a[3][1]) + abs(a[2][2] - a[3][2])) % 2:
            ops.append(('ab', i))
    for g in X:
        s = plan[g][0]
        if (s[2] - s[1]) % 2:
            ops.append(('x', g))

    def apply(op):
        if op[0] == 'ab':
            abinfo[op[1]][6] ^= 1
        else:
            s, P, Q = plan[op[1]]
            plan[op[1]] = (s, Q, P)
    m0 = mism()
    effect = {}
    for op in ops:
        apply(op)
        e = tuple(a ^ b for a, b in zip(mism(), m0))
        apply(op)
        if any(e) and e not in effect:
            effect[e] = op
    from itertools import combinations
    done = not any(m0)
    for r in range(1, 5):
        if done:
            break
        for es in combinations(list(effect), r):
            acc = (0, 0, 0, 0)
            for e in es:
                acc = tuple(a ^ b for a, b in zip(acc, e))
            if acc == m0:
                for e in es:
                    apply(effect[e])
                done = True
                break
    if not done or any(mism()):
        raise RuntimeError(f"parity not fixable: {m0} effects {sorted(effect)}")
    tgt = to_basis(tuple(-z for z in xsum()))
    C = coef_lists()
    sign = {}
    sums = {}
    for b in BN:
        Lb = sorted(C[b])
        acc = 0
        for c, _, _ in Lb:
            if c > acc + 1:
                raise RuntimeError(f"direction {b} not complete at {c} (prefix {acc}, target {tgt[b]})")
            acc += c
        sums[b] = acc
        r = tgt[b]
        if abs(r) > acc:
            raise RuntimeError(f"direction {b}: target {r} > sum {acc}")
        for c, i, w in reversed(Lb):
            e = 1 if r > 0 else -1
            sign[(i, w)] = e
            r -= e * c
        assert r == 0
    st.update(target=tgt, sums=sums, ones={b: sum(1 for c, _, _ in C[b] if c == 1) for b in BN})
    for idx, (g1, g2, S1, S2, bu, bv, sw) in enumerate(abinfo):
        su, sv_ = sign[(idx, 'u')] * bu[1], sign[(idx, 'v')] * bv[1]
        # defect = (P1+P2) v + (Q1+Q2) u ; want (P1+P2) = sv*cv, (Q1+Q2) = su*cu
        a1, b1 = (S1[1], S1[2]) if not sw else (S1[2], S1[1])   # a on v (P), b on u (Q)
        a2, b2 = (S2[1], S2[2]) if not sw else (S2[2], S2[1])
        # P1 + P2 = s1 (a1 - a2) must equal sv * |a1 - a2|
        s1 = sv_ if a1 >= a2 else -sv_
        s2 = su if b1 >= b2 else -su
        plan[g1] = (S1, s1 * a1, s2 * b1)
        plan[g2] = (S2, -s1 * a2, -s2 * b2)
    # ---- assemble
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
        ok, why = False, repr(e)[:300]
    if verbose:
        print(n, 'OK' if ok else 'FAIL', '' if ok else why, st, f"{time.time() - t0:.1f}s", flush=True)
    return ok, st


if __name__ == '__main__':
    a = int(sys.argv[1])
    b = int(sys.argv[2]) if len(sys.argv) > 2 else a
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    for n in range(a, b + 1, step):
        run(n)
