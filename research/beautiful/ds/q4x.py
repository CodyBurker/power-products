"""Agent DS: candidate Q4, EXPLORATORY test bed for all residue classes.

NOT rule-based: the regular part (frame, windows, B-blocks + - - +, A-pairs, coins) is by rule as
in q4.py; the END ZONE (column 1 and the few exponents left at the ends of the runs, at most 16)
is found by a bounded exhaustive search.  Purpose: (1) existence of a Q4 solution for every n in
a range, (2) to read off the end games by residue class (they depend on n mod 32 only if the
found patterns, written relative to N and to the bottoms of the runs, repeat).
Result checked against the ORIGINAL statement by build.verify.

Usage:  q4x.py N [--full]   |   q4x.py LO HI [--step K] [-q]
"""
import sys
from itertools import combinations, permutations, product
from build import Fail, verify

NCOINS = 16


def cut(run):
    """windows from the bottom while they are symmetric; returns (windows, rest)"""
    out, i = [], 0
    while i + 4 <= len(run):
        a, b, c, d = run[i:i + 4]
        if a + d != b + c:
            break
        out.append((a, b, c, d))
        i += 4
    return out, run[i:]


def shape(w):
    return (w[1] - w[0], w[2] - w[1], w[3] - w[2])


def quad_partitions(pool):
    """all ways to split pool into symmetric 4-sets (sorted a<b<c<d, a+d=b+c)"""
    pool = sorted(pool)
    if not pool:
        yield []
        return
    a = pool[0]
    rest = pool[1:]
    for trio in combinations(rest, 3):
        b, c, d = trio
        if a + d == b + c:
            rem = [x for x in rest if x not in trio]
            for p in quad_partitions(rem):
                yield [(a, b, c, d)] + p


def quad_torques(q):
    """torques of the 24 placements of a symmetric 4-set on levels 0..3 (a, d one side; b, c the other)"""
    a, b, c, d = q
    out = {}
    for lv in permutations(range(4)):
        D = lv[0] * a - lv[1] * b - lv[2] * c + lv[3] * d
        out.setdefault(D, lv)
    return out


def end_game(pool, k1, budget):
    """column 1 (levels 0..k1, level 0 free) + symmetric quads from pool; total torque even, |T| <= budget.
    returns (col1 assignment [(level, exponent, sign)], [(quad, levels, side)], T) or None"""
    pool = sorted(pool)
    best = None
    for col1 in combinations(pool, k1 + 1):
        rest = [x for x in pool if x not in col1]
        if len(rest) % 4:
            return None
        for parts in quad_partitions(rest):
            opts = [quad_torques(q) for q in parts]
            for z in col1:
                others = [x for x in col1 if x != z]
                for perm in permutations(others):
                    for signs in product((1, -1), repeat=max(k1 - 1, 0)):
                        sg = (1,) + signs
                        t1 = sum((i + 1) * s * e for i, (e, s) in enumerate(zip(perm, sg)))
                        # quads: choose torque values to cancel t1 as well as possible
                        for choice in product(*[list(o.items()) for o in opts]) if opts else [()]:
                            for sides in product((1, -1), repeat=len(choice)):
                                T = t1 + sum(s * D for s, (D, lv) in zip(sides, choice))
                                if T % 2 == 0 and abs(T) <= budget:
                                    cand = ([(0, z, 1)] + [(i + 1, e, s) for i, (e, s) in enumerate(zip(perm, sg))],
                                            [(q, lv, s) for q, s, (D, lv) in zip(parts, sides, choice)], T)
                                    if best is None or abs(T) < abs(best[2]):
                                        best = cand
                                        if T == 0:
                                            return best
    return best


def build_q4x(n, verbose=False):
    N = 2 * n
    Q = N // 4
    odd = list(range(3, Q + 1, 2))
    mB = len([c for c in odd if 8 * c > N])
    j = (-mB) % 4
    B = odd[len(odd) - (mB + j):]
    A = odd[:len(odd) - (mB + j)]
    if not A or 3 * B[0] <= Q:
        raise Fail("frame: n too small")
    bases = set()
    for c in A:
        bases |= {c, 2 * c, 4 * c, 8 * c}
    for c in B:
        bases |= {c, 2 * c, 3 * c, 4 * c}
    k1 = n - len(bases) - 1
    if not 1 <= k1 <= 4:
        raise Fail(f"frame: column 1 would need {k1 + 1} cells")
    bases |= {2 ** i for i in range(k1 + 1)}
    exps = [x for x in range(1, N + 1) if x not in bases]
    small = [x for x in exps if x < 16]
    M = [x for x in exps if x % 8 == 0 and x >= 16]
    V = [x for x in exps if x % 4 == 2]
    O = [x for x in exps if x % 2 == 1]
    if len(small) + len(M) + len(V) + len(O) != n:
        raise Fail("frame: an exponent of an unexpected kind")
    found = None
    # bottom removals (bO, bV, bM) in order of size; the removed members join the end zone
    opts = sorted(product(range(4), range(3), range(2)), key=lambda t: (sum(t), t))
    for bO, bV, bM in opts:
        wO, tO = cut(O[bO:])
        wV, tV = cut(V[bV:])
        wM, tM = cut(M[bM:])
        pool = small + O[:bO] + V[:bV] + M[:bM] + tO + tV + tM
        if len(pool) > 16 or (len(pool) - (k1 + 1)) % 4 or len(pool) < k1 + 1:
            continue
        eg = end_game(pool, k1, 10 * NCOINS - 80)
        if eg is not None:
            found = (bO, bV, bM, wO, wV, wM, pool, eg)
            break
    if found is None:
        raise Fail("end zone: no end game found")
    bO, bV, bM, wO, wV, wM, pool, (col1, quads, T) = found
    lhs, rhs = [], []

    def put(side, pairs):
        (lhs if side > 0 else rhs).extend(pairs)
    for lv, e, s in col1:
        put(s, [(2 ** lv, e)])
    # ---- B-columns: blocks of four consecutive windows of one run, sides + - - +
    need = len(B)
    blocks, rest = [], []
    for ws in (wO, wV, wM):
        i = 0
        kept = 0
        while i < len(ws):
            blk = ws[i:i + 4]
            ok = (need >= 4 and len(blk) == 4 and len({shape(w) for w in blk}) == 1
                  and blk[1][0] - blk[0][0] == blk[3][0] - blk[2][0] == blk[2][0] - blk[1][0])
            if ok and ws is wO and shape(blk[0]) == (2, 2, 2) and kept < NCOINS + 2:
                ok = False
            if ok:
                blocks.append(blk)
                need -= 4
                i += 4
            else:
                rest.append(ws[i])
                if ws is wO and shape(ws[i]) == (2, 2, 2):
                    kept += 1
                i += 1
    if need:
        raise Fail(f"B-columns: {need} columns without a block")
    bi = 0
    for blk in blocks:
        for w, eps in zip(blk, (+1, -1, -1, +1)):
            c0 = B[bi]
            bi += 1
            a, b, c, d = w
            put(eps, [(3 * c0, a), (4 * c0, d)])
            put(-eps, [(c0, b), (2 * c0, c)])
    # ---- A-columns
    if len(rest) + len(quads) != len(A):
        raise Fail(f"A-columns: {len(A)} columns, {len(rest) + len(quads)} tiles")
    coins = [w for w in rest if shape(w) == (2, 2, 2)][:NCOINS]
    if len(coins) < NCOINS:
        raise Fail("A-columns: not enough coins")
    cs = set(coins)
    plain = sorted([w for w in rest if w not in cs], key=lambda w: -(w[2] - w[1] + 3 * (w[3] - w[2])))
    ai = 0
    for q, lv, s in quads:                       # irregular quads of the end zone
        c0 = A[ai]
        ai += 1
        a, b, c, d = q
        put(s, [(c0 * 2 ** lv[0], a), (c0 * 2 ** lv[3], d)])
        put(-s, [(c0 * 2 ** lv[1], b), (c0 * 2 ** lv[2], c)])
    r = T
    for w in plain:
        c0 = A[ai]
        ai += 1
        a, b, c, d = w
        D = -b - 2 * c + 3 * d
        side = -1 if r > 0 else +1
        r += side * D
        put(side, [(c0, a), (8 * c0, d)])
        put(-side, [(2 * c0, b), (4 * c0, c)])
    if r % 2 or abs(r) > 10 * NCOINS:
        raise Fail(f"A-columns: remainder {r} out of the coins' reach")
    rem = -r

    def reach(v, kk):
        return v % 2 == 0 and abs(v) <= 10 * kk and not (kk == 1 and abs(v) in (2, 4)) and not (kk == 0 and v)
    for idx, w in enumerate(coins):
        left = len(coins) - idx - 1
        for cand in (10, -10, 8, -8, 6, -6, 0):
            if reach(rem - cand, left):
                break
        else:
            raise Fail("coins: unreachable")
        rem -= cand
        c0 = A[ai]
        ai += 1
        x = w[0]
        orders = {0: [(x + 2, -1), (x, +1), (x + 6, +1), (x + 4, -1)],
                  8: [(x, +1), (x + 2, -1), (x + 4, -1), (x + 6, +1)],
                  10: [(x, +1), (x + 4, -1), (x + 2, -1), (x + 6, +1)],
                  6: [(x + 4, -1), (x, +1), (x + 6, +1), (x + 2, -1)]}
        tile = orders[abs(cand)]
        D = sum(i * s * e for i, (e, s) in enumerate(tile))
        side = 1 if D == cand else -1
        for i, (e, s) in enumerate(tile):
            put(s * side, [(c0 * 2 ** i, e)])
    if rem:
        raise Fail("coins: remainder")
    sig_top = sorted(x - N for x in pool if x > N // 2 + 64)
    sig_bot = [x for x in pool if x <= N // 2 + 64]
    info = dict(n=n, r32=n % 32, k1=k1, j=j, bO=bO, bV=bV, bM=bM, pool_top=sig_top, pool_low=sig_bot,
                col1=[(lv, e - N if e > N // 2 + 64 else e, s) for lv, e, s in col1],
                quads=[(tuple(x - N for x in q), lv, s) for q, lv, s in quads], T=T, blocks=len(blocks))
    return lhs, rhs, info


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:] if x.isdigit()]
    step = 1
    if '--step' in sys.argv:
        step = int(sys.argv[sys.argv.index('--step') + 1])
        args = args[:2]
    if len(args) == 1:
        n = args[0]
        lhs, rhs, info = build_q4x(n)
        print(info)
        print("exact check against the original statement:", "OK" if verify(n, lhs, rhs, big=n <= 3000) else "FAILED")
        if '--full' in sys.argv:
            print("LHS:", " ".join(f"{a}^{b}" for a, b in sorted(lhs)))
            print("RHS:", " ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    else:
        lo, hi = args
        fails, cnt = [], 0
        byclass = {}
        for n in range(lo, hi + 1, step):
            try:
                lhs, rhs, info = build_q4x(n)
                if not verify(n, lhs, rhs):
                    raise Fail("CHECK FAILED")
                cnt += 1
                byclass.setdefault(n % 32, []).append((n, info))
            except Fail as ex:
                fails.append(n)
                if '-q' not in sys.argv:
                    print(n, n % 32, "FAIL:", ex)
        print(f"range {lo}..{hi} step {step}: {cnt} ok, {len(fails)} failures; last failure {fails[-1] if fails else None}; COMPLETED")
        print("failing classes mod 32:", sorted({f % 32 for f in fails}))
