"""Agent DS: candidate Q4 for every residue class: a TABLE of end games by n mod 32, then rules only.

  q4t.py --find N0        find a clean end game for each class n mod 32 (bounded search, run once,
                          on the 32 values N0 .. N0+31) and write q4_table.py
  q4t.py N [--full]       build by the frame rules + the table (NO search) and check exactly
  q4t.py LO HI [--step K] the same over a range

Frame, windows, B-blocks, A-pairs and coins: see q4.py.  New here:
  * j extra B-columns (below N/8) are allowed; B-columns cancel in fours (+ - - +), in one six when
    their number is 2 or 1 mod 4 (windows 0,2,6 against 1,3,4 of seven consecutive ones), and in
    one three when their number is odd (two windows of O against one of V: x + x' = x'');
  * column 1 has the cells 1, 2, .., 2^k1 with k1 = 3, 4, 1, 2 for n = 0, 1, 2, 3 (mod 4);
  * the END GAME of a class: which exponents stay out of the windows (bottom members bO, bV, bM
    and top members tO, tV, tM of the three runs), how column 1 takes k1 + 1 of them, and how the
    others form symmetric 4-sets ("end quads"), all written relative to N.
    A clean end game uses only translation-invariant placements, so it is one identity per class:
      n = 0 mod 4:  1^z, 2^a 4^b = 8^d            (a + 2b = 3d + t)
      n = 1 mod 4:  1^z, 2^a 16^d = 4^b 8^c       (a + 4d = 2b + 3c + t)
      n = 2 mod 4:  1^4, 2^8                      (2^8 = 256 pays one unpaired column)
      n = 3 mod 4:  1^8, 4^s = 2^(2s)             (s = the least odd exponent)
The result is checked against the ORIGINAL statement by build.verify (permutation of 1..2n and
prime-by-prime equality).
"""
import sys
from itertools import combinations, permutations, product
from build import Fail, verify

NCOINS = 8


def shape(w):
    return (w[1] - w[0], w[2] - w[1], w[3] - w[2])


def frame(n, j):
    N = 2 * n
    Q = N // 4
    odd = list(range(3, Q + 1, 2))
    mB = len([c for c in odd if 8 * c > N])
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
    if k1 != (3, 4, 1, 2)[n % 4]:
        raise Fail(f"frame: column 1 would need {k1 + 1} cells")
    bases |= {2 ** i for i in range(k1 + 1)}
    exps = [x for x in range(1, N + 1) if x not in bases]
    small = [x for x in exps if x < 16]
    M = [x for x in exps if x % 8 == 0 and x >= 16]
    V = [x for x in exps if x % 4 == 2]
    O = [x for x in exps if x % 2 == 1]
    if len(small) + len(M) + len(V) + len(O) != n:
        raise Fail("frame: an exponent of an unexpected kind")
    return N, A, B, mB, k1, small, M, V, O


def cut_all(run, b, t):
    """drop b bottom and t top members; the rest must split into symmetric windows"""
    mid = run[b:len(run) - t]
    if len(mid) % 4:
        return None
    out = []
    for i in range(0, len(mid), 4):
        a, bb, c, d = mid[i:i + 4]
        if a + d != bb + c:
            return None
        out.append((a, bb, c, d))
    return out


def quad_partitions(pool):
    pool = sorted(pool)
    if not pool:
        yield []
        return
    a, rest = pool[0], pool[1:]
    for trio in combinations(rest, 3):
        b, c, d = trio
        if a + d == b + c and d - a <= 64:
            rem = [x for x in rest if x not in trio]
            for p in quad_partitions(rem):
                yield [(a, b, c, d)] + p


INV = [lv for lv in permutations(range(4)) if lv[0] + lv[3] == lv[1] + lv[2]]   # invariant placements


def quad_D(q, lv):
    a, b, c, d = q
    return lv[0] * a - lv[1] * b - lv[2] * c + lv[3] * d


# ---------------------------------------------------------------- finder (run once per class)
def find_class(n):
    N = 2 * n
    best = None
    for j in range(4):
        try:
            N, A, B, mB, k1, small, M, V, O = frame(n, j)
        except Fail:
            continue
        cls = n % 4
        for bO, bV, bM in product((0, 1), (0, 1), (0, 1)):
            if (mB + j) % 2 and bO != bV:
                continue
            if cls == 3 and (bO, bV, bM) != (1, 1, 0):
                continue
            if cls == 2 and (bO, bV, bM) != (0, 0, 0):
                continue
            if cls in (0, 1) and bO + bV + bM > 1:
                continue
            for xO, xV, xM in product((0, 4), (0, 4), (0, 4, 8)):
                tO = (len(O) - bO) % 4 + xO
                tV = (len(V) - bV) % 4 + xV
                tM = (len(M) - bM) % 4 + xM
                if tM > len(M) - bM:
                    continue
                if cut_all(O, bO, tO) is None or cut_all(V, bV, tV) is None or cut_all(M, bM, tM) is None:
                    continue
                top = O[len(O) - tO:] + V[len(V) - tV:] + M[len(M) - tM:]
                special = O[:bO] + V[:bV] + M[:bM]
                size = len(top) + len(special) + len(small)
                if (size - (k1 + 1)) % 4 or size < k1 + 1 or len(top) > 14:
                    continue
                sol = clean_end_game(cls, k1, small, special, top, O, V)
                if sol is not None and (mB + j) % 2:
                    wO, wV = cut_all(O, bO, tO), cut_all(V, bV, tV)
                    if len(wO) < 3 or len(wV) < 2 or wO[0][0] + wO[2][0] != wV[1][0]:
                        sol = None
                if sol is None:
                    continue
                col1, quads, T = sol
                cost = (len(quads), abs(T), j, bO + bV + bM)
                if best is None or cost < best[0]:
                    best = (cost, dict(j=j, bO=bO, bV=bV, bM=bM, tO=tO, tV=tV, tM=tM,
                                       col1=[(lv, rel(e, N, O, V, M), s) for lv, e, s in col1],
                                       quads=[(tuple(x - N for x in q), lv, s) for q, lv, s in quads], T=T))
    if best is None:
        raise Fail("no clean end game")
    return best[1]


def rel(e, N, O, V, M):
    if e in (4, 8):
        return ('abs', e)
    if e == M[0]:
        return ('m0', 0)
    if e == O[0]:
        return ('sigma', 0)
    if e == V[0]:
        return ('v0', 0)
    return ('N', e - N)


def clean_end_game(cls, k1, small, special, top, O, V):
    best = None
    if cls == 2:
        if small != [4, 8] or special:
            return None
        heads = [([(0, 4, 1), (1, 8, 1)], 8, top)]
    elif cls == 3:
        if small != [8] or special != [O[0], V[0]] or V[0] != 2 * O[0]:
            return None
        heads = [([(0, 8, 1), (1, V[0], 1), (2, O[0], -1)], 0, top)]
    else:
        if small:
            return None
        heads = []
        zs = special if special else top
        pat = (1, 1, -1) if cls == 0 else (1, -1, -1, 1)
        for z in zs:
            others = [x for x in top if x != z]
            for sel in permutations(others, k1):
                t1 = sum((i + 1) * s * e for i, (e, s) in enumerate(zip(sel, pat)))
                if abs(t1) > 40:
                    continue
                heads.append(([(0, z, 1)] + [(i + 1, e, s) for i, (e, s) in enumerate(zip(sel, pat))], t1,
                              [x for x in others if x not in sel]))
    for col1, t1, restpool in heads:
        if len(restpool) % 4:
            continue
        for parts in quad_partitions(restpool):
            for lvs in product(INV, repeat=len(parts)):
                for sides in product((1, -1), repeat=len(parts)):
                    T = t1 + sum(s * quad_D(q, lv) for q, lv, s in zip(parts, lvs, sides))
                    if T % 2 == 0 and abs(T) <= 40:
                        cand = (col1, [(q, lv, s) for q, lv, s in zip(parts, lvs, sides)], T)
                        if best is None or (len(parts), abs(T)) < (len(best[1]), abs(best[2])):
                            best = cand
            if best is not None and best[2] == 0:
                return best
    return best


# ---------------------------------------------------------------- the builder (rules + table)
def build_q4t(n, table):
    e = table[n % 32]
    N, A, B, mB, k1, small, M, V, O = frame(n, e['j'])
    wO = cut_all(O, e['bO'], e['tO'])
    wV = cut_all(V, e['bV'], e['tV'])
    wM = cut_all(M, e['bM'], e['tM'])
    if wO is None or wV is None or wM is None:
        raise Fail("a run does not split into windows")
    pool = set(small + O[:e['bO']] + V[:e['bV']] + M[:e['bM']]
               + O[len(O) - e['tO']:] + V[len(V) - e['tV']:] + M[len(M) - e['tM']:])

    def absval(ref):
        kind, x = ref
        return {'abs': x, 'sigma': O[0], 'v0': V[0], 'm0': M[0], 'N': N + x}[kind]
    lhs, rhs = [], []
    used = []

    def put(side, pairs):
        (lhs if side > 0 else rhs).extend(pairs)
    T = 0
    for lv, ref, s in e['col1']:
        x = absval(ref)
        used.append(x)
        put(s, [(2 ** lv, x)])
        T += lv * s * x
    endq = []
    for q, lv, s in e['quads']:
        q = tuple(N + x for x in q)
        if q[0] + q[3] != q[1] + q[2]:
            raise Fail("end quad not symmetric")
        used.extend(q)
        endq.append((q, lv, s))
        T += s * quad_D(q, lv)
    if sorted(used) != sorted(pool):
        raise Fail("end game: the pool is not the table's")
    if T != e['T']:
        raise Fail("end game: torque differs from the table's")
    # ---- B-columns: one six if their number is 2 mod 4, then fours
    need = len(B)
    groups, rest = [], []
    if need % 2:                                 # one three: two windows of O against one of V
        if len(wO) < 3 or len(wV) < 2:
            raise Fail("B-columns: no room for the three")
        t1, t2, t3 = wO[0], wO[2], wV[1]
        if shape(t1) != (2, 2, 2) or shape(t2) != (2, 2, 2) or shape(t3) != (4, 4, 4) or t1[0] + t2[0] != t3[0]:
            raise Fail("B-columns: the three does not close")
        groups.append(([t1, t2, t3], (1, 1, -1)))
        need -= 3
        wO = [wO[1]] + wO[3:]
        wV = [wV[0]] + wV[2:]
    six_done = need % 4 == 0
    kept = 0
    for ws in (wO, wV, wM):
        i = 0
        while i < len(ws):
            is_coin = ws is wO and shape(ws[i]) == (2, 2, 2) and kept < NCOINS + 2
            if is_coin:
                kept += 1
                rest.append(ws[i])
                i += 1
                continue
            size = 7 if not six_done else 4
            blk = ws[i:i + size]
            ok = (need >= (6 if size == 7 else 4) and len(blk) == size and len({shape(w) for w in blk}) == 1
                  and len({blk[t + 1][0] - blk[t][0] for t in range(size - 1)}) == 1)
            if ok and size == 7:
                groups.append(([blk[0], blk[1], blk[2], blk[3], blk[4], blk[6]], (1, -1, 1, -1, -1, 1)))
                rest.append(blk[5])
                six_done = True
                need -= 6
                i += 7
            elif ok:
                groups.append((blk, (1, -1, -1, 1)))
                need -= 4
                i += 4
            else:
                rest.append(ws[i])
                i += 1
    if need:
        raise Fail(f"B-columns: {need} columns without a group")
    bi = 0
    for blk, sg in groups:
        c2 = c3 = 0
        for w, eps in zip(blk, sg):
            c0 = B[bi]
            bi += 1
            a, b, c, d = w
            put(eps, [(3 * c0, a), (4 * c0, d)])
            put(-eps, [(c0, b), (2 * c0, c)])
            c3 += eps * a
            c2 += eps * (2 * d - c)
        if c2 or c3:
            raise Fail("B-columns: a group does not cancel")
    # ---- A-columns: end quads, plain windows (mirror), coins
    if len(rest) + len(endq) != len(A):
        raise Fail(f"A-columns: {len(A)} columns, {len(rest) + len(endq)} tiles")
    coins = [w for w in rest if shape(w) == (2, 2, 2)][:NCOINS]
    if len(coins) < NCOINS:
        raise Fail("A-columns: not enough coins")
    cs = set(coins)
    plain = sorted([w for w in rest if w not in cs], key=lambda w: -(w[2] - w[1] + 3 * (w[3] - w[2])))
    ai = 0
    for q, lv, s in endq:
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
        D = sum(i * s * ee for i, (ee, s) in enumerate(tile))
        side = 1 if D == cand else -1
        for i, (ee, s) in enumerate(tile):
            put(s * side, [(c0 * 2 ** i, ee)])
    if rem:
        raise Fail("coins: remainder")
    info = dict(n=n, r32=n % 32, k1=k1, j=e['j'], A=len(A), B=len(B), groups=len(groups), plain=len(plain),
                remainder=r, end_quads=len(endq))
    return lhs, rhs, info


if __name__ == "__main__":
    if '--find' in sys.argv:
        n0 = int(sys.argv[sys.argv.index('--find') + 1])
        table = {}
        for n in range(n0, n0 + 32):
            try:
                table[n % 32] = find_class(n)
                print(n % 32, table[n % 32])
            except Fail as ex:
                print(n % 32, "NOT FOUND:", ex)
        with open('q4_table.py', 'w') as f:
            f.write('"""End games of candidate Q4 by n mod 32, found once by q4t.py --find %d (bounded search);\n' % n0)
            f.write('offsets are relative to N = 2n.  Used as a fixed table by q4t.py."""\nTABLE = {\n')
            for r in sorted(table):
                f.write(f"    {r}: {table[r]!r},\n")
            f.write("}\n")
        print(f"{len(table)} of 32 classes found")
        sys.exit(0)
    from q4_table import TABLE
    args = [int(x) for x in sys.argv[1:] if x.isdigit()]
    step = 1
    if '--step' in sys.argv:
        step = int(sys.argv[sys.argv.index('--step') + 1])
        args = args[:2]
    if len(args) == 1:
        n = args[0]
        lhs, rhs, info = build_q4t(n, TABLE)
        print(info)
        print("exact check against the original statement:", "OK" if verify(n, lhs, rhs, big=n <= 3000) else "FAILED")
        if '--full' in sys.argv:
            print("LHS:", " ".join(f"{a}^{b}" for a, b in sorted(lhs)))
            print("RHS:", " ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    else:
        lo, hi = args
        fails, cnt, skipped = [], 0, 0
        for n in range(lo, hi + 1, step):
            if n % 32 not in TABLE:
                skipped += 1
                continue
            try:
                lhs, rhs, info = build_q4t(n, TABLE)
                if not verify(n, lhs, rhs):
                    raise Fail("CHECK FAILED")
                cnt += 1
            except Fail as ex:
                fails.append(n)
                if '-q' not in sys.argv:
                    print(n, n % 32, "FAIL:", ex)
        print(f"range {lo}..{hi} step {step}: {cnt} ok, {len(fails)} failures, {skipped} skipped (class without table); "
              f"last failure {fails[-1] if fails else None}; COMPLETED")
        print("failing classes mod 32:", sorted({f % 32 for f in fails}))
