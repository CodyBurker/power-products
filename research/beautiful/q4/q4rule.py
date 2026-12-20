"""Agent Q (adjustment 6, question Q4-rule): candidate Q4 with a FREE TRAY instead of the 32-row table.

Rule (no table, no search at run time):
  T1  Tray.  Column 1 is the tray 1, 2, 4, ..., 2^K.  For n = 0, 1 (mod 4) all odd roots 3 <= c <= N/4
      are columns (K = 3, 4); for n = 2, 3 (mod 4) the top root is dropped (K = 5, 6).  K is forced by
      the count of bases.
  T2  Short columns.  B-columns = roots with 8c > N, plus the j next roots below them; j = 0, and
      j = 2 if with j = 0 the crumbs do not exactly fill the tray.
  T3  Crumbs.  Every run (odd; = 2 mod 4; = 0 mod 8; = 4 mod 8) is walked from the bottom: four
      consecutive members forming a window (a + d = b + c') are taken, otherwise the lowest member is
      a crumb.  The crumbs go to the tray: sorted ascending, odd crumbs first onto the cells 2^(even),
      then the rest in ascending order onto the free cells (levels ascending).
  T4  Balance.  Every tray cell 2^i with exponent e is a one-cell tile of charge i*e (prime 2 only);
      together with the A-windows (charges 3g + h) they go, largest first, to the lighter side; two
      coins pay the even remainder.  B-columns: DS's + - - + fours, one three, one six (unchanged).
Usage:  q4rule.py N [--full]  |  q4rule.py LO HI [--step K] [-q]
"""
import sys

NCOINS = 2
TRAY_MODE = 'fixed'
STATS = {}


class Fail(Exception):
    pass


def shape(w):
    return (w[1] - w[0], w[2] - w[1], w[3] - w[2])


def frame(n, j):
    N = 2 * n
    d = 1 if n % 4 >= 2 else 0
    roots = list(range(3, N // 4 + 1, 2))
    if d:
        roots = roots[:-1]
    mB = len([c for c in roots if 8 * c > N])
    B = roots[len(roots) - (mB + j):]
    A = roots[:len(roots) - (mB + j)]
    if not A or 3 * B[0] <= N // 4:
        raise Fail("frame: n too small")
    K = n - 4 * len(roots) - 1
    assert K == (3, 4, 5, 6)[n % 4]
    if 2 ** K > N:
        raise Fail("frame: tray too tall")
    bases = {2 ** i for i in range(K + 1)}
    for c in A:
        bases |= {c, 2 * c, 4 * c, 8 * c}
    for c in B:
        bases |= {c, 2 * c, 3 * c, 4 * c}
    if len(bases) != n:
        raise Fail("frame: base count")
    exps = [x for x in range(1, N + 1) if x not in bases]
    runs = [[x for x in exps if x % 2], [x for x in exps if x % 4 == 2],
            [x for x in exps if x % 8 == 0], [x for x in exps if x % 8 == 4]]
    return N, K, A, B, mB, runs


def walk(run):
    """windows from the bottom; a member that cannot start a window is a crumb"""
    i, ws, cr = 0, [], []
    while i < len(run):
        q = run[i:i + 4]
        if len(q) == 4 and q[0] + q[3] == q[1] + q[2]:
            ws.append(tuple(q))
            i += 4
        else:
            cr.append(run[i])
            i += 1
    return ws, cr


def cut(n, j):
    N, K, A, B, mB, runs = frame(n, j)
    wins, crumbs = [], []
    for r in runs:
        w, c = walk(r)
        wins.append(w)
        crumbs += c
    return N, K, A, B, mB, wins, sorted(crumbs)


def three_of(wO, wV):
    if len(wO) < 3 or len(wV) < 2:
        return None
    if (shape(wO[0]) == shape(wO[2]) == (2, 2, 2) and shape(wV[1]) == (4, 4, 4)
            and wO[0][0] + wO[2][0] == wV[1][0]):
        return 0, 2, 1
    return None


def build(n):
    N, K, A, B, mB, wins, crumbs = cut(n, 0)
    j = 0
    if len(crumbs) != K + 1:
        j = 2
        N, K, A, B, mB, wins, crumbs = cut(n, 2)
        if len(crumbs) != K + 1:
            raise Fail(f"tray: {len(crumbs)} crumbs for {K + 1} cells (j = 0 and 2)")
    lhs, rhs = [], []

    def put(side, pairs):
        (lhs if side > 0 else rhs).extend(pairs)
    # ---- T3: the tray: ascending crumbs on ascending levels; one swap fixes the parity
    tray = list(crumbs)
    if sum(lv * e for lv, e in enumerate(tray)) % 2:
        for lv in range(K - 1, -1, -1):
            if (tray[lv] - tray[lv + 1]) % 2:
                tray[lv], tray[lv + 1] = tray[lv + 1], tray[lv]
                break
        else:
            raise Fail("tray: odd charge and no swap")
    level = {e: lv for lv, e in enumerate(tray)}
    SIGNS = {3: (0, -1, -1, 1), 4: (0, 1, -1, -1, 1), 5: (0, 1, 1, -1, -1, 1), 6: (0, 1, 1, 1, -1, 1, -1)}
    items = []                                  # (charge, kind, data)
    T = 0
    put(+1, [(1, tray[0])])
    for lv in range(1, K + 1):
        if TRAY_MODE == 'greedy':
            items.append((lv * tray[lv], 'cell', (lv, tray[lv])))
        else:
            s = SIGNS[K][lv]
            put(s, [(2 ** lv, tray[lv])])
            T += s * lv * tray[lv]
    # ---- B-columns (DS): one three if odd, one six if 2 mod 4, then fours
    wO, wV, wM, wF = wins
    need = len(B)
    groups, rest = [], []
    if need % 2:
        uwt = three_of(wO, wV)
        if uwt is None:
            raise Fail("B-columns: the three does not close")
        u, w, t = uwt
        groups.append(([wO[u], wO[w], wV[t]], (1, 1, -1)))
        need -= 3
        wO = [x for i, x in enumerate(wO) if i not in (u, w)]
        wV = [x for i, x in enumerate(wV) if i != t]
    six_done = need % 4 == 0
    kept = 0
    for ws in (wO, wV, wM, wF):
        i = 0
        while i < len(ws):
            if ws is wO and shape(ws[i]) == (2, 2, 2) and kept < NCOINS + 2:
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
    # ---- A-columns: windows and tray cells, largest charge first, lighter side; then coins
    if len(rest) != len(A):
        raise Fail(f"A-columns: {len(A)} columns, {len(rest)} windows")
    coins = [w for w in rest if shape(w) == (2, 2, 2)][:NCOINS]
    if len(coins) < NCOINS:
        raise Fail("A-columns: not enough coins")
    cs = set(coins)
    for w in rest:
        if w not in cs:
            a, b, c, d = w
            items.append((3 * d - b - 2 * c, 'win', w))
    items.sort(key=lambda it: -it[0])
    r = T
    ai = 0
    for D, kind, data in items:
        side = -1 if r > 0 else +1
        r += side * D
        if kind == 'cell':
            lv, e = data
            put(side, [(2 ** lv, e)])
        else:
            c0 = A[ai]
            ai += 1
            a, b, c, d = data
            put(side, [(c0, a), (8 * c0, d)])
            put(-side, [(2 * c0, b), (4 * c0, c)])
    rem_after = r
    cap = sum(D for D, kind, _ in items if kind == 'win')
    STATS.update(T=T, cap=cap, N=N)
    if r % 2 or abs(r) > 10 * NCOINS:
        raise Fail(f"balance: remainder {r} out of the coins' reach")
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
        Dc = sum(i * s * ee for i, (ee, s) in enumerate(tile))
        side = 1 if Dc == cand else -1
        for i, (ee, s) in enumerate(tile):
            put(s * side, [(c0 * 2 ** i, ee)])
    if rem:
        raise Fail("coins: remainder")
    info = dict(n=n, K=K, j=j, A=len(A), B=len(B), groups=len(groups), crumbs=crumbs,
                tray=tray, T=T, remainder=rem_after)
    return lhs, rhs, info


def verify(n, lhs, rhs, big=False):
    """exact: 1..2n used once, n pairs, and prime-by-prime equality of prod a^b (optionally big ints)"""
    flat = sorted(x for pr in lhs + rhs for x in pr)
    if flat != list(range(1, 2 * n + 1)) or len(lhs) + len(rhs) != n:
        return False
    bal = {}
    for sgn, side in ((1, lhs), (-1, rhs)):
        for a, b in side:
            x, q = a, 2
            while x > 1:
                if q * q > x:
                    q = x
                while x % q == 0:
                    bal[q] = bal.get(q, 0) + sgn * b
                    x //= q
                q += 1 if q == 2 else 2
    if any(bal.values()):
        return False
    if big:
        P = Q = 1
        for a, b in lhs:
            P *= a ** b
        for a, b in rhs:
            Q *= a ** b
        if P != Q:
            return False
    return True


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:] if x.isdigit()]
    step = 1
    if '--step' in sys.argv:
        step = int(sys.argv[sys.argv.index('--step') + 1])
        args = args[:2]
    if len(args) == 1:
        n = args[0]
        lhs, rhs, info = build(n)
        print(info)
        print("exact check:", "OK" if verify(n, lhs, rhs, big=n <= 3000) else "FAILED")
        if '--full' in sys.argv:
            print("LHS:", " ".join(f"{a}^{b}" for a, b in sorted(lhs)))
            print("RHS:", " ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    else:
        lo, hi = args
        fails, cnt = [], 0
        for n in range(lo, hi + 1, step):
            try:
                lhs, rhs, info = build(n)
                if not verify(n, lhs, rhs):
                    raise Fail("CHECK FAILED")
                cnt += 1
            except Fail as ex:
                fails.append((n, str(ex)))
                if '-q' not in sys.argv:
                    print(n, n % 32, "FAIL:", ex)
        print(f"range {lo}..{hi} step {step}: {cnt} ok, {len(fails)} failures; "
              f"last failure {fails[-1][0] if fails else None}; COMPLETED")
