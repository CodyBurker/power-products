"""Agent Q, round 2: Q4 with a tray and ONLY + - - + blocks (no three, no six).

Rule:
  (a) j = (-mB) mod 4 extra short columns, so the number of B-columns is a multiple of 4.
  (b) Drop d = 1 top root (d = 2 if the crumbs overflow the tray); the count forces K = 3 + 4d, 4 + 4d,
      1 + 4d, 2 + 4d for n = 0, 1, 2, 3 (mod 4).  Tray = 1, 2, ..., 2^K (64, 128, ... leave holes in M).
  (c) Crumbs: walk each run from the bottom; take four consecutive members if they form a window
      (a + d = b + c'), else four of the next five (skipping one: a crumb), else the lowest is a crumb.
      Crumbs go ascending onto tray levels 0, 1, ...; their sides by the greedy balance (largest
      level*exponent first, lighter side); parity swap at the top as before.  The remaining 4m tray
      cells take the m topmost windows of M, in + - - + order on consecutive levels (value 3g + h,
      exactly as on an A-column).
  (d) Balance: A-windows and tray windows largest first to the lighter side; two coins.
Usage:  q4tray2.py N  |  q4tray2.py LO HI [--step K] [-q]
"""
import sys

NCOINS = 2
TRAY_MODE = 'fixed'
SIGN_MODE = 'min' if '--minsign' in sys.argv else 'fixed'
STATS = {}


class Fail(Exception):
    pass


def shape(w):
    return (w[1] - w[0], w[2] - w[1], w[3] - w[2])


def frame(n, d):
    N = 2 * n
    roots = list(range(3, N // 4 + 1, 2))
    roots = roots[:len(roots) - d]
    mB = len([c for c in roots if 8 * c > N])
    j = (-mB) % 4
    B = roots[len(roots) - (mB + j):]
    A = roots[:len(roots) - (mB + j)]
    if not A or not B or 3 * B[0] <= N // 4:
        raise Fail("frame: n too small")
    K = n - 4 * len(roots) - 1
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
    return N, K, A, B, j, runs


def walk(run):
    """windows from the bottom: four consecutive members, else four of the next five (one crumb skipped)"""
    i, ws, cr = 0, [], []
    while i < len(run):
        q = run[i:i + 4]
        if len(q) == 4 and q[0] + q[3] == q[1] + q[2]:
            ws.append(tuple(q))
            i += 4
            continue
        q5 = run[i:i + 5]
        for k in (1, 2, 3):
            if len(q5) == 5:
                w = q5[:k] + q5[k + 1:]
                if w[0] + w[3] == w[1] + w[2]:
                    ws.append(tuple(w))
                    cr.append(q5[k])
                    i += 5
                    break
        else:
            cr.append(run[i])
            i += 1
    return ws, cr


def cut(n, d):
    N, K, A, B, j, runs = frame(n, d)
    wins, crumbs = [], []
    for r in runs:
        w, c = walk(r)
        wins.append(w)
        crumbs += c
    return N, K, A, B, j, wins, sorted(crumbs)


def three_of(wO, wV):
    if len(wO) < 3 or len(wV) < 2:
        return None
    if (shape(wO[0]) == shape(wO[2]) == (2, 2, 2) and shape(wV[1]) == (4, 4, 4)
            and wO[0][0] + wO[2][0] == wV[1][0]):
        return 0, 2, 1
    return None


def build(n):
    dtray = 1
    N, K, A, B, j, wins, crumbs = cut(n, 1)
    if len(crumbs) > K + 1:
        dtray = 2
        N, K, A, B, j, wins, crumbs = cut(n, 2)
        if len(crumbs) > K + 1:
            raise Fail(f"tray: {len(crumbs)} crumbs for {K + 1} cells (d = 1 and 2)")
    if (K + 1 - len(crumbs)) % 4:
        raise Fail("tray: count")
    m = (K + 1 - len(crumbs)) // 4
    lhs, rhs = [], []

    def put(side, pairs):
        (lhs if side > 0 else rhs).extend(pairs)
    tray = list(crumbs)
    nc = len(tray)
    if sum(lv * e for lv, e in enumerate(tray)) % 2:
        for lv in range(nc - 2, -1, -1):
            if (tray[lv] - tray[lv + 1]) % 2:
                tray[lv], tray[lv + 1] = tray[lv + 1], tray[lv]
                break
        else:
            raise Fail("tray: odd charge and no swap")
    items = []
    T = 0
    put(+1, [(1, tray[0])])
    if SIGN_MODE == 'min':
        # signs of levels 1..nc-1 minimising |T| (bounded choice, at most 2^10; NOT a rule)
        best = None
        for mask in range(1 << (nc - 1)):
            t = sum((1 if mask >> (lv - 1) & 1 else -1) * lv * tray[lv] for lv in range(1, nc))
            if best is None or abs(t) < abs(best[0]):
                best = (t, mask)
        sg = {lv: (1 if best[1] >> (lv - 1) & 1 else -1) for lv in range(1, nc)}
    else:
        sg = {}
        rr = nc % 4
        for lv in range(1, nc):
            if rr == 3 and nc == 7 and lv < 7:
                sg[lv] = (0, 1, 1, 1, -1, 1, -1)[lv]
            elif rr == 3 and nc == 7:
                sg[lv] = (1, -1, -1, 1)[(lv - 7) % 4]
            elif lv < rr:
                sg[lv] = (1, 1, -1)[lv]
            else:
                sg[lv] = (1, -1, -1, 1)[(lv - rr) % 4]
    for lv in range(1, nc):
        put(sg[lv], [(2 ** lv, tray[lv])])
        T += sg[lv] * lv * tray[lv]
    # the m topmost windows of M (then V, O) go onto the free tray cells
    traywins = []
    pool = [wins[2], wins[1], wins[0]]
    for ws in pool:
        while len(traywins) < m and ws:
            traywins.append(ws.pop())
    if len(traywins) < m:
        raise Fail("tray: not enough windows")
    for t, w in enumerate(traywins):
        items.append((3 * w[3] - w[1] - 2 * w[2], 'traywin', (nc + 4 * t, w)))
    # ---- B-columns: blocks of four, + - - +
    wO, wV, wM, wF = wins
    need = len(B)
    groups, rest = [], []
    if need % 4:
        raise Fail("B-columns: not a multiple of four")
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
        elif kind == 'traywin':
            l0, (a, b, c, dd) = data
            put(side, [(2 ** l0, a), (2 ** (l0 + 3), dd)])
            put(-side, [(2 ** (l0 + 1), b), (2 ** (l0 + 2), c)])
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
    info = dict(n=n, d=dtray, m=m, K=K, j=j, A=len(A), B=len(B), groups=len(groups), crumbs=crumbs,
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
