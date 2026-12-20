"""Agent DS: candidate Q4 ("every column has four cells; every tile is one window"), exact test bed.

Frame (N = 2n):
  column 1          cells 1, 2, 4, 8
  A-columns         odd c, cells c, 2c, 4c, 8c
  B-columns         odd c, cells c, 2c, 3c, 4c      (the largest odd c <= N/4; all c with 8c > N,
                    and j more so that their number is a multiple of 4)
Every other number is an exponent: M (multiples of 16), strays 8c of the j extra B-columns,
V (= 2 mod 4, > N/2), O' (odd > N/4 except the cells 3c).
A *window* is four consecutive members a < b < c' < d of a run with a + d = b + c'.
  A-column, cells (c, 2c, 4c, 8c) <- (a+, b-, c'-, d+):   value 2^(g2 + 3 g3)   (256 for four
                                                           consecutive odd numbers)
  B-column, cells (c, 2c, 3c, 4c) <- (b-, c'-, a+, d+):   value 6^a * 2^(g1 + g2 + 2 g3)
  column 1, cells (1, 2, 4, 8)    <- (x+4, x+6, x, x+2):  2^(x+6) 4^x = 8^(x+2), value 1
B-columns take four consecutive windows of one run with sides + - - +  (both primes cancel:
a + a''' = a' + a'').  A-columns of one shape cancel in pairs; the bounded remainder is paid by
coins (other orders of a window of four consecutive odd numbers: 0, +-6, +-8, +-10).
No search.  Every violated obligation raises Fail.  The result is checked against the ORIGINAL
statement by build.verify (permutation of 1..2n, prime-by-prime equality).

This file: the class n = 0 (mod 16) only (all runs split into windows; no end game).
Usage:  q4.py N [--full]   |   q4.py LO HI [--step K]
"""
import sys
from build import Fail, verify


def windows_of(run, what):
    """cut a sorted run into windows of four; every window must be symmetric"""
    if len(run) % 4:
        raise Fail(f"{what}: {len(run)} members, not a multiple of 4")
    out = []
    for i in range(0, len(run), 4):
        a, b, c, d = run[i:i + 4]
        if a + d != b + c:
            raise Fail(f"{what}: window {run[i:i + 4]} is not symmetric")
        out.append((a, b, c, d))
    return out


def build_q4(n, ncoins=14):
    N = 2 * n
    if n % 16:
        raise Fail("q4.py handles n = 0 (mod 16) only")
    k = N // 8
    mB = k // 2                                   # odd c in (k, 2k]
    j = mB % 4                                    # 0 or 2 here
    if j not in (0, 2):
        raise Fail("j")
    odd = list(range(3, 2 * k + 1, 2))
    B = odd[len(odd) - (mB + j):]
    A = odd[:len(odd) - (mB + j)]
    if not A or 3 * B[0] <= N // 4:
        raise Fail("frame: the cells 3c are not exponents of the old kind (n too small)")
    bases = {1, 2, 4, 8}
    for c in A:
        bases |= {c, 2 * c, 4 * c, 8 * c}
    for c in B:
        bases |= {c, 2 * c, 3 * c, 4 * c}
    if len(bases) != n:
        raise Fail(f"frame: {len(bases)} bases")
    exps = [x for x in range(1, N + 1) if x not in bases]
    M = [x for x in exps if x % 8 == 0]           # multiples of 16 and the strays 8c
    V = [x for x in exps if x % 4 == 2]
    O = [x for x in exps if x % 2 == 1]
    if len(M) + len(V) + len(O) != n:
        raise Fail("frame: an exponent of an unexpected kind")
    fam = {'M': windows_of(M, 'M'), 'V': windows_of(V, 'V'), 'O': windows_of(O, 'O')}
    lhs, rhs = [], []

    def put(side, pairs):
        (lhs if side > 0 else rhs).extend(pairs)

    # ---- column 1: the top window of O, value 1
    a, b, c, d = fam['O'].pop()
    if (b - a, c - b, d - c) != (2, 2, 2):
        raise Fail("column 1: the top window is not four consecutive odd numbers")
    put(+1, [(1, c), (2, d), (4, a)])
    put(-1, [(8, b)])
    # ---- B-columns: blocks of four consecutive windows of one run, sides + - - +
    def shape(w):
        return (w[1] - w[0], w[2] - w[1], w[3] - w[2])
    need = len(B)
    blocks = []
    order = []                                    # windows not given to B, per family
    rest = {}
    for name in ('O', 'V', 'M'):
        ws = fam[name]
        i = 0
        keep = []
        while i < len(ws):
            blk = ws[i:i + 4]
            ok = (need >= 4 and len(blk) == 4 and len({shape(w) for w in blk}) == 1
                  and blk[1][0] - blk[0][0] == blk[3][0] - blk[2][0])
            if ok and name == 'O' and shape(blk[0]) == (2, 2, 2) and len(keep) < 2 * ncoins:
                ok = False                        # keep the lowest windows of consecutive odd numbers as coins
            if ok:
                blocks.append(blk)
                need -= 4
                i += 4
            else:
                keep.append(ws[i])
                i += 1
        rest[name] = keep
    if need:
        raise Fail(f"B-columns: {need} columns without a block")
    bi = 0
    ch2 = ch3 = 0
    for blk in blocks:
        for w, eps in zip(blk, (+1, -1, -1, +1)):
            c0 = B[bi]
            bi += 1
            a, b, c, d = w
            put(eps, [(3 * c0, a), (4 * c0, d)])
            put(-eps, [(c0, b), (2 * c0, c)])
            ch3 += eps * a
            ch2 += eps * (2 * d - c)
    if ch2 or ch3:
        raise Fail("B-columns: a block does not cancel")
    # ---- A-columns: equal shapes cancel in pairs; coins pay the rest
    allw = rest['O'] + rest['V'] + rest['M']
    if len(allw) != len(A):
        raise Fail(f"A-columns: {len(A)} columns, {len(allw)} windows")
    coins = [w for w in rest['O'] if shape(w) == (2, 2, 2)][:ncoins]
    if len(coins) < ncoins:
        raise Fail("A-columns: not enough coins")
    plain = [w for w in allw if w not in set(coins)]
    plain.sort(key=lambda w: -(w[2] - w[1] + 3 * (w[3] - w[2])))
    r = 0
    items = []
    for w in plain:
        D = (w[2] - w[1]) + 3 * (w[3] - w[2])
        side = -1 if r > 0 else +1
        r += side * D
        items.append((w, side, 'plain'))
    if r % 2 or abs(r) > 10 * ncoins:
        raise Fail(f"A-columns: remainder {r} out of the coins' reach")
    rem = -r

    def reach(v, kk):
        return v % 2 == 0 and abs(v) <= 10 * kk and not (kk == 1 and abs(v) in (2, 4)) and not (kk == 0 and v)
    coin_items = []
    for idx, w in enumerate(coins):
        left = len(coins) - idx - 1
        for cand in (10, -10, 8, -8, 6, -6, 0):
            if reach(rem - cand, left):
                break
        else:
            raise Fail("coins: unreachable")
        coin_items.append((w, cand))
        rem -= cand
    if rem:
        raise Fail("coins: remainder")
    ai = 0
    tot = 0
    for w, side, _ in items:
        c0 = A[ai]
        ai += 1
        a, b, c, d = w
        put(side, [(c0, a), (8 * c0, d)])
        put(-side, [(2 * c0, b), (4 * c0, c)])
        tot += side * (-b - 2 * c + 3 * d)
    for w, cand in coin_items:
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
        tot += side * D
    if tot:
        raise Fail("A-columns: torque")
    info = dict(n=n, N=N, k=k, A=len(A), B=len(B), j=j, windows={x: len(fam[x]) + (1 if x == 'O' else 0) for x in fam},
                blocks=len(blocks), plain=len(plain), remainder=r, coins=len(coins))
    return lhs, rhs, info


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:] if x.isdigit()]
    step = 1
    if '--step' in sys.argv:
        step = int(sys.argv[sys.argv.index('--step') + 1])
        args = args[:2]
    if len(args) == 1:
        n = args[0]
        lhs, rhs, info = build_q4(n)
        print(info)
        print("exact check against the original statement:", "OK" if verify(n, lhs, rhs, big=n <= 3000) else "FAILED")
        if '--full' in sys.argv:
            print("LHS:", " ".join(f"{a}^{b}" for a, b in sorted(lhs)))
            print("RHS:", " ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    else:
        lo, hi = args
        fails, cnt, tried = [], 0, 0
        for n in range(lo, hi + 1, step):
            if n % 16:
                continue
            tried += 1
            try:
                lhs, rhs, info = build_q4(n)
                if not verify(n, lhs, rhs):
                    raise Fail("CHECK FAILED")
                cnt += 1
            except Fail as ex:
                fails.append(n)
                if '-q' not in sys.argv:
                    print(n, "FAIL:", ex)
        print(f"range {lo}..{hi} step {step}, n = 0 mod 16: {tried} values, {cnt} ok, {len(fails)} failures; "
              f"last failure {fails[-1] if fails else None}; COMPLETED")
