"""Agent K (adjustment 6): the COIN GRID construction, as a deterministic builder with no search.

Frame (verified, LN): bases = cells of the columns k (odd, 4k <= N = 2n); exponents = O (odd numbers
in (N/4, N]) and V = 2S; a partition of the exponents into zero-sum tiles that stack on the
columns with total torque 0, plus valid pieces of excess 0, is a solution.

Coin grid: every tile comes from WHOLE COINS (four consecutive members of a ladder), so that
what is left is whole coins (quads of torque 0), and every family is linear, so that the torques
cancel inside the family (triples and sixes in pairs, fives in fours, signs + - - +).

  pieces and seam (one rule for all n; the class enters only through |O| and |S| mod 4)
      n = 1 mod 4: p^2 (odd square near 0.9 N) leaves O and becomes a base;
      n = 2 mod 4: 2 becomes the exponent of 4 (4^2: excess 4, paid by two coins, 6 - 10);
      loose exponent 1^z, z = top of V, iff |O| - |S| is odd (n = 1, 2, 3 mod 4);
      trims   (q^2)^e = q^(2e), e = sigma + 2i, i < d, d = |O| mod 4: the bottoms of both ladders
              (q = 3, 5, 7; for n = 1 mod 4 the first q is p and d >= 1);
      bottom six: if V then has 2 mod 4 members, the bottom O-coin {x..x+6} with {2x, 2x+4}
              is a six of torque 0.
  trades (so that F = 0 mod 4 and H = 0 mod 2; then T = 0 mod 4 follows from the count)
      b = (-F0) mod 4 columns of usable height 0 mod 4, >= 8, take 3 + 5 (+ quads) instead of quads
      a = H0 mod 2 columns of usable height 2 mod 4 take 3 + 3 instead of a six
  triples  x_i + y_i = w_i :  x_i = a0 + 2i, y_i = x_i + Delta, w_i = 2 a0 + Delta + 4i  (i < T),
           Delta = 2T rounded up to a multiple of 16          [2 + 2 = 4]
  fives    a_i + b_i + c_i = d_i + w_i, five runs of length F  [2 + 2 + 2 = 2 + 4]
  sixes    pairs: one V-coin (from the bottom of V) and two O-coins (from the top of O)
  quads    every remaining maximal run is cut into coins (its length is 0 mod 4 or the builder fails)

Nothing is searched; a violated obligation raises Fail.  The result is checked against the
ORIGINAL statement by `verify` (copied from Agent N's build.py: 1..2n each once, prime-by-prime
equality of the two products).

Usage:  coins.py N            build n = N, verify, print a summary
        coins.py LO HI [-q]   sweep
"""
import sys
from math import isqrt


class Fail(Exception):
    pass


def oddpart(x):
    while x % 2 == 0:
        x //= 2
    return x


def runs_of(xs, step):
    xs = sorted(xs)
    out = []
    for x in xs:
        if out and x == out[-1][1] + step:
            out[-1][1] = x
        else:
            out.append([x, x])
    return [tuple(r) for r in out]


def torque(tile):
    return sum(j * s * e for j, (e, s) in enumerate(tile))


def build(n, sq_frac=(9, 10)):
    N = 2 * n
    r16 = n % 16
    r = n % 4
    cols = {}
    for k in range(1, N // 4 + 1, 2):
        col = []
        x = k
        while x <= N:
            col.append(x)
            x *= 2
        cols[k] = col
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    O = set(range(sigma, N, 2))
    V = set(range(2 * sigma, 2 * tau + 1, 4))
    freeO, freeV = set(O), set(V)
    fixed = []                       # pairs outside the tiles: (base, exponent, side)
    info = dict(n=n, N=N, r16=r16, sigma=sigma, tau=tau)

    def drop_bottom(k, cell):
        if k not in cols or not cols[k] or cols[k][0] != cell:
            raise Fail(f"trim: cell {cell} is not the bottom of column {k}")
        cols[k] = cols[k][1:]

    # ---------------- pieces
    p = None
    qs = []
    excess = 0                       # 2-adic excess of the pieces (left minus right)
    if r == 1:
        p = isqrt(N * sq_frac[0] // sq_frac[1])
        if p % 2 == 0:
            p -= 1                   # largest odd p with p^2 <= (9/10) N
        if p * p not in freeO:
            raise Fail("square: p^2 is not an odd exponent")
        freeO.discard(p * p)
        qs.append(p)
    z = None
    if (len(freeO) - len(freeV)) % 2:
        z = 2 * tau                  # the loose exponent: the top of V, on the cell 1
        freeV.discard(z)
        drop_bottom(1, 1)
        fixed.append((1, z, +1))
    if r == 2:
        if z is None:
            raise Fail("class 2 without a loose exponent")
        drop_bottom(1, 2)            # 2 is an exponent ...
        drop_bottom(1, 4)            # ... of 4
        fixed.append((4, 2, +1))
        excess = 4
    d = len(freeO) % 4
    if r == 1 and d == 0:
        d = 4
    for q in (3, 5, 7):
        if len(qs) < d and q != p:
            qs.append(q)
    if len(qs) < d:
        raise Fail("trim: not enough trim columns")
    for i, q in enumerate(qs[:d]):
        e = sigma + 2 * i
        if e not in freeO or 2 * e not in freeV:
            raise Fail("trim: bottom pair not available")
        freeO.discard(e)
        freeV.discard(2 * e)
        fixed.append((q * q, e, +1))
        fixed.append((q, 2 * e, -1))
        drop_bottom(q, q)
        if q != p:
            drop_bottom(q * q, q * q)
    s6 = 0
    if len(freeV) % 4 == 2:
        s6 = 1
    info.update(p=p, z=z, qs=qs[:d], d=d, s6=s6)
    L = {k: len(c) for k, c in cols.items()}
    if min(L.values()) < 3:
        raise Fail("a column has fewer than 3 usable cells")
    if len(freeO) % 4 or (len(freeV) - 2 * s6) % 4:
        raise Fail(f"ladders: |O| = {len(freeO)} mod 4, |V| = {len(freeV)} mod 4 after the pieces")
    # ---------------- demand and trades
    T0 = sum(1 for k in L if L[k] % 4 == 3)
    F0 = sum(1 for k in L if L[k] % 4 == 1)
    H0 = sum(1 for k in L if L[k] % 4 == 2)
    a_tr = (H0 - s6) % 2
    b_tr = (-F0) % 4
    six_cols = sorted((k for k in L if L[k] % 4 == 2), key=lambda k: (L[k], -k))[:a_tr]
    five_cols = sorted((k for k in L if L[k] % 4 == 0 and L[k] >= 8), key=lambda k: (L[k], -k))[:b_tr]
    if len(five_cols) < b_tr:
        raise Fail(f"trades: need {b_tr} columns of usable height 0 mod 4, >= 8; have {len(five_cols)}")
    T, F, H = T0 + 2 * a_tr + b_tr, F0 + b_tr, H0 - a_tr - s6     # the families
    info.update(T0=T0, F0=F0, H0=H0, a_tr=a_tr, b_tr=b_tr, T=T, F=F, H=H)
    if T % 4 or F % 4 or H % 2:
        raise Fail(f"counts after trades: T={T} F={F} H={H}")

    def take(xs, what):
        for x in xs:
            S = freeO if x % 2 else freeV
            if x not in S:
                raise Fail(f"{what}: {x} is not available")
            S.discard(x)

    # ---------------- bottom six (torque 0)
    sixes0 = []
    if s6:
        if not freeO:
            raise Fail("bottom six: no coin")
        x = min(freeO)
        take([x, x + 2, x + 4, x + 6, 2 * x, 2 * x + 4], "bottom six")
        sixes0.append([(x + 4, +1), (x + 2, -1), (x, +1), (x + 6, -1), (2 * x, -1), (2 * x + 4, +1)])
        if torque(sixes0[0]):
            raise Fail("bottom six: torque")
    # ---------------- triples: 2 + 2 = 4
    if not freeO or not freeV:
        raise Fail("ladders: nothing left")
    a0 = min(freeO)
    b0 = min(freeV)
    Delta = 2 * T
    while (Delta + 2 * a0 - b0) % 16:
        Delta += 8
        if Delta > 2 * T + 8:
            raise Fail("grids: the bottoms of the two ladders do not fit")
    triples = []
    for i in range(T):
        x = a0 + 2 * i
        y = x + Delta
        take([x, y, x + y], "triple")
        triples.append([(x, +1), (x + y, -1), (y, +1)])          # torque y - x = Delta
    # ---------------- fives: 2 + 2 + 2 = 2 + 4
    E = a0 + Delta + 2 * T
    om = 2 * a0 + Delta + 4 * T
    al, be, ga = E, E + 2 * F, E + 4 * F
    de = al + be + ga - om
    fives = []
    for i in range(F):
        a, b, c, dd, w = al + 2 * i, be + 2 * i, ga + 2 * i, de + 2 * i, om + 4 * i
        take([a, b, c, dd, w], "five")
        fives.append([(a, +1), (dd, -1), (b, +1), (w, -1), (c, +1)])
    # ---------------- coins of what is left
    def coins(S, step, what):
        out = []
        for lo, hi in runs_of(S, step):
            length = (hi - lo) // step + 1
            if length % 4:
                raise Fail(f"{what}: free run [{lo}..{hi}] has length {length}, not 0 mod 4")
            out += [lo + 4 * step * i for i in range(length // 4)]
        return out
    Oc = coins(freeO, 2, "O")
    Vc = coins(freeV, 4, "V")
    info.update(Delta=Delta, Ocoins=len(Oc), Vcoins=len(Vc))
    # ---------------- sixes: pairs, V-coins from the bottom, O-coins from the top
    if len(Vc) < H // 2 or len(Oc) < H:
        raise Fail("sixes: not enough coins")
    sixes = []

    def six(w, x, y):
        return [(w, -1), (w + 4, +1), (x + 2, -1), (x, +1), (y + 2, -1), (y, +1)]   # torque w+x+y-8
    for j in range(H // 2):
        w = Vc[j]
        X, Y = Oc[-1 - 2 * j], Oc[-2 - 2 * j]
        sixes.append(six(w, X + 4, Y + 4))
        sixes.append(six(w + 8, X, Y))
    Vc = Vc[H // 2:]
    Oc = Oc[:len(Oc) - H]
    quads = [[(x + 2, -1), (x, +1), (x + 6, +1), (x + 4, -1)] for x in Oc]
    quads += [[(w + 4, -1), (w, +1), (w + 12, +1), (w + 8, -1)] for w in Vc]
    if excess:                       # class 2: 4^2 has excess 4; two O-coins pay 6 - 10
        if excess != 4 or len(Oc) < 2:
            raise Fail("purse: two O-coins needed")
        x, y = Oc[0], Oc[1]
        quads[0] = [(x + 4, -1), (x, +1), (x + 6, +1), (x + 2, -1)]          # torque 6
        quads[1] = [(y, -1), (y + 4, +1), (y + 2, +1), (y + 6, -1)]          # torque -10
    # ---------------- signs: the torques cancel inside each family
    sgn3 = [(+1, -1)[i % 2] for i in range(T)]
    sgn5 = [(+1, -1, -1, +1)[i % 4] for i in range(F)]
    sgn6 = [(+1, -1)[i % 2] for i in range(H)]
    tot = (sum(s * torque(t) for s, t in zip(sgn3, triples)) + sum(s * torque(t) for s, t in zip(sgn5, fives))
           + sum(s * torque(t) for s, t in zip(sgn6, sixes)) + sum(torque(t) for t in quads) + excess)
    if tot:
        raise Fail(f"balance: total torque {tot}")
    # ---------------- packing: head by usable height mod 4 (with the trades), then quads
    pool = {3: list(zip(triples, sgn3)), 1: list(zip(fives, sgn5)),
            2: list(zip(sixes, sgn6)) + [(t, +1) for t in sixes0]}
    qi = 0
    items = []
    for k in sorted(L, key=lambda k: (-L[k], k)):
        heads = []
        if k in six_cols:
            heads = [3, 3]
        elif k in five_cols:
            heads = [3, 1]
        elif L[k] % 4:
            heads = [L[k] % 4]
        pos = 0
        for hkind in heads:
            if not pool[hkind]:
                raise Fail("packing: head tiles exhausted")
            tile, s = pool[hkind].pop()
            items.append((k, pos, tile, s))
            pos += len(tile)
        while pos < L[k]:
            if qi >= len(quads):
                raise Fail("packing: quads exhausted")
            items.append((k, pos, quads[qi], +1))
            qi += 1
            pos += 4
        if pos != L[k]:
            raise Fail("packing: column overfull")
    if qi != len(quads) or any(pool.values()):
        raise Fail("packing: tiles left over")
    lhs, rhs = [], []
    for base, e, side in fixed:
        (lhs if side > 0 else rhs).append((base, e))
    for k, pos, tile, s in items:
        col = cols[k]
        for jj, (e, sg) in enumerate(tile):
            (lhs if sg * s > 0 else rhs).append((col[pos + jj], e))
    info.update(quads=len(quads))
    return lhs, rhs, info


def verify(n, lhs, rhs, big=False):
    """The original statement: 1..2n used exactly once; prod a^b equal on the two sides.
    (Agent N's verifier, unchanged.)"""
    flat = sorted([x for pr in lhs + rhs for x in pr])
    if flat != list(range(1, 2 * n + 1)):
        return False
    if len(lhs) + len(rhs) != n:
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
    args = [int(x) for x in sys.argv[1:] if not x.startswith('-')]
    flags = [x for x in sys.argv[1:] if x.startswith('-')]
    if len(args) == 1:
        n = args[0]
        lhs, rhs, info = build(n)
        ok = verify(n, lhs, rhs, big=n <= 400)
        print(info)
        print("exact check against the original statement:", "OK" if ok else "FAILED")
        if '--full' in flags:
            print("LHS:", " ".join(f"{a}^{b}" for a, b in sorted(lhs)))
            print("RHS:", " ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    else:
        lo, hi = args[0], args[1]
        fails = {}
        okc = {}
        last_fail = {}
        for n in range(lo, hi + 1):
            c = n % 16
            try:
                lhs, rhs, info = build(n)
                if not verify(n, lhs, rhs):
                    raise Fail("CHECK FAILED")
                okc[c] = okc.get(c, 0) + 1
            except Fail as ex:
                key = str(ex).split(':')[0]
                fails.setdefault(c, {}).setdefault(key, []).append(n)
                last_fail[c] = n
                if '-q' not in flags:
                    print(n, c, "FAIL", ex, flush=True)
        print(f"range {lo}..{hi}")
        for c in range(16):
            fs = fails.get(c, {})
            print(f"  class {c:2d}: ok {okc.get(c, 0):5d}; last failure {last_fail.get(c)}; " +
                  "; ".join(f"{k}: {len(v)} (max {max(v)})" for k, v in fs.items()))
        print("completed")
