"""Agent A2 (adjustment 6): ANTIPODE + FREE COLUMN, one class-free construction.
Deterministic builder, no search, no fallback; a violated obligation raises Fail.  The result is
checked against the ORIGINAL statement by build_n.verify (1..2n once; prime-by-prime equality).

Only d = #cells - #exponents in {-1, 0, +1} is used (n mod 4 = 1: -1; n mod 4 = 2: +1).

  board     columns m >= 3 used in full; column 1 = 1, 2, ..., 2^t is free (crumbs).
            d = +1: the cell 2^t is an exponent (a crumb).
            d = -1: square (p^2)^n = p^(2n), p the largest odd number with p^2 <= 3n/2
                    (Agent C's form, the one in FC.solution_of_crumbs); column p starts at 2p.
                    (--sigma: K's form (p^2)^sigma = p^(2 sigma), p^2 the largest odd square < N.)
  antipodes the odd exponents o_0 = least remaining, ..., N-1 (one arithmetic progression; a hole
            at p^2 is allowed).  If the progression has odd length its top N-1 is left free.
            Pair from the outside in: {x, C - x}, C = o_0 + top.  Differences: the numbers
            = 2 mod 4 up to D0, each once.
  demand    T, F, H = columns m >= 3 with usable height 3, 1, 2 mod 4.
  diagonal  x + v = C - x for each even exponent v = (difference of an intact pair), outermost
            first; at most T of them.  Order (C-x, v, x): torque C (constant).
  loaded    the top small numbers x (x in S) whose pair is intact and double free:
            fives  {2x, C-x || x, y, C-y}  (y = the innermost intact pairs above S),
            sixes  {2x, C-x, y || x, C-y, 2y} (x, y consecutive loaded numbers).
  slide     the k = T - a missing triples: one small slide x + (x+D) = 2x + D, D = 2k rounded up
            to a multiple of 4, x = x0, x0+2, ..., the y-run ending just below the loaded numbers
            (at tau if there are none).  Order (x, 2x+D, x+D): torque D (constant).
            (--scan: minimal triples x + (x+4) = 2(x+2), x scanning down, torque 4;
             --blocks: the same in blocks of four.  Same threshold, but many V-runs.)
  closure   every number not used is free (a broken pair's widow too); free runs are cut into
            coins from the bottom; the rest of a run (<= 3): two form a domino, dominoes of one
            ladder pair into quads, the odd one out and singles are crumbs (C's / K's rule).
            Crumbs on column 1, largest on the cell 1, sides alternating; then coins.
  signs     every family (diagonal, minimal, fives, sixes) + - - + (a linear family cancels in
            each foursome); domino quads + -; coins torque 0.
  change    R = remainder.  notes: round(R / 2C) diagonal triples change side (|R| <= C);
            re-orders: j diagonal triples (j = R mod 2, or the next j of that parity that brings
            R into coin range) go from (C-x, v, x) to (C-x, x, v)  [torque 2C - 3x, so the change
            is C - 3x, odd, in about (N/8, N/2)], each chosen with the nearest x;
            coins in the orders 10, 8, 6 pay the rest.

Usage:  antipode_fc.py N [--full]       build, verify, summary
        antipode_fc.py LO HI [-q] [STEP] sweep
"""
import sys
from math import isqrt
from build_n import Fail, verify, torque


def runs_of(xs, step):
    out = []
    for x in sorted(xs):
        if out and x == out[-1][1] + step:
            out[-1][1] = x
        else:
            out.append([x, x])
    return [tuple(r) for r in out]


def build(n, blocks=False, oppose=False, sq_sigma=False, slide=True):
    N = 2 * n
    r = n % 4
    cols = {}
    for k in range(1, N // 4 + 1, 2):
        col, x = [], k
        while x <= N:
            col.append(x)
            x *= 2
        cols[k] = col
    if N < 8:
        raise Fail("board: no column 1")
    O = [x for x in range(1, N + 1, 2) if 4 * x > N]
    sigma = O[0]
    tau = max(x for x in O if 2 * x <= N)
    freeO = set(O)
    freeV = set(range(2 * sigma, 2 * tau + 1, 4))
    fixed, crumbs = [], []
    info = dict(n=n, N=N)
    p = None
    # ---------------- the count
    if r == 2:
        crumbs.append(cols[1].pop())
    if r == 1:
        if sq_sigma:                       # K's square (p^2)^sigma = p^(2 sigma), p^2 < N
            p = isqrt(N - 1)
            e = sigma
        else:                              # C's square (p^2)^n = p^(2n), p^2 <= 3n/2 (FC.solution_of_crumbs)
            p = isqrt(3 * n // 2)
            e = n
        p -= 1 - p % 2
        if p < 3 or p not in cols or len(cols[p]) < 4 or p * p not in freeO or p * p == e:
            raise Fail("square: no room for p")
        freeO -= {p * p, e}
        freeV.discard(2 * e)
        fixed += [(p * p, e, +1), (p, 2 * e, -1)]
        cols[p] = cols[p][1:]
    L = {k: len(c) for k, c in cols.items() if k >= 3}
    if not L or min(L.values()) < 3:
        raise Fail("board: a column has fewer than 3 usable cells")
    T = sum(1 for k in L if L[k] % 4 == 3)
    F = sum(1 for k in L if L[k] % 4 == 1)
    H = sum(1 for k in L if L[k] % 4 == 2)

    def take(xs, what):
        for x in xs:
            S = freeO if x % 2 else freeV
            if x not in S:
                raise Fail(f"{what}: {x} is not available")
            S.discard(x)

    # ---------------- antipodes
    o0 = min(freeO)
    top = N - 1
    if ((top - o0) // 2 + 1) % 2:
        top -= 2                           # odd progression: N-1 stays free
    C = o0 + top
    P = ((top - o0) // 2 + 1) // 2
    pairs = [(o0 + 2 * i, C - o0 - 2 * i) for i in range(P)]   # outermost first
    intact = lambda x: x in freeO and C - x in freeO
    info.update(C=C, T=T, F=F, H=H, p=p)
    # ---------------- diagonal
    diag = []
    for x, xb in pairs:
        if len(diag) == T:
            break
        v = xb - x
        if v in freeV and intact(x):
            take([x, xb, v], "diagonal")
            diag.append((x, v, xb))
    a = len(diag)
    # ---------------- loaded pairs: fives and sixes
    Sset = [x for x in range(tau, sigma - 1, -2)]
    loaded = []
    for x in Sset:
        if len(loaded) == F + 2 * H:
            break
        if intact(x) and 2 * x in freeV:
            loaded.append(x)
    if len(loaded) < F + 2 * H:
        raise Fail("loaded: not enough small numbers with a free double")
    for x in loaded:
        take([x, C - x, 2 * x], "loaded")
    plain = []
    y = tau + 2
    while len(plain) < F:
        if 2 * y > C:
            raise Fail("fives: no plain pair above S")
        if intact(y):
            plain.append(y)
            take([y, C - y], "plain")
        y += 2
    fives, sixes = [], []
    for i in range(F):
        x, y = loaded[i], plain[i]
        fives.append([(2 * x, +1), (C - x, +1), (x, -1), (y, -1), (C - y, -1)])
    for j in range(H):
        x, y = loaded[F + 2 * j], loaded[F + 2 * j + 1]
        sixes.append([(2 * x, +1), (C - x, +1), (y, +1), (x, -1), (C - y, -1), (2 * y, -1)])
    # ---------------- minimal triples x + (x+4) = 2(x+2), blocks of four below the loaded zone
    k = T - a
    mins = []
    z = (loaded[-1] if loaded else tau + 2) - 2
    if slide and k > 0:                # variant: the missing triples as one small slide x + (x+D) = 2x+D
        D = 4 * ((k + 1) // 2)
        top = z if loaded else tau
        x0 = top - 2 * (k - 1) - D
        if x0 < sigma:
            raise Fail("minimal: no room")
        for i in range(k):
            x = x0 + 2 * i
            take([x, x + D, 2 * x + D], "minimal")
            mins.append([(x, +1), (2 * x + D, -1), (x + D, +1)])       # torque D
    x = z + 2 if loaded else tau
    while not blocks and not slide and len(mins) < k:      # variant: one triple at a time, the highest free x
        if x < sigma:
            raise Fail("minimal: no room")
        if x in freeO and x + 4 in freeO and 2 * x + 4 in freeV:
            take([x, x + 4, 2 * x + 4], "minimal")
            mins.append([(x, +1), (2 * x + 4, -1), (x + 4, +1)])
        x -= 2
    while blocks and len(mins) < k:
        # the next block x = z-6 .. z of free small numbers whose middle doubles are free
        x = z - 6
        if x < sigma:
            raise Fail("minimal: no room")
        blk = [x, x + 2, x + 4, x + 6]
        need = 2 if k - len(mins) >= 2 else 1
        ok = all(b in freeO for b in blk[:2 + need]) and 2 * (x + 2) in freeV and (need == 1 or 2 * (x + 4) in freeV)
        if ok:
            take([x, x + 4, 2 * x + 4], "minimal")
            mins.append([(x, +1), (2 * x + 4, -1), (x + 4, +1)])
            if need == 2:
                take([x + 2, x + 6, 2 * x + 8], "minimal")
                mins.append([(x + 2, +1), (2 * x + 8, -1), (x + 6, +1)])
        z -= 8
    # ---------------- closure: coins, dominoes, crumbs
    quads, dquads = [], []
    for Sx, step in ((freeO, 2), (freeV, 4)):
        doms = []
        for lo, hi in runs_of(Sx, step):
            length = (hi - lo) // step + 1
            for i in range(length // 4):
                x = lo + 4 * step * i
                quads.append([(x + step, -1), (x, +1), (x + 3 * step, +1), (x + 2 * step, -1)])
            rest = [lo + step * i for i in range(4 * (length // 4), length)]
            if len(rest) >= 2:
                doms.append(rest[0])
                rest = rest[2:]
            crumbs += rest
        for i in range(0, len(doms) - 1, 2):
            x, y = doms[i], doms[i + 1]
            dquads.append([(x + step, -1), (x, +1), (y + step, +1), (y, -1)])
        if len(doms) % 2:
            crumbs += [doms[-1], doms[-1] + step]
    crumbs.sort(reverse=True)
    col1 = cols[1]
    if len(crumbs) > len(col1) or (len(col1) - len(crumbs)) % 4:
        raise Fail(f"crumbs: {len(crumbs)} crumbs, column 1 has {len(col1)} cells")
    csign = [(+1, -1)[j % 2] for j in range(len(crumbs))]
    Ecr = sum(s * j * e for j, (e, s) in enumerate(zip(crumbs, csign)))
    # ---------------- signs
    pat = lambda m: [(+1, -1, -1, +1)[i % 4] for i in range(m)]
    diagT = [[(xb, -1), (v, +1), (x, +1)] for x, v, xb in diag]          # torque C
    sg = dict(d=pat(a), m=pat(len(mins)), f=pat(F), s=pat(H), q=[+1] * len(quads),
              dq=[(+1, -1)[i % 2] for i in range(len(dquads))])
    fam = dict(d=diagT, m=mins, f=fives, s=sixes, q=quads, dq=dquads)

    def total():
        return sum(s * torque(t) for key in fam for s, t in zip(sg[key], fam[key])) + Ecr
    if oppose and (total() - Ecr) * Ecr > 0:       # option: the crumbs start on the lighter side
        csign = [-c for c in csign]
        Ecr = -Ecr
    R0 = R = total()
    # ---------------- change: notes
    notes = (abs(R) + C) // (2 * C)
    want = +1 if R > 0 else -1
    idx = [i for i in range(a) if sg['d'][i] == want][:notes]
    if len(idx) < notes:
        raise Fail("change: notes")
    for i in idx:
        sg['d'][i] = -want
    R = total()
    # ---------------- change: re-ordered diagonal triples (torque C -> 2C - 3x)
    cap = 10 * sum(1 for t in quads if t[0][0] % 2)
    used = set()
    reorders = 0
    while R % 2 or abs(R) > cap - 10:
        s = -1 if R > 0 else +1          # a triple of sign s changes by s*(C - 3x)
        best = None
        for i, (x, v, xb) in enumerate(diag):
            if i in used or sg['d'][i] != s:
                continue
            Rn = R + s * (C - 3 * x)
            if best is None or abs(Rn) < abs(best[0]):
                best = (Rn, i)
        if best is None or reorders >= 4:
            raise Fail(f"change: re-orders R={R} C={C} cap={cap} a={a} k={len(mins)} crumbs={len(crumbs)} R0={R0}")
        Rn, i = best
        x, v, xb = diag[i]
        diagT[i] = [(xb, -1), (x, +1), (v, +1)]                         # torque 2C - 3x
        used.add(i)
        reorders += 1
        R = total()
        if R != Rn:
            raise Fail("change: internal")
    # ---------------- change: coins
    ncoin = 0
    if R:
        s = -1 if R > 0 else +1
        A = abs(R)
        orders = [10] * (A // 10) + {0: [], 2: [8, -6], 4: [10, -6], 6: [6], 8: [8]}[A % 10]
        oc = [i for i, t in enumerate(quads) if t[0][0] % 2]
        if len(orders) > len(oc):
            raise Fail("change: coins")
        for i, o in zip(oc, orders):
            x = quads[i][1][0]
            quads[i] = {10: [(x, +1), (x + 4, -1), (x + 2, -1), (x + 6, +1)],
                        8: [(x, +1), (x + 2, -1), (x + 4, -1), (x + 6, +1)],
                        6: [(x + 4, -1), (x, +1), (x + 6, +1), (x + 2, -1)]}[abs(o)]
            sg['q'][i] = s if o > 0 else -s
        ncoin = len(orders)
        R = total()
    if R:
        raise Fail(f"change: remainder {R}")
    info.update(a=a, minimal=len(mins), crumbs=len(crumbs), R0=R0, notes=notes,
                reorders=reorders, coins_used=ncoin, coins=len(quads), dquads=len(dquads),
                tray=[(c, e * s) for c, e, s in zip(col1, crumbs, csign)])
    # ---------------- packing
    pool = {3: list(zip(diagT + mins, sg['d'] + sg['m'])), 1: list(zip(fives, sg['f'])),
            2: list(zip(sixes, sg['s']))}
    allq = list(zip(quads, sg['q'])) + list(zip(dquads, sg['dq']))
    qi, items = 0, []
    for kk in sorted(L, key=lambda kk: (-L[kk], kk)):
        pos = 0
        if L[kk] % 4:
            if not pool[L[kk] % 4]:
                raise Fail("packing: heads")
            tile, s = pool[L[kk] % 4].pop()
            items.append((kk, pos, tile, s))
            pos += len(tile)
        while pos < L[kk]:
            if qi >= len(allq):
                raise Fail("packing: quads exhausted")
            items.append((kk, pos, allq[qi][0], allq[qi][1]))
            qi += 1
            pos += 4
    for j, (e, s) in enumerate(zip(crumbs, csign)):
        fixed.append((col1[j], e, s))
    pos = len(crumbs)
    while pos < len(col1):
        if qi >= len(allq):
            raise Fail("packing: quads exhausted")
        items.append((1, pos, allq[qi][0], allq[qi][1]))
        qi += 1
        pos += 4
    if qi != len(allq) or any(pool.values()):
        raise Fail("packing: tiles left over")
    lhs, rhs = [], []
    for base, e, side in fixed:
        (lhs if side > 0 else rhs).append((base, e))
    for kk, pos, tile, s in items:
        col = cols[kk]
        for jj, (e, sgn) in enumerate(tile):
            (lhs if sgn * s > 0 else rhs).append((col[pos + jj], e))
    return lhs, rhs, info


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:] if not x.startswith('-')]
    flags = [x for x in sys.argv[1:] if x.startswith('-')]
    if len(args) == 1:
        n = args[0]
        lhs, rhs, info = build(n, '--blocks' in flags, '--oppose' in flags, '--sigma' in flags, not ('--scan' in flags or '--blocks' in flags))
        ok = verify(n, lhs, rhs, big=n <= 400)
        print(info)
        print("exact check against the original statement:", "OK" if ok else "FAILED")
        if '--full' in flags:
            print("LHS:", " ".join(f"{a}^{b}" for a, b in sorted(lhs)))
            print("RHS:", " ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    else:
        lo, hi = args[0], args[1]
        step = args[2] if len(args) > 2 else 1
        fails, nok, last, tot = {}, 0, None, 0
        mx = dict(crumbs=0, reorders=0, coins_used=0, minimal=0)
        for n in range(lo, hi + 1, step):
            tot += 1
            try:
                lhs, rhs, info = build(n, '--blocks' in flags, '--oppose' in flags, '--sigma' in flags, not ('--scan' in flags or '--blocks' in flags))
                if not verify(n, lhs, rhs):
                    raise Fail("CHECK FAILED")
                nok += 1
                for kk in mx:
                    mx[kk] = max(mx[kk], info[kk])
            except Fail as ex:
                key = str(ex).split(':')[0] + ':' + str(ex).split(':')[1][:12] if ':' in str(ex) else str(ex)
                fails.setdefault(key, []).append(n)
                last = n
                if '-q' not in flags:
                    print(n, "FAIL", ex, flush=True)
        print(f"range {lo}..{hi} step {step}: {nok} ok, {tot - nok} failures; last failure {last}")
        for key, v in fails.items():
            print(f"  {key}: {len(v)} (max {max(v)})")
        print("  maxima:", mx)
        print("completed")
