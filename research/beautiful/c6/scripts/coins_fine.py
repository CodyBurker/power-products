"""Agent C2 (adjustment 6): K's COINS + CRUMBS + CHANGE with C's FINE WEIGHT (coins_fine.py).
Copied from K's coins_fc.py (branch exp/adj6-k-coins, commit fe4ce33); changes, all marked "C2":
  * fine weight: v = the largest member of V with v + 4 < N; the four exponents v-1, v, v+1, v+3
    are taken out after the families (Fail "fine" if one is not free) and go to the cells
    1, 2, 4, 8 of column 1 (two of them on 2, 4 on one side, one on 8 on the other, one on 1);
    the crumbs go to the cells 16, 32, ... (largest first, sides alternating, as K).
  * every coin in ONE order: (x, -(x+2s), -(x+s), x+3s), torque 5s (10 for O, 20 for V);
    coins alternate + - within each ladder (they cancel in pairs).
  * change: notes (triples change side, 2 Delta each), then O-coins change side (20 each),
    then |R| <= 10 is paid by the fine weight (any integer |R| <= 11). NO parity switch,
    no orders 10/8/6.
  * option --check-lean: also evaluate the hypotheses of the Lean frame theorem
    (C6FineFrame.lean): hg with c = 11 over all tiles sorted by |D|, and hE for the crumbs on
    one side at the levels 4, 5, ...; and the room of column 1 (use1 = 0 or >= 4).

Original docstring (K):
Agent K (adjustment 6): COINS + CRUMBS + CHANGE, the combination of the coin grid with
Agent C's free column.  Deterministic builder, no search, no fallback.

What is kept from the coin grid (coins.py): one slide of triples, the fives 2+2+2 = 2+4, the
sixes (one V-domino against two O-dominoes), everything else cut into coins of torque 0, and the
cancellation of the families by signs (+ -, + - - +).
What is taken from the free column: column 1 needs no zero sums, so whatever is not a multiple
of four goes to column 1, one exponent per cell ("crumbs").
What is dropped from coins.py: the loose-exponent rule, the trims, the bottom six, both head
trades, the alignment of Delta mod 16, the piece 4^2 and its payment, every use of n mod 16.
Only d = (#cells - #exponents) in {-1, 0, +1} remains (n mod 4 = 1: -1; 2: +1).

  board     columns m >= 3 used in full; column 1 = 1, 2, 4, ..., 2^t.
            d = +1: the cell 2^t becomes a crumb.
            d = -1: the square (p^2)^sigma = p^(2 sigma), p = the largest odd p with p^2 < N.
  demand    T, F, H = numbers of columns m >= 3 of usable height 3, 1, 2 mod 4.  No trades.
  triples   x_i + y_i = w_i, x_i = a0 + 2i, y_i = x_i + Delta, Delta = 2T rounded up to a
            multiple of 4 (a0, b0 = the lowest free members of O, V); torque Delta each.
  fives     a_i + b_i + c_i = d_i + w_i, five runs of length F directly above the triples.
  sixes     six_j = {b0 + 8j, +4} with {X - 4j, +2}, {X - 4H - 4j, +2}: one linear family of
            constant torque; X + 2 = the last free member below the d-run of the fives.
  coins     every free run is cut into coins from the bottom (torque 0 each).
  crumbs    what is left at the top of a run (at most 3 members):
              --pair (default): two of them form a domino; dominoes of one ladder pair up into
                     quads (torque = minus their distance); singles and an odd domino are crumbs;
              --shed: all of them are crumbs (only coins, no domino quads).
            Crumbs on column 1: the largest on the cell 1, then downwards in size on 2, 4, ...,
            signs alternating.  The rest of column 1 takes coins.
  change    R = total torque of all of this (the families cancel except for the last T mod 2,
            F mod 4, H mod 2 members; the crumbs have torque level * exponent).
              parity: if R is odd, the last triple is taken in the order (w, x, y);
              notes:  k = round(R / 2 Delta) triples change side (2 Delta each): |R| <= Delta;
              small change: coins in the orders 10, 8, 6 (at most |R|/10 + 2 coins).

The result is checked against the ORIGINAL statement by `verify` (Agent N's verifier, imported
from coins.py unchanged).

Usage:  coins_fc.py N [--shed] [--full]     build n = N, verify, print a summary
        coins_fc.py LO HI [--shed] [-q]     sweep
Options: --oppose (the crumbs' sides are mirrored if that lowers |R|), --lean (print a Lean term).
"""
import sys
from math import isqrt
from coins import Fail, runs_of, torque, verify


def build(n, shed=False, oppose=False):
    N = 2 * n
    r = n % 4
    cols = {}
    for k in range(1, N // 4 + 1, 2):
        col = []
        x = k
        while x <= N:
            col.append(x)
            x *= 2
        cols[k] = col
    if N < 8:
        raise Fail("board: no column 1")
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    freeO = set(range(sigma, N, 2))
    freeV = set(range(2 * sigma, 2 * tau + 1, 4))
    fixed = []                       # pairs outside the tiles: (base, exponent, side)
    crumbs = []
    info = dict(n=n, N=N, sigma=sigma, tau=tau)
    # ---------------- the count: d = +1 or -1
    p = None
    if r == 2:
        crumbs.append(cols[1].pop())                 # 2^t is an exponent
    if r == 1:
        p = isqrt(N - 1)
        if p % 2 == 0:
            p -= 1                                   # the largest odd p with p^2 < N
        if p < 3 or p not in cols or len(cols[p]) < 4 or p * p not in freeO or p * p == sigma:
            raise Fail("square: no room for p")
        freeO.discard(p * p)
        freeO.discard(sigma)
        freeV.discard(2 * sigma)
        fixed.append((p * p, sigma, +1))
        fixed.append((p, 2 * sigma, -1))
        cols[p] = cols[p][1:]
    L = {k: len(c) for k, c in cols.items() if k >= 3}
    if not L or min(L.values()) < 3:
        raise Fail("board: a column has fewer than 3 usable cells")
    T = sum(1 for k in L if L[k] % 4 == 3)
    F = sum(1 for k in L if L[k] % 4 == 1)
    H = sum(1 for k in L if L[k] % 4 == 2)
    info.update(p=p, T=T, F=F, H=H)

    def take(xs, what):
        for x in xs:
            S = freeO if x % 2 else freeV
            if x not in S:
                raise Fail(f"{what}: {x} is not available")
            S.discard(x)

    # ---------------- triples
    a0, b0 = min(freeO), min(freeV)
    Delta = 4 * ((T + 1) // 2)
    triples = []
    for i in range(T):
        x = a0 + 2 * i
        y = x + Delta
        take([x, y, x + y], "triples")
        triples.append([(x, +1), (x + y, -1), (y, +1)])          # torque Delta
    # ---------------- fives
    E = a0 + Delta + 2 * T
    om = 2 * a0 + Delta + 4 * T
    al, be, ga = E, E + 2 * F, E + 4 * F
    de = al + be + ga - om                                       # = ga + 2F + Delta
    fives = []
    for i in range(F):
        a, b, c, dd, w = al + 2 * i, be + 2 * i, ga + 2 * i, de + 2 * i, om + 4 * i
        take([a, b, c, dd, w], "fives")
        fives.append([(a, +1), (dd, -1), (b, +1), (w, -1), (c, +1)])
    # ---------------- sixes: one linear family of constant torque
    X = de - 4
    sixes = []
    for j in range(H):
        w, x, y = b0 + 8 * j, X - 4 * j, X - 4 * H - 4 * j
        take([w, w + 4, x, x + 2, y, y + 2], "sixes")
        sixes.append([(w, -1), (w + 4, +1), (x + 2, -1), (x, +1), (y + 2, -1), (y, +1)])
    # ---------------- C2: the fine weight v-3, v-1, v, v+1 (v = the largest member of V below N - 1)
    v = N - 4 if (N // 2) % 2 else N - 2           # v = 2 mod 4, v + 1 < N
    fine = [v - 3, v - 1, v, v + 1]                 # the odd ones are 3, 5, 7 mod 8: never p^2
    take(fine, "fine")
    # ---------------- coins, dominoes, crumbs
    quads, dquads = [], []
    for S, step in ((freeO, 2), (freeV, 4)):
        doms = []
        for lo, hi in runs_of(S, step):
            length = (hi - lo) // step + 1
            for i in range(length // 4):
                x = lo + 4 * step * i
                # C2: ONE order for every coin, torque 5 step
                quads.append([(x, +1), (x + 2 * step, -1), (x + step, -1), (x + 3 * step, +1)])
            rest = [lo + step * i for i in range(4 * (length // 4), length)]
            if shed:
                crumbs += rest
            else:
                if len(rest) >= 2:
                    doms.append(rest[0])
                    rest = rest[2:]
                crumbs += rest
        for i in range(0, len(doms) - 1, 2):
            x, y = doms[i], doms[i + 1]
            dquads.append([(x + step, -1), (x, +1), (y + step, +1), (y, -1)])   # torque -(y-x-2 step)
        if len(doms) % 2:
            crumbs += [doms[-1], doms[-1] + step]
    crumbs.sort(reverse=True)
    col1 = cols[1]
    # C2: the cells 1, 2, 4, 8 hold the fine weight; the crumbs start at the cell 16
    if 4 + len(crumbs) > len(col1) or (len(col1) - 4 - len(crumbs)) % 4:
        raise Fail(f"crumbs: {len(crumbs)} crumbs + fine weight, column 1 has {len(col1)} cells")
    csign = [(+1, -1)[j % 2] for j in range(len(crumbs))]
    Ecr = sum(s * (4 + j) * e for j, (e, s) in enumerate(zip(crumbs, csign)))
    # ---------------- signs: the families cancel
    sgn3 = [(+1, -1)[i % 2] for i in range(T)]
    sgn5 = [(+1, -1, -1, +1)[i % 4] for i in range(F)]
    sgn6 = [(+1, -1)[i % 2] for i in range(H)]
    sgnd = [(+1, -1)[i % 2] for i in range(len(dquads))]
    sgnq = []                                        # C2: coins alternate within each ladder
    cnt = {0: 0, 1: 0}
    for t in quads:
        o = t[0][0] % 2
        sgnq.append((+1, -1)[cnt[o] % 2])
        cnt[o] += 1

    def total():
        return (sum(s * torque(t) for s, t in zip(sgn3, triples)) + sum(s * torque(t) for s, t in zip(sgn5, fives))
                + sum(s * torque(t) for s, t in zip(sgn6, sixes)) + sum(s * torque(t) for s, t in zip(sgnd, dquads))
                + sum(s * torque(t) for s, t in zip(sgnq, quads)) + Ecr)
    if oppose and (total() - Ecr) * Ecr > 0:
        csign = [-s for s in csign]
        Ecr = -Ecr
    R0 = R = total()
    # ---------------- change (C2: no parity switch)
    k = 0
    if Delta and abs(R) > 11:
        k = (abs(R) + Delta) // (2 * Delta)          # round(|R| / 2 Delta)
        want = +1 if R > 0 else -1
        idx = [i for i in range(T) if sgn3[i] == want][:k]
        if len(idx) < k:
            raise Fail(f"change: {k} notes needed, {len(idx)} triples on that side")
        for i in idx:
            sgn3[i] = -want
        R = total()
        if abs(R) > Delta:
            raise Fail("change: notes")
    used = 0
    if abs(R) > 11:                                  # C2: O-coins change side, 20 each
        want = +1 if R > 0 else -1
        m = (abs(R) + 9) // 20                       # then |R| <= 10
        idx = [i for i, t in enumerate(quads) if t[0][0] % 2 and sgnq[i] == want][:m]
        if len(idx) < m:
            raise Fail(f"change: {m} coins needed, {len(idx)} O-coins on that side")
        for i in idx:
            sgnq[i] = -want
        used = m
        R = total()
    if abs(R) > 11:
        raise Fail(f"change: remainder {R}")
    # C2: the fine weight pays R: a, b on the cells 2, 4 (side s), c on the cell 8 (side -s), d on 1
    from itertools import permutations
    fw = None
    for a_, b_, c_, d_ in permutations(fine):
        val = a_ + 2 * b_ - 3 * c_
        for s in (+1, -1):
            if s * val == -R:
                fw = (a_, b_, c_, d_, s)
                break
        if fw:
            break
    if fw is None:
        raise Fail(f"fine: {R} not payable")
    a_, b_, c_, d_, s = fw
    fixed += [(col1[0], d_, +1), (col1[1], a_, s), (col1[2], b_, s), (col1[3], c_, -s)]
    Rfin = R
    info.update(Delta=Delta, v=v, fine=fw, crumbs=len(crumbs), use1=len(col1) - 4 - len(crumbs),
                R0=R0, notes=k, change=used, Rfine=Rfin, coins=len(quads), dquads=len(dquads))
    # ---------------- Lean hypotheses (C6FineFrame): hg with c = 11, hE for one-sided crumbs at levels 4..
    Ds = sorted([abs(torque(t)) for t in triples + fives + sixes + dquads + quads], reverse=True)
    suf = 0
    hg = True
    for D in reversed(Ds):
        if D > 11 + suf:
            hg = False
        suf += D
    Elean = sum((4 + j) * e for j, e in enumerate(crumbs))
    info.update(hg=hg, hE=Elean <= 11 + suf, Elean_over_N=round(Elean / N, 2))
    # ---------------- packing: head by usable height mod 4, then quads; column 1: fine, crumbs, quads
    pool = {3: list(zip(triples, sgn3)), 1: list(zip(fives, sgn5)), 2: list(zip(sixes, sgn6))}
    allq = list(zip(quads, sgnq)) + list(zip(dquads, sgnd))
    qi = 0
    items = []
    for kk in sorted(L, key=lambda kk: (-L[kk], kk)):
        pos = 0
        if L[kk] % 4:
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
        fixed.append((col1[4 + j], e, s))
    pos = 4 + len(crumbs)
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
        for jj, (e, sg) in enumerate(tile):
            (lhs if sg * s > 0 else rhs).append((col[pos + jj], e))
    return lhs, rhs, info


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:] if not x.startswith('-')]
    flags = [x for x in sys.argv[1:] if x.startswith('-')]
    shed = '--shed' in flags
    oppose = '--oppose' in flags
    if len(args) == 1:
        n = args[0]
        lhs, rhs, info = build(n, shed, oppose)
        ok = verify(n, lhs, rhs, big=n <= 400)
        print(info)
        if '--lean' in flags:
            f = lambda side: '[' + ', '.join(f'({a}, {b})' for a, b in sorted(side)) + ']'
            print(f'def ck{n} : Solution {n} where\n  lhs := {f(lhs)}\n  rhs := {f(rhs)}\n  valid := by decide\n  eqProd := by decide')
        print("exact check against the original statement:", "OK" if ok else "FAILED")
        if '--full' in flags:
            print("LHS:", " ".join(f"{a}^{b}" for a, b in sorted(lhs)))
            print("RHS:", " ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    else:
        lo, hi = args[0], args[1]
        fails = {}
        nok = 0
        last = None
        hist = {}
        mx = dict(R0=0, notes=0, change=0); rf = {}; lean_bad = []
        for n in range(lo, hi + 1):
            try:
                lhs, rhs, info = build(n, shed, oppose)
                if not verify(n, lhs, rhs):
                    raise Fail("CHECK FAILED")
                nok += 1
                hist[info['crumbs']] = hist.get(info['crumbs'], 0) + 1
                mx['R0'] = max(mx['R0'], abs(info['R0']) / (2 * n))
                mx['notes'] = max(mx['notes'], info['notes'])
                mx['change'] = max(mx['change'], info['change'])
                rf[info['Rfine']] = rf.get(info['Rfine'], 0) + 1
                if not (info['hg'] and info['hE'] and (info['use1'] == 0 or info['use1'] >= 4)):
                    lean_bad.append(n)
            except Fail as ex:
                key = str(ex).split(':')[0]
                fails.setdefault(key, []).append(n)
                last = n
                if '-q' not in flags:
                    print(n, "FAIL", ex, flush=True)
        print(f"range {lo}..{hi} ({'shed' if shed else 'pair'}{', oppose' if oppose else ''}): {nok} ok, {hi - lo + 1 - nok} failures; last failure {last}")
        for key, v in fails.items():
            print(f"  {key}: {len(v)} (max {max(v)})")
        print("  crumbs histogram:", dict(sorted(hist.items())))
        print(f"  max |R0|/N = {mx['R0']:.2f}; max notes = {mx['notes']}; max change coins = {mx['change']}")
        print("  residuals paid by the fine weight:", dict(sorted(rf.items())))
        print(f"  Lean hypotheses (hg c=11, hE, room) fail at {len(lean_bad)} ok values; last {lean_bad[-1] if lean_bad else None}")
        print("completed")
