"""Agent DS: candidate SS ("single slide + run fives"), an exact, search-free test bed.

Base: Agent N's build.py (origin/exp/beauty-n), whose board, closure, packing, balance and exact
verifier are reused; only the LAYOUT of the rigid tiles differs.

SS layout (no fold):
  slide   T_s triples   x + (x + 2*delta) = 2x + 2*delta      (steps 2 + 2 = 4)
          x = T_s consecutive odd numbers from the bottom of the O-chain,
          delta = the multiple of 4 in {T_s, T_s + 2}; T_s must be even.
  fives   F tiles       x + (x + 2F) + (x + 4F) = y + v       (steps 2 + 2 + 2 = 2 + 4)
          the 3F consecutive odd numbers right above the slide; v = the F elements of V right
          above the slide's sums; y = a run of F odd numbers (forced by the equation).
  sixes   free: one V-domino against two O-dominoes (4 = 2 + 2), as in free sixes.
  parity  (h') if the number of triples wanted is odd, one column of height = 0 mod 4 (>= 8)
          takes a triple and a five instead of two quads (8 = 3 + 5 = 4 + 4);
          (d)  delta = 0 mod 4;  (top) the loose exponent is the top of the odd top run;
          window quad when the number of O-dominoes is odd.
Every choice is a rule; a violated obligation raises Fail; the result is checked against the
ORIGINAL statement by build.verify (permutation of 1..2n, prime-by-prime equality).

Usage:  ss.py N [--full] [--even]      |      ss.py LO HI [-q] [--step K] [--even]
--even: proposal B1 (every tile stacked with even torque; no parity switch).
"""
import sys
from math import isqrt
from build import Fail, oddpart, runs_of, torque, verify


def build_ss(n, sq_num=15, sq_den=16, even=False):
    N = 2 * n
    r8 = n % 8
    eps = 1 if n % 4 == 1 else 0
    iota = 1 if r8 == 2 else 0
    cols = {}
    for k in range(1, N // 4 + 1, 2):
        col = []
        x = k
        while x <= N:
            col.append(x)
            x *= 2
        cols[k] = col
    exps = set(x for x in range(1, N + 1) if 4 * oddpart(x) > N)
    fixed = []
    cols[1] = cols[1][1:]
    if r8 == 6:
        top = cols[1].pop()
        fixed.append((1, top, +1))
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    S = (tau - sigma) // 2 + 1
    p = None
    if eps:
        p = isqrt(sq_num * N // sq_den)
        if p % 2 == 0:
            p -= 1                        # largest odd p with p^2 <= (15/16) N (first runs: 7/8)
        cols[p] = cols[p][1:]
    L = {k: len(c) for k, c in cols.items()}
    if min(L.values()) < 3:
        raise Fail("a column has fewer than 3 usable cells")
    T0 = sum(1 for k in L if L[k] % 4 == 3)
    F0 = sum(1 for k in L if L[k] % 4 == 1)
    H = sum(1 for k in L if L[k] % 4 == 2)
    # ---------------- (h'): the slide has an even number of triples
    hp = (T0 - iota) % 2
    trade_col = None
    if hp:
        cand = [k for k in L if L[k] % 4 == 0 and L[k] >= 8]
        if not cand:
            raise Fail("(h'): no column of height 0 mod 4, >= 8")
        trade_col = max(cand)
    Ts = T0 - iota + hp
    F = F0 + hp
    # ---------------- (d): the radius is a multiple of 4
    delta = Ts if Ts % 4 == 0 else Ts + 2
    free = set(exps)

    def take(xs, what):
        for x in xs:
            if x not in free:
                raise Fail(f"{what}: {x} is not available")
            free.discard(x)

    triples, fives, sixes = [], [], []
    base = sigma + 2 * eps
    if eps:                               # the square: (p^2)^e = p^(2e), e = the least odd exponent
        e = sigma
        take([e, 2 * e, p * p], "square")
        fixed.append((p * p, e, +1))
        fixed.append((p, 2 * e, -1))
    for j in range(Ts):                   # slide
        x = base + 2 * j
        x2 = x + 2 * delta
        take([x, x2, x + x2], "slide")
        triples.append(('slide', [(x, +1), (x + x2, -1), (x2, +1)]))      # torque 2*delta
    xX = base + 2 * delta + 2 * Ts
    v0 = 2 * base + 2 * delta + 4 * Ts
    y0 = 3 * xX + 6 * F - v0
    for k in range(F):                    # fives
        a, b, c = xX + 2 * k, xX + 2 * F + 2 * k, xX + 4 * F + 2 * k
        y, v = y0 + 2 * k, v0 + 4 * k
        take([a, b, c, y, v], "five")
        if even:
            fives.append([(y, -1), (a, +1), (b, +1), (c, +1), (v, -1)])   # torque 4F - 2(v - y), even
        else:
            fives.append([(c, +1), (v, -1), (b, +1), (y, -1), (a, +1)])   # torque v - y - 8F, odd
    if iota:
        take([N - 2, N - 1], "1-triple")
        triples.append(('one', [(1, +1), (N - 2, +1), (N - 1, -1)] if even else [(1, +1), (N - 1, -1), (N - 2, +1)]))
    z = None
    if r8 in (1, 4, 7):
        z = N - 1
    elif r8 in (0, 3, 5):
        z = max(x for x in free if x % 2 == 0)
    if z is not None:
        take([z], "z")
        fixed.append((1, z, +1))
    info = dict(n=n, N=N, r8=r8, sigma=sigma, tau=tau, S=S, T0=T0, F0=F0, H=H, hp=hp, Ts=Ts, F=F,
                delta=delta, p=p, z=z, xX=xX, v0=v0, y0=y0)
    # ---------------- closure
    pairs4_special = []
    if eps:
        q = p * p
        if q - 2 in free and q + 2 in free:
            left = [r for r in runs_of([x for x in free if x % 2], 2) if r[1] == q - 2][0]
            if ((left[1] - left[0]) // 2 + 1) % 2 == 1:
                take([q - 2, q + 2], "hole pair")
                pairs4_special.append((q - 2, q + 2))
    RO = runs_of([x for x in free if x % 2], 2)
    RV = runs_of([x for x in free if x % 2 == 0], 4)
    info['free_O'] = [(lo, hi, (hi - lo) // 2 + 1) for lo, hi in RO]
    info['free_V'] = [(lo, hi, (hi - lo) // 4 + 1) for lo, hi in RV]
    info['hole_pair'] = pairs4_special[:]
    dom2, dom4 = [], []
    for step, R, out in ((2, RO, dom2), (4, RV, dom4)):
        for lo, hi in R:
            length = (hi - lo) // step + 1
            if length % 2:
                raise Fail(f"free run [{lo}..{hi}] (step {step}) has odd length {length}")
            for i in range(0, length, 2):
                out.append((lo + step * i, lo + step * (i + 1)))
    window = None
    mixed = []
    if len(dom2) % 2 == 1:
        upper = [d for d in dom4 if d[0] > v0]          # the V-run above the fives' v
        if not upper:
            raise Fail("window quad: no V-domino in the top run")
        w = upper[0][0]
        if (w + 1, w + 3) in dom2:
            dom2.remove((w + 1, w + 3))
            mixed = [(w, w + 1), (w + 3, w + 4)]
        elif (w - 1, w + 1) in dom2 and (w + 3, w + 5) in dom2:
            dom2.remove((w - 1, w + 1))
            dom2.remove((w + 3, w + 5))
            dom2.append((w + 1, w + 3))
            mixed = [(w - 1, w), (w + 4, w + 5)]
        else:
            raise Fail("window quad: the O-pair around the V-domino is not free")
        dom4.remove(upper[0])
        window = (mixed[0], mixed[1])
    info['window'] = window
    dom2.sort()
    # free sixes: V-dominoes from the bottom V-run, O-blocks from the top of the gap under y
    if len([d for d in dom4 if d[0] < v0]) < H:
        raise Fail("free sixes: not enough V-dominoes in the bottom run")
    gapA = [r for r in RO if r[1] == y0 - 2]
    if H and not gapA:
        raise Fail("free sixes: no O-run under the y-run")
    for k in range(H):
        w = dom4[k][0]
        x = gapA[0][1] - 6 - 8 * k
        if (x, x + 2) not in dom2 or (x + 4, x + 6) not in dom2:
            raise Fail("free sixes: O-block not available")
        dom2.remove((x, x + 2))
        dom2.remove((x + 4, x + 6))
        sixes.append([(x, +1), (x + 2, -1), (w + 4, +1), (w, -1), (x + 6, -1), (x + 4, +1)])
    dom4 = dom4[H:]
    d4 = pairs4_special + dom4
    quads = []
    for lst in (sorted(dom2), sorted(d4), mixed):
        if len(lst) % 2:
            raise Fail("an odd number of pairs of one difference")
        for i in range(0, len(lst), 2):
            quads.append((lst[i], lst[i + 1]))
    # ---------------- packing: head tile by height mod 4 (+ the one trade), then quads
    heads = {3: [tile for _, tile in triples], 1: fives, 2: sixes}
    need = {3: T0 + hp, 1: F0 + hp, 2: H}
    counts = {r: len(heads[r]) for r in (1, 2, 3)}
    if counts != need:
        raise Fail(f"inventory {counts} != demand {need}")
    items = []
    qi = 0
    bank = []
    kindname = {3: 'triple', 1: 'five', 2: 'six'}
    for k in sorted(L, key=lambda k: (-L[k], k)):
        pos = 0
        hs = [L[k] % 4] if L[k] % 4 else []
        if k == trade_col:
            hs = [3, 1]
        for r in hs:
            tile = heads[r].pop()
            items.append(dict(col=k, pos=pos, tile=tile, kind=kindname[r]))
            pos += len(tile)
        while pos < L[k]:
            if qi >= len(quads):
                raise Fail("packing: quads exhausted")
            (A, A2), (B, B2) = quads[qi]
            qi += 1
            it = dict(col=k, pos=pos, tile=[(A2, -1), (A, +1), (B2, +1), (B, -1)], kind='quad')
            if even and A2 - A == 1:              # window quad: the two odd exponents two cells apart
                it['tile'] = [(A2, -1), (A, +1), (B, -1), (B2, +1)]
            elif even and (A - B) % 2:            # an O-pair against a V-pair: likewise
                it['tile'] = [(A2, -1), (B2, +1), (A, +1), (B, -1)]
            if A2 - A == 2 and B == A + 4:
                it['kind'] = 'coin'
                it['x'] = A
                bank.append(it)
            items.append(it)
            pos += 4
    if qi != len(quads):
        raise Fail("packing: quads left over")
    # ---------------- balance
    others = [it for it in items if it['kind'] != 'coin']
    if len(bank) < 2:
        raise Fail("bank: fewer than 2 coins")
    info['switched'] = False
    if even:
        for it in items:
            if torque(it['tile']) % 2:
                raise Fail(f"odd torque: {it['kind']}")
    elif sum(torque(it['tile']) for it in others) % 2:
        for it in others:
            g = it['tile']
            if it['kind'] == 'triple' and g[0][0] != 1:
                (x, _), (lab, _), (x2, _) = g
                it['tile'] = [(lab, -1), (x, +1), (x2, +1)]     # torque x + 2 x2 (odd) instead of 2 delta
                info['switched'] = True
                break
        else:
            raise Fail("parity switch: no triple")
    order = sorted(others, key=lambda it: -abs(torque(it['tile'])))
    cap = 10 * len(bank)
    tail = 0
    for it in reversed(order):
        d = abs(torque(it['tile']))
        if d > cap + tail:
            raise Fail(f"greedy hypothesis: {d} > {cap} + {tail}")
        tail += d
    r = 0
    for it in order:
        d = torque(it['tile'])
        it['side'] = -1 if (r > 0) == (d > 0) and d != 0 else +1
        r += it['side'] * d
    info['residual'] = r
    if abs(r) > cap or r % 2:
        raise Fail(f"residual {r} out of the bank's reach {cap}")
    rem = -r

    def reach(v, k):
        return v % 2 == 0 and abs(v) <= 10 * k and not (k == 1 and abs(v) in (2, 4)) and not (k == 0 and v)
    for idx, it in enumerate(bank):
        left = len(bank) - idx - 1
        for cand in (10, -10, 8, -8, 6, -6, 0):
            if reach(rem - cand, left):
                break
        else:
            raise Fail("bank: unreachable")
        x = it['x']
        orders = {0: [(x + 2, -1), (x, +1), (x + 6, +1), (x + 4, -1)],
                  8: [(x, +1), (x + 2, -1), (x + 4, -1), (x + 6, +1)],
                  10: [(x, +1), (x + 4, -1), (x + 2, -1), (x + 6, +1)],
                  6: [(x + 4, -1), (x, +1), (x + 6, +1), (x + 2, -1)]}
        it['tile'] = orders[abs(cand)]
        it['side'] = 1 if torque(it['tile']) == cand else -1
        rem -= cand
    if rem:
        raise Fail("bank: remainder")
    info['bank'] = len(bank)
    info['cap'] = cap
    lhs, rhs = [], []
    for b_, e_, side in fixed:
        (lhs if side > 0 else rhs).append((b_, e_))
    for it in items:
        col = cols[it['col']]
        for j, (e_, s) in enumerate(it['tile']):
            (lhs if s * it['side'] > 0 else rhs).append((col[it['pos'] + j], e_))
    info['counts'] = dict(triples=counts[3], fives=counts[1], sixes=counts[2], quads=len(quads))
    info['_items'], info['_cols'], info['_fixed'] = items, cols, fixed      # for example.py
    return lhs, rhs, info


def summary(info):
    i = info
    return "\n".join([
        f"n = {i['n']} (n mod 8 = {i['r8']}), N = {i['N']}; sigma = {i['sigma']}, tau = {i['tau']}, |S| = {i['S']}",
        f"heights: =3 mod 4: {i['T0']}, =1: {i['F0']}, =2: {i['H']}; (h') = {i['hp']}; slide T_s = {i['Ts']}, "
        f"delta = {i['delta']}, fives F = {i['F']}; X from {i['xX']}, v from {i['v0']}, y from {i['y0']}; p = {i['p']}, z = {i['z']}",
        f"free O-runs (lo, hi, length): {i['free_O']}",
        f"free V-runs (lo, hi, length): {i['free_V']}",
        f"hole pair: {i['hole_pair']}; window quad: {i['window']}",
        f"tiles: {i['counts']}; coins: {i['bank']} (reach {i['cap']}); parity switch: {i['switched']}; "
        f"residual after the greedy: {i['residual']}"])


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:] if not x.startswith('-') and x.isdigit()]
    flags = [x for x in sys.argv[1:] if x.startswith('-')]
    step = 1
    if '--step' in sys.argv:
        step = int(sys.argv[sys.argv.index('--step') + 1])
        args = args[:2]
    if len(args) == 1:
        n = args[0]
        lhs, rhs, info = build_ss(n, even='--even' in flags)
        ok = verify(n, lhs, rhs, big=n <= 3000)
        print(summary(info))
        print("exact check against the original statement:", "OK" if ok else "FAILED")
        if '--full' in flags:
            print("LHS:", " ".join(f"{a}^{b}" for a, b in sorted(lhs)))
            print("RHS:", " ".join(f"{a}^{b}" for a, b in sorted(rhs)))
    else:
        lo, hi = args[0], args[1]
        fails = []
        cnt = 0
        for n in range(lo, hi + 1, step):
            cnt += 1
            try:
                lhs, rhs, info = build_ss(n, even='--even' in flags)
                if not verify(n, lhs, rhs):
                    raise Fail("CHECK FAILED")
            except Fail as ex:
                fails.append(n)
                if '-q' not in flags:
                    print(n, n % 8, "FAIL", ex, flush=True)
        print(f"range {lo}..{hi} step {step}: {cnt - len(fails)} ok, {len(fails)} failures; last failure "
              f"{fails[-1] if fails else None}; COMPLETED")
