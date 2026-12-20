"""Agent G: PROOF.md checker.  Builds the slide design (Agent CL's construction, PROOF.md) from
the closed formulas of PROOF.md ALONE -- no search, no try/except repair, no fallback -- and
checks, for every n given, every numbered statement of PROOF.md:

  (C3)  Lemma C3 in integer form:  |12m - N| <= 6t+28, |60F - N| <= 15t+136, |120H - N| <= 30t+242
  (S)   closed forms of sigma, tau, |S| per n mod 8 (Lemma 1.2), cell count (Lemma 1.3)
  (L)   block lengths = the closed expressions of §3; chains partitioned exactly (Lemma 3.1)
  (P1-P7, B1, B2)  position and capacity inequalities of §4/§7 (exact values; margins recorded)
  (T4)  parities of every free run (Theorem 5.1)
  (X)   coverage: every exponent in exactly one tile or piece; tile counts = column demands (§6)
  (D)   |D| bound of every tile type (Lemma 7.1), hM and hsmall of LN's
        solution_of_inventory_unsorted with M = 2N (exact both sides), K, kappa, parity switch,
        greedy residual, bank
  (E2E) the exact end-to-end criterion (lite.check: 1..2n used once; every prime balances)

Any violated statement raises AssertionError with its PROOF.md number; nothing is retried.
Usage: python proof_check.py LO HI [STEP] [--samples]   (output: one line per 1000 n + summary)
"""
import sys
from math import isqrt
from lite import check, odd, v2


def tiled_heights(n):
    """PROOF.md §1.4: the tiled height of every column (odd k <= N/4)."""
    N = 2 * n
    r = n % 8
    t = N.bit_length() - 1
    eps = 1 if n % 4 == 1 else 0
    p = None
    if eps:
        p = isqrt(n)
        if p % 2 == 0:
            p -= 1
    ell = {}
    for k in range(1, N // 4 + 1, 2):
        L = (N // k).bit_length()          # L_k = floor(log2(N/k)) + 1
        ell[k] = L
    ell[1] = t - (1 if r == 6 else 0)
    if p:
        ell[p] -= 1
    return ell, p, t


def params(n):
    N = 2 * n
    r = n % 8
    q = n // 8
    ell, p, t = tiled_heights(n)
    eps = 1 if r in (1, 5) else 0
    iota = 1 if r == 2 else 0
    theta = 1 if r in (1, 2, 4, 7) else 0
    zeta = 1 if r in (0, 3, 5) else 0
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    S = (tau - sigma) // 2 + 1
    # (S) Lemma 1.2 closed forms
    assert sigma == 4 * q + [1, 1, 3, 3, 3, 3, 5, 5][r], "1.2 sigma"
    assert 4 * sigma - N == [4, 2, 8, 6, 4, 2, 8, 6][r], "1.2 rho_sigma"
    assert 2 * tau - N == [-2, 0, -2, 0, -2, 0, -2, 0][r], "1.2 tau"
    assert 8 * S - N == [0, 6, -4, 2, 0, 6, -4, 2][r], "1.2 |S|"
    m = sum(1 for L in ell.values() if L % 2)
    F = sum(1 for L in ell.values() if L % 4 == 1)
    H = sum(1 for L in ell.values() if L % 4 == 2)
    # (C3)
    assert abs(12 * m - N) <= 6 * t + 28, "C3 m"
    assert abs(60 * F - N) <= 15 * t + 136, "C3 F"
    assert abs(120 * H - N) <= 30 * t + 242, "C3 H"
    assert min(ell.values()) >= 3, "1.4 heights >= 3"
    mp = m - iota
    h = (S + mp) % 2                       # slide (h): c = eps (mod 2)
    c = S - mp - eps - h - 2 * iota
    a = mp - c
    assert c % 2 == eps, "slide h"
    assert c == S - m - eps - h - iota and a == 2 * m - S + eps + h, "3 c, a"
    x0 = 2 * sigma + 4 * a + 4 * eps
    blow = 3 * sigma + 2 * a - 2
    t6 = 0 if (x0 - 1 - blow) % 4 == 0 else 1  # slide (t)
    y0 = x0 - 1 - 2 * t6
    W0 = x0 + 8 * H
    return dict(n=n, N=N, r=r, t=t, ell=ell, p=p, eps=eps, iota=iota, theta=theta, zeta=zeta,
                sigma=sigma, tau=tau, S=S, m=m, F=F, H=H, h=h, c=c, a=a, x0=x0, blow=blow, t6=t6,
                y0=y0, W0=W0)


def build(n, rec):
    P = params(n)
    N, r, t, p = P['N'], P['r'], P['t'], P['p']
    sigma, tau, S, F, H, h, c, a = (P[k] for k in ('sigma', 'tau', 'S', 'F', 'H', 'h', 'c', 'a'))
    eps, iota, theta, zeta, x0, blow, t6, y0, W0 = (P[k] for k in (
        'eps', 'iota', 'theta', 'zeta', 'x0', 'blow', 't6', 'y0', 'W0'))
    e = sigma + 2 * a
    # ---------- §3: the blocks of the two chains (start, length, step)
    O = [('As', sigma, a), ('e', sigma + 2 * a, eps),
         ('Cs', sigma + 2 * a + 2 * eps, c), ('R1', tau - 4 * iota - 2 * c - 2 * h + 2, c + 2 * h + 2 * iota),
         ('Cb', tau + 2 + 2 * h, c), ('R2', tau + 2 * c + 2 * h + 2, None), ('sixO', y0, 4 * H),
         ('R3', y0 + 8 * H, None), ('Ab', blow, a - F), ('D', 3 * sigma + 4 * a - 2 * F - 2, 2),
         ('fiveb', 3 * sigma + 4 * a - 2 * F + 2, F), ('R4', 3 * sigma + 4 * a + 2, None),
         ('top', N + 1 - 2 * theta, theta)]
    LR2 = sigma + 2 * a + 2 * eps - (tau + 3) // 2 - t6 - c - h
    LR3 = (sigma - 1) // 2 - a - 2 * eps + t6 - 4 * H
    LR4 = (N - 3 * sigma - 1) // 2 - 2 * a - theta
    LW = c + h + iota - 2 * H
    lens = {'R2': LR2, 'R3': LR3, 'R4': LR4}
    O = [(nm, s, lens.get(nm, L) if L is None else L) for nm, s, L in O]
    V = [('Av', 2 * sigma, a), ('2e', 2 * sigma + 4 * a, eps), ('sixV', x0, 2 * H),
         ('W', W0, LW), ('Cv', 2 * tau - 4 * iota - 4 * c + 4, c), ('N-2', 2 * tau + 4 - 4 * iota, iota)]
    # (P) inequalities, exact values
    sq_ok = True
    if eps:
        s_ = isqrt(n)
        assert c >= 2 * s_ + 1, "P1 c >= 2 sqrt(n) + 1"
    else:
        assert c >= 2 * isqrt(n) + 1, "P1 c >= 2 sqrt(n) + 1"
    assert a - F >= 1, "P2"
    assert F >= 2, "P3"
    assert LR2 >= 0, "P4"
    assert LR3 >= 4, "P5"
    assert LW >= 3, "P6"
    for nm, s, L in O + V:
        assert L >= 0, f"3.1 length {nm}"
    # (L) the chains are partitioned exactly (Lemma 3.1)
    pos = sigma
    for nm, s, L in O:
        assert s == pos, f"3.1 O block {nm} starts at {s}, expected {pos}"
        pos += 2 * L
    assert pos == N + 1, "3.1 O chain end"
    pos = 2 * sigma
    for nm, s, L in V:
        assert s == pos, f"3.1 V block {nm}"
        pos += 4 * L
    assert pos == 2 * tau + 4, "3.1 V chain end"
    blk = {nm: (s, L) for nm, s, L in O + V}
    # (T4) parities, Theorem 5.1
    assert (c + 2 * h + 2 * iota) % 2 == eps, "5.1 R1"
    assert LR2 % 2 == 0 and LR3 % 2 == 0, "5.1 R2 R3"
    assert LR4 % 2 == 0, "5.1 R4"
    assert (LW - zeta) % 2 == 0, "5.1 W"
    # ---------- §4: families
    tiles = []      # (kind, vals) vals = [(x, sign)]
    fam = []
    for i in range(a):
        s, v = sigma + 2 * i, 2 * sigma + 4 * (a - 1 - i)
        if i < F:
            fam.append(('fiveA', i, s, v, s + v + 4))
        else:
            tiles.append(['tri', [(s, 1), (s + v, -1), (v, 1)], 'A'])
    for j in range(c):
        b, v = tau + 2 + 2 * h + 2 * j, 2 * tau - 4 * iota - 4 * (c - 1 - j)
        tiles.append(['tri', [(v - b, 1), (v, -1), (b, 1)], 'C'])
    for k in range(H):
        y = y0 + 8 * k
        if y % 4 == 1:
            tiles.append(['six', [(y + 2, 1), (y, -1), (y + 4, -1), (y + 6, 1), (y + 1, 1), (y + 5, -1)], ''])
        else:
            tiles.append(['six', [(y, 1), (y + 2, -1), (y + 3, -1), (y + 4, 1), (y + 7, 1), (y + 6, -1)], ''])
    if iota:
        tiles.append(['tri', [(1, 1), (N - 1, -1), (N - 2, 1)], '1'])
    pieces = {}     # base -> signed exponent (weight-0 pieces)
    if eps:
        R1s, R1L = blk['R1']
        assert R1s <= p * p <= R1s + 2 * (R1L - 1), "P1 square in R1"
        pieces[p * p] = e
        pieces[p] = -2 * e
    # ---------- §5: closure
    def run(nm, step=2):
        s, L = blk[nm]
        return [s + step * i for i in range(L)]
    z = None
    if r in (1, 4, 7):
        z = N - 1
    elif r in (0, 3, 5):
        z = W0 + 4 * (LW - 1)
    if z is not None:
        pieces[1] = z
    if r == 6:
        pieces[1] = 1 << t
    segs = []
    R1 = run('R1')
    hp = 0
    holepair = None
    if eps:
        i = R1.index(p * p)
        lo_, hi_ = R1[:i], R1[i + 1:]
        assert len(lo_) % 2 == len(hi_) % 2, "5.1 hole sides"
        if len(lo_) % 2:
            hp = 1
            holepair = (p * p - 2, p * p + 2)
            lo_, hi_ = lo_[:-1], hi_[1:]
        segs += [lo_, hi_]
    else:
        segs.append(R1)
    segs.append(run('R2'))
    R3 = run('R3')
    segs.append(R3)
    segs.append(run('D'))
    R4 = run('R4')
    segs.append(R4)
    Wl = run('W', 4)
    if zeta:
        assert Wl[-1] == z
        Wl = Wl[:-1]
    for sg in segs:
        assert len(sg) % 2 == 0, "5.1 even segments"
    o = sum(len(sg) // 2 for sg in segs)
    sw = o % 2
    quads = []      # list of (pair1, pair2) with equal difference, pair = (A, A+d)
    if sw:
        assert R3[0] == W0 - 1 - 2 * t6 and len(R3) >= 4, "5.3 window"
        if t6 == 1:
            # R3 = W0-3, W0-1, W0+1, W0+3, ...: remove the domino {W0+1, W0+3}
            segs[segs.index(R3)] = None
            segs += [[W0 - 3, W0 - 1], R3[4:]]
            quads.append(((W0, W0 + 1), (W0 + 3, W0 + 4)))
        else:
            # R3 = W0-1, W0+1, W0+3, W0+5, ...: {W0-1, W0+5 || W0, W0+4}, domino {W0+1, W0+3}
            segs[segs.index(R3)] = None
            segs += [[W0 + 1, W0 + 3], R3[4:]]
            quads.append(((W0 - 1, W0), (W0 + 4, W0 + 5)))
        Wl = Wl[2:]
        rec['sw'] += 1
    segs = sorted([sg for sg in segs if sg], key=lambda x: x[0])
    vd = [(Wl[2 * i], Wl[2 * i + 1]) for i in range(len(Wl) // 2)]
    assert len(Wl) % 2 == 0
    d4 = ([holepair] if hp else []) + vd
    assert (len(d4) - F) % 2 == 0, "5.4 d4 = F mod 2"
    k = max(0, (F - len(d4)) // 2)
    assert 4 * k <= len(R4), "P7 re-cut fits in R4"
    assert 4 * k <= max(0, 2 * F - LW + 3), "P7 bound on k"
    rec['k'] = max(rec['k'], k)
    if k:
        top = R4[len(R4) - 4 * k:]
        segs = [sg if sg is not R4 else R4[:len(R4) - 4 * k] for sg in segs]
        recut = []
        for j in range(k):          # top block first
            x = top[4 * (k - 1 - j)]
            recut += [(x, x + 4), (x + 2, x + 6)]
        d4 = d4 + recut
    fivepairs, rest4 = d4[:F], d4[F:]
    assert len(rest4) % 2 == 0
    for i in range(0, len(rest4), 2):
        quads.append((rest4[i], rest4[i + 1]))
    od = []
    nseg = 0
    for sg in segs:
        if sg:
            nseg += 1
            od += [(sg[2 * i], sg[2 * i + 1]) for i in range(len(sg) // 2)]
    assert len(od) % 2 == 0, "5.4 O-dominoes even"
    bank = []
    for i in range(0, len(od), 2):
        A, B = od[i], od[i + 1]
        if B[0] == A[0] + 4:
            bank.append(A[0])
        else:
            quads.append((A, B))
    K = len(bank)
    assert nseg <= 7, "7.3 segments"
    assert K >= len(od) // 2 - nseg, "7.3 K lower bound"
    for (fa, i, s, v, b4), (x, x4) in zip(fam, fivepairs):
        assert x4 == x + 4
        tiles.append(['five', [(x + 4, 1), (x, -1), (s, 1), (b4, -1), (v, 1)], ''])
    for (A, A2), (B, B2) in quads:
        assert A2 - A == B2 - B and A < B
        tiles.append(['quad', [(A2, -1), (A, 1), (B2, 1), (B, -1)], ''])
    # ---------- (X) coverage
    E = [x for x in range(1, N + 1) if 4 * odd(x) > N]
    used = []
    for _, vals, _ in tiles:
        used += [x for x, _ in vals]
    for x0_ in bank:
        used += [x0_, x0_ + 2, x0_ + 4, x0_ + 6]
    used += [abs(v) for b, v in pieces.items()]
    if eps:
        used += [p * p]
    if r == 6:
        pass
    expected = sorted(E + ([1] if iota else []) + ([1 << t] if r == 6 else []))
    assert sorted(used) == expected, "6.1 every exponent exactly once"
    ell = P['ell']
    cls = {j: sum(1 for L in ell.values() if L % 4 == j) for j in range(4)}
    cnt = {kind: sum(1 for kk, _, _ in tiles if kk == kind) for kind in ('tri', 'five', 'six', 'quad')}
    assert cnt['tri'] == cls[3] and cnt['five'] == cls[1] and cnt['six'] == cls[2], "6.2 head tiles"
    assert cnt['quad'] + K == sum(L // 4 if L % 4 == 0 else (L - [0, 5, 6, 3][L % 4]) // 4
                                  for L in ell.values()), "6.2 quads"
    # ---------- §6 packing: columns by (height desc, k); head tile by class, then quads
    cells = {}
    for kk, L in ell.items():
        lev0 = 1 if (kk == 1 or kk == p) else 0
        cells[kk] = [kk << i for i in range(lev0, lev0 + L)]
    heads = {1: [tl for tl in tiles if tl[0] == 'five'], 2: [tl for tl in tiles if tl[0] == 'six'],
             3: [tl for tl in tiles if tl[0] == 'tri']}
    qlist = [tl for tl in tiles if tl[0] == 'quad'] + [['bank', x, ''] for x in bank]
    items = []
    qi = 0
    for kk in sorted(ell, key=lambda kk: (-ell[kk], kk)):
        cl = cells[kk]
        pos = 0
        if ell[kk] % 4:
            tl = heads[ell[kk] % 4].pop()
            items.append([cl[:len(tl[1])], tl])
            pos = len(tl[1])
        while pos < len(cl):
            items.append([cl[pos:pos + 4], qlist[qi]])
            qi += 1
            pos += 4
    assert qi == len(qlist) and not any(heads.values()), "6.2 packing exact"
    # ---------- §7 balance
    def D(vals):
        return sum(i * sg * x for i, (x, sg) in enumerate(vals))
    nb = [it for it in items if it[1][0] != 'bank']
    for cl, tl in nb:   # level invariance: wsum with actual levels = D + level*0
        assert sum(v2(cc) * sg * x for cc, (x, sg) in zip(cl, tl[1])) == D(tl[1]), "7.0 D invariance"
        assert sum(sg * x for x, sg in tl[1]) == 0, "4 zero sum"
    kappa = 4 * (c + h + iota)
    for _, tl in nb:
        d = D(tl[1])
        kind = tl[0]
        assert abs(d) <= 2 * N, "7.1 |D| <= 2N"
        if kind == 'tri' and tl[2] == 'C':
            assert d == kappa, "7.1 kappa"
        if kind == 'tri' and tl[2] == 'A':
            assert 0 < d < N, "7.1 A-triple"
        if kind == 'five':
            assert abs(d) < N + 12, "7.1 five"
        if kind == 'six':
            assert abs(d) <= N + 11, "7.1 six"
        if kind == 'quad':
            assert abs(d) <= N + 8, "7.1 quad"
    assert K >= 2, "B2"
    assert kappa <= 10 * K, "B1"
    # parity switch on the first A-triple
    tot = sum(D(tl[1]) for _, tl in nb)
    if tot % 2:
        tl = next(tl for _, tl in nb if tl[0] == 'tri' and tl[2] == 'A')
        (s, _), (b, _), (v, _) = tl[1]
        tl[1] = [(b, -1), (v, 1), (s, 1)]
        assert D(tl[1]) == v + 2 * s and abs(D(tl[1])) <= 2 * N, "7.2 switch"
        rec['switch'] += 1
    Ds = [D(tl[1]) for _, tl in nb]
    assert sum(Ds) % 2 == 0, "7.2 parity"
    M = 2 * N
    small = sum(abs(d) for d in Ds if abs(d) <= 10 * K)
    assert M <= 10 * K + small, "7.4 hsmall"
    rec['hsmall_margin'] = min(rec['hsmall_margin'], 10 * K + small - M)
    rec['B1_margin'] = min(rec['B1_margin'], 10 * K - kappa)
    # greedy
    order = sorted(range(len(nb)), key=lambda i: -abs(Ds[i]))
    res = 0
    for i in order:
        d = Ds[i]
        sgn = -1 if (res > 0) == (d > 0) and d != 0 else 1
        res += sgn * d
        nb[i].append(sgn)
    assert abs(res) <= 10 * K and res % 2 == 0, "7.4 greedy residual"
    # bank: coins of sizes 0, 6, 8, 10 (Bank.lean blockQuad_sizes)
    rem = -res
    bitems = [it for it in items if it[1][0] == 'bank']
    for j, it in enumerate(bitems):
        left = len(bitems) - j - 1
        for cand in (10, -10, 8, -8, 6, -6, 0):
            rr = rem - cand
            if (left == 0 and rr == 0) or (left == 1 and abs(rr) in (0, 6, 8, 10)) or \
               (left >= 2 and rr % 2 == 0 and abs(rr) <= 10 * left):
                break
        else:
            raise AssertionError("7.3 bank")
        x = it[1][1]
        orders = {0: [(x + 2, -1), (x, 1), (x + 6, 1), (x + 4, -1)],
                  8: [(x, 1), (x + 2, -1), (x + 4, -1), (x + 6, 1)],
                  10: [(x, 1), (x + 4, -1), (x + 2, -1), (x + 6, 1)],
                  6: [(x + 4, -1), (x, 1), (x + 6, 1), (x + 2, -1)]}
        vals = orders[abs(cand)]
        sgn = 1 if D(vals) == cand else -1
        it[1] = ['bankq', vals, '']
        it.append(sgn)
        rem -= cand
    assert rem == 0, "7.3 bank total"
    f = dict(pieces)
    for cl, tl, sgn in items:
        for cc, (x, sg) in zip(cl, tl[1]):
            assert cc not in f
            f[cc] = sgn * sg * x
    tot2 = sum(v2(b) * ex for b, ex in f.items())
    assert tot2 == 0, "7 sum D = 0"
    rec['hp'][r] = rec['hp'].get(r, 0) + hp
    rec['m'] = dict(P1=c - 2 * isqrt(n) - 1, P2=a - F - 1, P3=F - 2, P4=LR2, P5=LR3 - 4, P6=LW - 3,
                    P7=len(R4) - 4 * k, B1=10 * K - kappa, B2=K - 2)
    return f


def main():
    args = [int(x) for x in sys.argv[1:] if not x.startswith('-')]
    lo, hi = args[0], args[1]
    step = args[2] if len(args) > 2 else 1
    rec = dict(sw=0, k=0, switch=0, hp={}, hsmall_margin=10 ** 18, B1_margin=10 ** 18)
    mins = {}
    cnt = 0
    for n in range(lo, hi + 1, step):
        f = build(n, rec)
        res = check(n, f)
        assert res == "ok", f"E2E n={n}: {res}"
        cnt += 1
        for kk, v in rec['m'].items():
            if kk not in mins or v < mins[kk][0]:
                mins[kk] = (v, n)
        if n % 1000 == 0:
            print(n, "ok", flush=True)
    print(f"range {lo}..{hi} step {step}: {cnt} values of n, ALL CHECKS PASSED")
    print(f"  window quad used {rec['sw']} times; parity switch {rec['switch']} times; "
          f"max re-cut blocks k = {rec['k']}; hole pair by n mod 8: {rec['hp']}")
    print(f"  min hsmall margin (10K + sum_small - 2N) = {rec['hsmall_margin']}; "
          f"min (10K - kappa) = {rec['B1_margin']}")
    print("  exact minimum margins (value, n):", {k: v for k, v in sorted(mins.items())})


if __name__ == "__main__":
    main()
