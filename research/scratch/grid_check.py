"""Interval (grid) verification of the lemmas (E1), (Z), (H) for all large n.

For an interval A in [A_lo, A_hi] every quantity of singleton_count.e1_check_robust and
z_check.check is replaced by a bound valid for EVERY A in the interval (lower bounds from A_lo,
upper bounds from A_hi), and the n with A(n) in the interval are bounded through the exact
gadget count G(A) = sum_tiles Phi(A // max tile) (capacity_check.all_n: A(n) = least A with
G(A) >= (n - ncore)/4 + t):
    4 (G(A_lo - 1) - 4) <= n <= 4 G(A_hi) + 13,    |I| = N - A - j >= 2 n_lo - A_hi - 10.
Bounds used (see z_check.py and singleton_count.py for the per-A versions):
  * |S| <= 3 Psi(A_hi, 7) + 3 (+ 198 perturbation slack): #odd classes <= #classes <= Psi, and
    leftover pairs have distinct 7-smooth differences < A.
  * pair distances D <= singleton_count.t0_gap_bound(A_lo, A_hi).
  * caps: Phi(A_lo // m) - 3 per tile; W from A_lo; nbig over the union of the index ranges of
    each class for A in the interval, both phases (covers every phase), + 40, last pairs counted
    when A_hi - s rho(top pair of the A_lo range) > X_lo.
Usage: python3 research/scratch/grid_check.py A_start A_end ratio  (prints FAIL lines, summary)
"""
import bisect
import sys
from collections import defaultdict

sys.path.insert(0, 'research/scratch')
import capacity_check as cc  # noqa: E402
import singleton_count as sc  # noqa: E402
import z_check as z  # noqa: E402

PRE, HOLES = z.PRE, z.HOLES
B = z.B
E1, E2, D5, D7 = B


def G_of(A, maxes):
    return sum(cc.phi(A // m) for m in maxes[:bisect.bisect_right(maxes, A)])


def classes_range(A_lo, A_hi):
    out = []
    for s in sc.smooth_upto(A_hi):
        if s == 1:
            continue
        if s not in sc._SM:
            sc._SM[s] = sc.tile_max(s)
        m = sc._SM[s]
        if m == s:
            continue
        i0 = cc.phi(A_lo // m)          # lowest possible start
        i1 = cc.phi(A_hi // s)          # highest possible end
        i1lo = cc.phi(A_lo // s)        # the end is at least this
        if i1 > i0:
            out.append((s, i0, i1, cc.phi(A_hi // m), i1lo))
    return out


def nbig_interval(A_lo, A_hi, X, S):
    tot, last = 0, 0
    for s, i0, i1, i0hi, i1lo in classes_range(A_lo, A_hi):
        for g in z.GAPS:
            for pp in (0, 1):
                if s * g > X:
                    tot += sc.count_idx(pp, g, i0, i1)
                else:
                    tot += z._count_big(pp, g, i0, i1, X // s)
                # last g-pair: at index >= the top pair of [i0hi, i1lo) (if any)
                # the pair must end inside the class: last start index <= i1lo - 2 (audit item 4)
                it = sc.top_pair_index(pp, g, i0hi, i1lo - 1) if i1lo - 1 > i0hi else None
                if it is None or A_hi + 8 - s * sc.rho(it) > X:
                    last += 1
    other = (S + 1) // 2 + 2 + 2 * (A_hi // X) + 2 + 30 + HOLES // 2
    return tot + 80 + last + other


def check_interval(A_lo, A_hi, maxes, types):
    bad = []
    n_lo = 4 * (G_of(A_lo - 1, maxes) - 4)
    n_hi = 4 * G_of(A_hi, maxes) + 13
    N_lo, N_hi = 2 * n_lo, 2 * n_hi
    I_lo = N_lo - A_hi - 10 - 12      # Lemma H interval starts at lo <= A + 13
    psi = len(sc.smooth_upto(A_hi))
    S = 3 * psi + 3 + 198
    # (E1)
    Db = sc.t0_gap_bound(A_lo, A_hi)
    if Db is None:
        return False, ['no T0-min gap bound'], None
    npairs = (S + 3) // 2 + 1
    e1m = 15 * ((A_lo + 1 - (A_hi // 6 + 1) - Db) // 210) - 12 * npairs - 24
    if e1m <= 0:
        bad.append(f"E1 margin {e1m}")
    # (H) top interval placements: <= HOLES holes, each blocks <= 26 starts, D <= 420
    if I_lo < 26 * HOLES + 430:
        bad.append(f"|I| {I_lo} too small for Lemma H placements")
    # (Z)
    X_lo, X_hi = N_lo // z.CFG['XFRAC'], N_hi // z.CFG['XFRAC']
    caps = defaultdict(int)
    for m, k in types:
        if m <= A_lo:
            caps[k] += cc.phi(A_lo // m)
    lo = {k: max(0, c - 3) for k, c in caps.items()}
    K = len(caps)
    G_hi = n_hi // 4 + 4
    AB = [k for k in caps if k[0] in B and k[1] in B]
    names = {'T0': {E1, E2}, 'd5e1': {D5, E1}, 'd7e1': {D7, E1}}
    route = [k for k in AB if any(set(k) == names[r] for r in z.CFG['route'])]
    blocks = (I_lo - 7 * HOLES) // 4 - 1
    P = 8 + PRE * len(AB)
    if blocks < P:
        bad.append(f"blocks {blocks} < {P}")
    if any(lo[k] // 2 < PRE + 2 for k in AB):
        bad.append("AB type too small for PRE")
    if z.parity_rank(caps) < 4:
        bad.append("parity rank < 4")
    nb = nbig_interval(A_lo, A_hi, X_lo, S)
    pref = {k: (PRE if k in AB else 0) + 2 for k in caps}
    R = sum(lo[k] - pref[k] for k in route)
    if nb > R:
        bad.append(f"nbig bound {nb} > routed room {R}")
    rows = 0
    for r in z.RES:
        cnt = (A_lo - r) // 210 - (A_hi // 6 - r) // 210
        rows += max(0, cnt) // 2
    W = (rows - (3 * (S + 18) + 1) // 2 - 24 - 1) // 2 - A_hi // 211 - 1   # audit item 2
    dirs = {d for k in caps for d in k}
    s210 = {d: 10 ** 18 for d in dirs}
    for nbig in (0, nb):
        back = {k: (-(-nbig * (lo[k] - pref[k] + 6) // max(1, R)) + 1 if k in route else 0)
                for k in caps}
        capd = {k: lo[k] - pref[k] - back[k] for k in caps}
        tot = G_hi - sum(pref.values()) - nbig + 4 * K
        got = defaultdict(int)
        for k in caps:
            c = max(0, capd[k] * (W - K) // tot - 1)
            for d, x in z.orient_share(k, c).items():
                got[d] += x
        for d in dirs:
            s210[d] = min(s210[d], 210 * got[d] + (PRE if d in B else 0))
    big_dirs = {d for k in route for d in k}
    for b in B:
        need = N_hi if b in big_dirs else X_hi
        if s210[b] < need:
            bad.append(f"s210 {b} {s210[b]} < {need}")
    rho = {d: (210 if s210[d] >= X_hi - 210 else X_hi) + 1 for d in dirs - set(B)}
    for b in B:
        lam = sum(abs(z.coords(d)[b]) * rho[d] for d in rho) + 8
        if lam > s210[b]:
            bad.append(f"Z3 {b}: {lam} > {s210[b]}")
    zm = min(s210[b] / (N_hi if b in big_dirs else X_hi) for b in B)
    return not bad, bad, (n_lo, n_hi, e1m, round(zm, 3), round(nb / (n_hi / 4), 3))


if __name__ == '__main__':
    a, b, ratio = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    maxes = cc.tile_maxes(b + 10)
    types = z.tile_types(b + 10)
    A_lo, fails, k = a, 0, 0
    while A_lo < b:
        A_hi = int(A_lo * ratio) + 1
        ok, bad, info = check_interval(A_lo, A_hi, maxes, types)
        if not ok:
            fails += 1
            print('FAIL', A_lo, A_hi, info, bad, flush=True)
        if k % 50 == 0:
            print('A', A_lo, A_hi, info, flush=True)
        k += 1
        A_lo = A_hi
    print(f"DONE A in [{a}, {b}] ratio {ratio}: {k} intervals, fails {fails}", flush=True)
