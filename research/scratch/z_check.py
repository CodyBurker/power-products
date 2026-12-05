"""Fast per-n check of the balance lemma (Z) for the proof construction
(explicit_construct PAIRING = 'class', class_scheme.PROOF = True, ASSIGN = 'proof'; rules in
clean_balance.assign_proof).  Everything is computed from counts, O(#classes + #tiles) per n,
with explicit slack for the core / parity-swap perturbation.  No construction is run.

Conditions (research/proof_outline.md, (Z)), X = N // 50, P = 8 + 3 PRE prefilled blocks:
  (Zb)  #blocks >= P, and every all-basis (AB) type has cap // 2 >= PRE.
  (Zr)  nbig := #squares with max(p, q) > X is <= the room R of the routed types T0, (d5, e1).
  (Z1)  for every basis direction b: s210(b) >= N if b gets big squares (e1, e2, d5), >= X
        otherwise (d7), where s210(b) = sum of b's coefficients <= 210.  Then b is complete: it
        has a 1 and >= PRE coefficients in {1, 2}, every c <= 210 is <= 1 + PRE <= 1 + prefix,
        and every c > 210 is < N (resp. <= X) <= prefix.
  (Z3)  sum_delta |coord_b(delta)| (rho_delta + 1) + 8 <= s210(b) <= S_b for every basis b, where
        rho_delta = 210 if s210(delta) >= X - 210, else X.  Reason (residual lemma): the
        descending signed greedy on a multiset c_1 >= c_2 >= ... ends with
        |r| <= max(1, max_i (c_i - sum_{l > i} c_l))  (induction: |r_j| <= D + sum_{l > j} c_l);
        a non-basis direction has all coefficients <= X, and those > 210 are followed by all its
        coefficients <= 210, so |r| <= max(210, X - s210(delta)).
Lower bounds used:
  * caps: cap_tau = sum over tiles of type tau of Phi(A // max tile), -3 / +1 slack (k = 1
    exclusions of the core's first tiles, the parity swap).
  * #blocks: Lemma H on I = [M, top] with <= HOLES holes: >= (|I| - 7 HOLES) / 4 - 1.
  * W := #squares with max(p, q) = 210 >= rough squares (210, Delta <= 210):
    #210-pairs >= sum_rows floor(l_r / 2) - (#removed rough cells + 8); consecutive grouping by
    lo leaves >= (#210-pairs - 1) / 2 groups, of which <= A / 211 have lo-gap > 210.
  * nbig: a class square is two consecutive pairs of the merged (sorted by lo) list of pairs of
    difference d = s g; count it by its lower pair a (class s, gap g).  Its span is
    max(d, b - a) with b <= the next g-pair of class s after a, i.e. b - a <= s * (distance to
    the next g-pair in the periodic pairing pattern, table NXT).  So nbig <= sum over classes and
    gaps of #g-pairs with s g > X or s * next-distance > X (per period count from NXT, times
    #periods + 1), + #(class, g) whose LAST g-pair a may be big (b <= A, so only if
    A - a > X; a from the period tables, singleton_count.top_pair_index), + perturbed classes (<= 15 perturbed cells: 16 classes counted in both phases, + 5 phase-switch crossings per cell = 80),
    + partner squares (|S|/2 + 2), + rough squares with lo-gap > X (<= 2 A / X + 2), + T squares
    (30), + straddle squares (HOLES / 2).
  * D'Hondt: a type's share of any window of m consecutive dealt squares is
    >= cap'_tau (m - K) / sum cap' - 1 (K = #types); evaluated at nbig = 0 and nbig = bound.
Usage: python3 research/scratch/z_check.py a b [step]   (prints FAIL lines and summaries)
"""
import sys
from collections import defaultdict

sys.path.insert(0, 'research/scratch')
import capacity_check as cc  # noqa: E402
import singleton_count as sc  # noqa: E402
import square_construct as sqc  # noqa: E402

PRE, HOLES = 210, 70
B = ((1, 0, 0, 0), (0, 1, 0, 0), (-2, 0, 1, 0), (0, 2, 0, -1))
E1, E2, D5, D7 = B
RES, GAP, GAPS = sc.RES, sc.GAP, sc.GAPS

L = {}
for par in (0, 1):
    L[par] = {}
    for g in GAPS:
        idx = [i for i in range(par, 48, 2) if GAP[i] == g]
        if not idx:
            L[par][g] = None
            continue
        pos = [RES[i] for i in idx]
        L[par][g] = max((pos[(j + 1) % len(pos)] - pos[j]) % 210 or 210 for j in range(len(pos)))


def tile_types(Amax):
    out = []
    for t in sqc.hybrid_tiles_upto(Amax):
        s, b, c, d = t
        u, v = sqc.sub(sqc.vec(b), sqc.vec(s)), sqc.sub(sqc.vec(c), sqc.vec(s))
        out.append((d, (u, v)))
    return out


def coords(delta):
    a, b, c, d = delta
    return {E1: a + 2 * c, E2: b + 2 * d, D5: c, D7: -d}


# NXT[par][g] = sorted k-distances from each g-pair start (index i = par mod 2, GAP[i] = g) to the
# next g-pair start of the same pattern (cyclic, period 48 indices = 210 in k); per period.
NXT = {}
for par in (0, 1):
    NXT[par] = {}
    for g in GAPS:
        pos = [RES[i] for i in range(par, 48, 2) if GAP[i] == g]
        NXT[par][g] = sorted(((pos[(j + 1) % len(pos)] - pos[j]) % 210 or 210)
                             for j in range(len(pos))) if pos else []


def _count_big(par, g, i0, i1, t):
    """Upper bound for #{g-pairs at indices i in [i0, i1), i = par (mod 2), with next-distance
    > t}: (full periods + 1) * (#per period)."""
    lst = NXT[par][g]
    if not lst:
        return 0
    import bisect
    c = len(lst) - bisect.bisect_right(lst, t)
    if c == 0:
        return 0
    return ((i1 - i0) // 48 + 1) * c


def nbig_bound(A, X, S, parts=None):
    """Upper bound for #squares with max(p, q) > X (see module docstring)."""
    tot, extra, last = 0, [], 0
    for s, i0, i1 in sc.classes(A):
        par = i0 % 2
        hi = i0 + 2 * ((i1 - i0) // 2)
        one, both = 0, 0
        for g in GAPS:
            for pp in (par, 1 - par):
                if s * g > X:
                    c = sc.count_idx(pp, g, i0, i1)
                else:
                    c = _count_big(pp, g, i0, i1, X // s)
                if pp == par:
                    one += min(c, sc.count_idx(pp, g, i0, hi))
                both += c
            it = sc.top_pair_index(par, g, i0, hi)
            if it is not None and A + 8 - s * sc.rho(it) > X:   # b <= A + 8 (bypassed cells)
                last += 1
        tot += one
        extra.append(both - one)
    extra.sort(reverse=True)
    other = (S + 1) // 2 + 2 + 2 * (A // X) + 2 + 30 + HOLES // 2
    if parts is not None:
        parts.update(cls=tot, pert=sum(extra[:16]) + 80, last=last, other=other)
    return tot + sum(extra[:16]) + 80 + last + other


def parity_rank(keys):
    """Rank over F2 of the parity vectors u + v (mod 2) of the types (u, v)."""
    rows = []
    for u, v in keys:
        rows.append(sum(((u[i] + v[i]) % 2) << i for i in range(4)))
    rank = 0
    for bit in range(4):
        piv = next((r for r in rows if r >> bit & 1), None)
        if piv is None:
            continue
        rank += 1
        rows = [r ^ piv if r >> bit & 1 else r for r in rows if r != piv]
    return rank


CFG = dict(XFRAC=50, route=('T0', 'd5e1'), d5e1='alt', t0='2of3')   # = clean_balance.assign_proof


def orient_share(k, c):
    """Number of max = 210 squares (out of c dealt to type k) whose 210 goes to each direction."""
    u, v = k
    if {u, v} == {D7, E1}:
        return {D7: c}
    if {u, v} == {D5, E1} and CFG['d5e1'] == 'e1':
        return {E1: c}
    if {u, v} == {E1, E2} and CFG['t0'] == '2of3':   # e2 takes the larger in 2 of every 3
        return {E2: 2 * c // 3, E1: c // 3}
    if {u, v} == {E1, E2} and CFG['t0'] == 'e2':
        return {E2: c}
    if u in B and v in B:
        return {u: c // 2, v: c // 2}
    if u in B:
        return {u: c}
    if v in B:
        return {v: c}
    return {u: c // 2, v: c // 2}


def check(n, A, I, types):
    N = 2 * n
    X = N // CFG['XFRAC']
    caps = defaultdict(int)
    for m, k in types:
        if m <= A:
            caps[k] += cc.phi(A // m)
    lo = {k: max(0, c - 3) for k, c in caps.items()}
    K = len(caps)
    G = sum(caps.values())
    AB = [k for k in caps if k[0] in B and k[1] in B]
    names = {'T0': {E1, E2}, 'd5e1': {D5, E1}, 'd7e1': {D7, E1}}
    route = [k for k in AB if any(set(k) == names[r] for r in CFG['route'])]
    bad = []
    if parity_rank(caps) < 4:
        bad.append("type parity vectors do not span F2^4")
    blocks = (I - 12 - 7 * HOLES) // 4 - 1     # Lemma H interval starts at lo <= A + 13
    P = 8 + PRE * len(AB)
    if blocks < P:
        bad.append(f"blocks {blocks} < {P}")
    if any(lo[k] // 2 < PRE + 2 for k in AB):   # PRE take after <= 2 parity blocks
        bad.append("AB type too small for PRE")
    S = sc.singletons(A)[0] + 201
    nb = nbig_bound(A, X, S)
    pref = {k: (PRE if k in AB else 0) + 2 for k in caps}   # parity blocks: <= 2 per type
    R = sum(lo[k] - pref[k] for k in route)
    if nb > R:
        bad.append(f"nbig bound {nb} > routed room {R}")
    rows = 0
    for r in RES:
        cnt = (A - r) // 210 - (A // 6 - r) // 210 if A >= r else 0
        rows += max(0, cnt) // 2
    # removing h pairwise non-adjacent cells from a row loses <= h + ceil(h/2) 210-pairs
    # (AUDIT_checkers.md item 2): H <= S + 3 partner cells + 15 perturbed, <= 1.5 H + 24 overall
    p210 = rows - (3 * (S + 18) + 1) // 2 - 24
    W = (p210 - 1) // 2 - A // 211 - 1
    dirs = {d for k in caps for d in k}
    s210 = {d: 10 ** 18 for d in dirs}
    for nbig in (0, nb):
        back = {k: (-(-nbig * (lo[k] - pref[k] + 6) // max(1, R)) + 1 if k in route else 0)
                for k in caps}
        capd = {k: lo[k] - pref[k] - back[k] for k in caps}
        tot = G - sum(pref.values()) - nbig + 4 * K
        got = defaultdict(int)
        for k in caps:
            c = max(0, capd[k] * (W - K) // tot - 1)
            for d, x in orient_share(k, c).items():
                got[d] += x
        for d in dirs:
            s210[d] = min(s210[d], 210 * got[d] + (PRE if d in B else 0))
    big_dirs = {d for k in route for d in k}
    for b in B:
        need = N if b in big_dirs else X
        if s210[b] < need:
            bad.append(f"s210 {b} {s210[b]} < {need}")
    rho = {d: (210 if s210[d] >= X - 210 else X) + 1 for d in dirs - set(B)}
    lam = {}
    for b in B:
        lam[b] = sum(abs(coords(d)[b]) * rho[d] for d in rho) + 8
        if lam[b] > s210[b]:
            bad.append(f"Z3 {b}: {lam[b]} > {s210[b]}")
    margin = min(s210[b] / (N if b in big_dirs else X) for b in B)
    return not bad, bad, margin, nb / G, R / G


if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    ns, A, I = cc.all_n(b)
    types = tile_types(int(A[b - 4]) + 10)
    fails, worst = 0, None
    for n in range(a, b + 1, step):
        ok, bad, m, nbf, Rf = check(n, int(A[n - 4]), int(I[n - 4]), types)
        if not ok:
            fails += 1
            print('FAIL', n, bad, flush=True)
        if worst is None or m < worst[0]:
            worst = (round(m, 3), n, round(nbf, 3), round(Rf, 3))
        if (n - a) // step % 1000 == 0:
            print(f"n={n}: fails {fails}, worst s210/N {worst}", flush=True)
    print(f"DONE [{a}, {b}] step {step}: fails {fails}, worst {worst}", flush=True)
