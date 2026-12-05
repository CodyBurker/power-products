"""Exact singleton count |S| of the class scheme (SINGLE = 'top', ABSORB = 'pairs') from the class
structure alone, in O(#classes) per n (period tables mod 210), and the absorber inequality (E1).

Class s (7-smooth, s >= 2, tile max m(s) > s): K_s = 7-rough k in (A/m(s), A/s]; with global rough
indexing rho_0 = 1 < rho_1 = 11 < ..., K_s = {rho_i : i0 <= i < i1}, i0 = Phi(A // m), i1 = Phi(A // s).
SINGLE = 'top': pairs (rho_i, rho_{i+1}) for i = i0, i0 + 2, ...; the gap of that pair is
GAP[i mod 48]; differences in x-space are s * gap.  Then
    |S| = #{s : |K_s| odd} + 2 * #{D : total multiplicity of D odd}   (+ <= 3 from the parity fix).
(E1) sufficient condition (proof_outline.md): (M - A/6 - D) > 168 |S| + 420 for every pair
distance D <= (M - A/6) / 2, where M = A + 1.
Usage: python3 research/scratch/singleton_count.py n [n ...]
"""
import sys
from collections import defaultdict
from math import gcd

sys.path.insert(0, 'research/scratch')
import capacity_check as cc  # noqa: E402

RES = [r for r in range(1, 211) if gcd(r, 210) == 1]          # rho_0..rho_47 of the first period
GAP = [(RES[(i + 1) % 48] + (210 if i == 47 else 0)) - RES[i] for i in range(48)]
GAPS = sorted(set(GAP))
# CNT[par][d][j] = #{0 <= i < j : i = par (mod 2), GAP[i mod 48] = d}, j in 0..96
CNT = {par: {d: [0] * 97 for d in GAPS} for par in (0, 1)}
for par in (0, 1):
    for d in GAPS:
        for j in range(96):
            CNT[par][d][j + 1] = CNT[par][d][j] + (j % 2 == par and GAP[j % 48] == d)


def count_idx(par, d, lo, hi):
    """#{lo <= i < hi : i = par (mod 2), GAP[i mod 48] = d}."""
    def F(x):   # count in [0, x)
        q, r = divmod(x, 96)
        return q * CNT[par][d][96] + CNT[par][d][r]
    return F(hi) - F(lo) if hi > lo else 0


def smooth_tile_max():
    """Map s -> max(tile(s)) for the hybrid tiling (all 7-smooth s up to a bound)."""
    import json
    from hybrid_tiling import t0_mins
    D = json.load(open('data/tilings/hybrid_S1000.json'))
    fin = [tuple(t) for t in D['tiles']]
    cache = {}
    for t in fin:
        for x in t:
            cache[x] = t[3]
    return D['S0'], cache, t0_mins


_TM = []


def tile_max(s):
    if not _TM:
        _TM.append(smooth_tile_max())
    S0, fin, _ = _TM[0]
    if s in fin:
        return fin[s]
    # T0 tile of s: s = 4^a 9^b 5^c 7^d * {1, 2, 3, 6}
    v2 = v3 = 0
    x = s
    while x % 2 == 0:
        x //= 2
        v2 += 1
    while x % 3 == 0:
        x //= 3
        v3 += 1
    base = s // (2 ** (v2 % 2) * 3 ** (v3 % 2))
    return 6 * base


def smooth_upto(X):
    out = []
    a = 1
    while a <= X:
        b = a
        while b <= X:
            c = b
            while c <= X:
                d = c
                while d <= X:
                    out.append(d)
                    d *= 7
                c *= 5
            b *= 3
        a *= 2
    return sorted(out)


def singletons(A):
    odd = 0
    mult = defaultdict(int)
    for s in smooth_upto(A):
        if s == 1:
            continue
        m = tile_max(s)
        if m == s:
            continue
        i0, i1 = cc.phi(A // m), cc.phi(A // s)
        if i1 <= i0:
            continue
        size = i1 - i0
        odd += size % 2
        hi = i0 + size - size % 2          # pairs start at i0, i0+2, ..., hi-2
        for d in GAPS:
            c = count_idx(i0 % 2, d, i0, hi)
            if c % 2:
                mult[s * d] += 1
    L = sum(1 for v in mult.values() if v % 2)
    return odd + 2 * L, odd, L


if __name__ == '__main__':
    mx = cc.tile_maxes(4 * 10 ** 6)
    for n in map(int, sys.argv[1:]):
        A, j = cc.A_of_n(n, mx)
        S, odd, L = singletons(A)
        rng = A + 1 - A / 6
        print(n, 'A', A, '|S|', S, '(odd classes', odd, 'leftover diffs', L, ')',
              'E1 margin', round(rng / 2 - (168 * (S + 3) + 420)), flush=True)


# ---- positions (proof variant: top singletons, top leftover pairs) and the exact (E1) check ----
def rho(i):
    return 210 * (i // 48) + RES[i % 48]


# LAST[par][d][r]: for r in 0..95, the largest j <= r with j = par (mod 2), GAP[j % 48] = d, else -1
LAST = {par: {d: [-1] * 96 for d in GAPS} for par in (0, 1)}
for par in (0, 1):
    for d in GAPS:
        last = -1
        for r in range(96):
            if r % 2 == par and GAP[r % 48] == d:
                last = r
            LAST[par][d][r] = last


def top_pair_index(par, d, lo, hi):
    """Largest i in [lo, hi) with i = par (mod 2) and GAP[i mod 48] = d, or None."""
    if hi <= lo or LAST[par][d][95] == -1:   # empty pattern (e.g. odd parity, gap 8 or 10)
        return None
    x = hi - 1
    q, r = divmod(x, 96)
    j = LAST[par][d][r]
    i = 96 * q + j if j >= 0 else 96 * (q - 1) + LAST[par][d][95]
    return i if i >= lo else None


_SM = {}


def classes(A):
    out = []
    for s in smooth_upto(A):
        if s == 1:
            continue
        if s not in _SM:
            _SM[s] = tile_max(s)
        m = _SM[s]
        if m == s:
            continue
        i0, i1 = cc.phi(A // m), cc.phi(A // s)
        if i1 > i0:
            out.append((s, i0, i1))
    return out


def singleton_positions(A):
    sing = []
    mult = defaultdict(int)
    top = {}
    for s, i0, i1 in classes(A):
        size = i1 - i0
        if size % 2:
            sing.append(s * rho(i1 - 1))
        hi = i0 + size - size % 2
        for d in GAPS:
            c = count_idx(i0 % 2, d, i0, hi)
            if c:
                mult[s * d] += c
                i = top_pair_index(i0 % 2, d, i0, hi)
                lo = s * rho(i)
                if lo > top.get(s * d, -1):
                    top[s * d] = lo
    for D, c in mult.items():
        if c % 2:
            sing += [top[D], top[D] + D]
    return sing


def e1_check(n, A, slack_S=8, slack_kill=24):
    """Exact (E1) check for the proof variant: returns (ok, worst margin, |S|, Dmax)."""
    sing = singleton_positions(A)
    M = A + 1
    alpha = A // 6 + 1
    # parity fix: <= 3 elements from the bottom of I; they sit at M.. (top of the sorted lists)
    ext = []
    while (sum(1 for y in sing + ext if y % 2) % 2 or
           sum(1 for y in sing + ext if y % 2 == 0) % 2):
        ext.append(M + len(ext))
    ys = sorted(sing + ext)
    from class_scheme import pair_singletons
    pairs = pair_singletons(ys)
    worst = None
    Dmax = 0
    for i, (a, b) in enumerate(pairs):
        D = b - a
        Dmax = max(Dmax, D)
        if D == 210:            # the code would look for a partner pair inside one row
            return False, -10 ** 9, len(sing), D
        avail = 15 * ((M - alpha - D) // 210) - 12 * i - slack_kill - 6 * slack_S
        if worst is None or avail < worst:
            worst = avail
    return worst > 0, worst, len(sing), Dmax


def t0_gap_bound(A, A_hi=None):
    """Upper bound for the distance D of any singleton pair, robust to the parity swap.
    Facts: (i) every element of E below M lies in (A/6, A] (min tile / max tile >= 1/6 for every
    tile, data/tilings/hybrid_S1000.json and T0); (ii) a T0-min s (4^a 9^b 5^c 7^d > S0) in
    (A/5, A] is the size-1 class {s} (k in (A/6s, A/s], so k = 1 only), hence a singleton;
    the parity swap can delete at most one of them (the new gadget may contain one T0-min as a
    cell; the removed gadget never adds an element to such a class).  Let g = the largest
    distance between same-parity points of {floor(A/6)} + {T0-mins in (A/5, A]} + {A + 3} after
    deleting any one T0-min (bounded by the max two-step gap g of the full set).  Pairs
    (class_scheme.pair_singletons) lie within 4 consecutive same-parity singletons y_i..y_{i+3};
    the singletons contain the T0-mins minus one, so y_{i+3} - y_i <= (3-step gap of the T0-mins
    minus one) <= (4-step gap of the T0-mins) <= 2 g.  All singletons lie in (A/6, A + 12]
    (M <= A + 9, ext elements <= M + 2).  With A_hi: a bound valid for every A in [A, A_hi]
    (T0-mins in (A_hi/5, A], ends A/6 and A_hi + 12)."""
    from hybrid_tiling import t0_mins
    A_lo, A_hi = A, A_hi or A
    xs = [x for x in t0_mins(A_lo) if A_hi / 5 < x <= A_lo and x > S0_]
    g = 0
    for par in (0, 1):
        ys = sorted(x for x in xs if x % 2 == par)
        if len(ys) < 4:          # >= 3 after the swap deletion, so the parity list has >= 4
            return None
        ys = [A_lo // 6] + ys + [A_hi + 12]   # top: M <= A + 9, ext elements up to M + 2
        g = max(g, max(ys[i + 1] - ys[i - 1] for i in range(1, len(ys) - 1)))
    return 2 * g


S0_ = 1000


def e1_check_robust(n, A, slack_S=198, slack_kill=24):
    """(E1) with the perturbation slack: <= 15 perturbed cells (4 + 4 of the parity swap, <= 7
    elements of E in (A, A + 8) bypassed by M), each changing |S| by <= 11 (class parity +-1,
    <= 5 difference multiplicities +-2), plus <= 3 parity elements: |S| <= |S_ideal| + 198;
    every pair distance <= t0_gap_bound(A).  Returns (ok, margin)."""
    ok, m, S, Dmax = e1_check(n, A, slack_S, slack_kill)
    Db = t0_gap_bound(A) or 10 ** 12
    M, alpha = A + 1, A // 6 + 1
    npairs = (S + slack_S + 3) // 2 + 1
    margin = 15 * ((M - alpha - Db) // 210) - 12 * npairs - slack_kill
    return margin > 0, margin
