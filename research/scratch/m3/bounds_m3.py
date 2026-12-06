"""Worst-case (provable-on-paper) conditions of construction M3, as functions of A (and N, hi, Atop).

No smooth-number counts are used: only
  * E subset (A/6, hi], E contains every rough number of (A/6, Atop] except possibly the rough cell
    k of the swapped-in gadget, and every integer of (Atop, hi];
  * Phi(x) >= (8x - 53)/35 (Lean `roughCount_bound`) and #gadgets of the tile with top v
    >= Phi(A/v) - 2 (Lean `gads_tile_count`);
  * the finite table of non-AB gadget types (45 types; target bound T_b, `tb.py` logic below).

Conditions (see REPORT.md):
  (T)  B_tw(A) + nsq(NEED) + NFLIP <= AB_lower(A)         twin supply
  (R)  D(NEED) <= hi - Atop                                room for the designed region
  (Tg) T_b <= S_b_lower(A) for b = e2, d5, d7             targets
Usage: python3 research/scratch/m3/bounds_m3.py [mode]   mode = sharp | lean
"""
import os
import sys
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE]
from construct_m3 import best_ladder, XMAX, NFLIP, PATCH104, C1  # noqa: E402

ROUGH = {r for r in range(210) if gcd(r, 210) == 1}
DRES = {}
for g in range(1, 11):
    R = [r for r in range(210) if not any(((r + i) % 210) in ROUGH for i in range(1, g))]
    DRES[g] = {(b - a) % 210 for a in R for b in R}

# extra possibly-twinless squares outside the per-gap sum bound:
#   10 straddling squares (one per gap value touching (Atop, B]), 1 square containing the pair
#   around the missing rough swap cell, 1 for the shape (1,2), 8 patch squares, 26 window squares
C_EXTRA = 10 + 1 + 1 + 8 + 26
# target bounds per direction: sum over the 45 non-AB types of the max |coordinate| of the X
# defect with a block, plus twice the max (two gadgets of the parity type), computed by tb.py
TB = None


def K(g, span, refined=True):
    """Max number of distinct q (q >= g + 1, and q mod 210 in DRES[g] if refined) with
    sum (q + g + 1) <= span: bound for the twinless squares of gap g inside (A/6, Atop]."""
    s = k = 0
    q = g + 1
    while True:
        if refined and q % 210 not in DRES[g]:
            q += 1
            continue
        if s + q + g + 1 > span:
            return k
        s += q + g + 1
        k += 1
        q += 1


def phi_lo(x):
    return max(0, -(-(8 * x - 53) // 35))


def ab_lower(A):
    return sum(max(0, phi_lo(A // v) - 2) for v in (6, 10, 18))


def target_bounds():
    global TB
    if TB is None:
        import square_construct as sc
        from m3_layout import layout
        from construct_m3 import as_basis, to_basis
        types = set()
        for n in (20000, 100000, 300000):
            for t, k in layout(n)['bs']:
                u = sc.sub(sc.vec(t[1]), sc.vec(t[0]))
                v = sc.sub(sc.vec(t[2]), sc.vec(t[0]))
                if not (as_basis(u) and as_basis(v)):
                    types.add((u, v))
        per = []
        for u, v in types:
            cu, cv = to_basis(u), to_basis(v)
            per.append({b: max(abs(P * cv[b] + Q * cu[b]) for P, Q in ((1, 2), (2, 1)))
                        for b in cu})
        TB = {b: sum(p[b] for p in per) + 2 * max(p[b] for p in per) for b in per[0]}
        TB['ntypes'] = len(types)
    return TB


def conditions(A, hiN, room, Atop, refined=True):
    """hiN: largest possible hi (sets NEED, the ladder); room: smallest possible hi - Atop."""
    span = Atop - (A + 5) // 6 + 1
    Ks = [K(g, span, refined) for g in range(1, 11)]
    btw = sum(Ks) + C_EXTRA
    NEED = hiN - (A + 5) // 6
    lp = best_ladder(NEED, 4 * (XMAX + NFLIP), PATCH104)
    ab = ab_lower(A)
    tb = target_bounds()
    s_lo = {'e2': phi_lo(A // 6) - 2, 'd5': phi_lo(A // 10) - 2, 'd7': phi_lo(A // 18) - 2}
    out = dict(A=A, Btw=btw, Ks=Ks, nsq=lp['nsq'], AB_lo=ab,
               mT=ab - btw - lp['nsq'] - NFLIP, D=lp['length'], mR=room - lp['length'],
               mTg=min(s_lo[b] - tb[b] for b in s_lo), mOnes=lp['nsq'] - 1 - 3 * C1)
    out['ok'] = out['mT'] >= 0 and out['mR'] >= 0 and out['mTg'] >= 0 and out['mOnes'] >= 0
    return out


def model(A, mode):
    """Worst-case (hiN, room, Atop) for given A.
    lean : current Lean `layout` facts only: 103 A <= 100 (N - j) (so hi - A >= 0.03 A),
           n <= A + 16 (so hi <= N <= 2A + 32), Del <= A + 100 (so Atop <= A + 100).
    sharp: sharper layout facts, CONJ for Lean, CHECKED (layout_facts.py) for n = 10000..40000
           step 7: hi - A >= 0.045 A (measured min 0.0473; 0.0389 near n = 5085),
           hi <= 1.06 A (measured max 1.053), Atop <= A + 100 (measured max 98)."""
    if mode == 'lean':
        return 2 * A + 32, -(-3 * A // 100) - 100, A + 100
    return int(1.06 * A) + 1, int(0.045 * A) - 100, A + 100


def check_A(A, mode, refined=True):
    hiN, room, Atop = model(A, mode)
    return conditions(A, hiN, room, Atop, refined)


def threshold(mode, lo, hi_, refined=True):
    """Largest failing A in [lo, hi_] (step 1) and the binding condition there."""
    bad = None
    for A in range(hi_, lo - 1, -1):
        c = check_A(A, mode, refined)
        if not c['ok']:
            return A, c
    return bad, None


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'sharp'
    if len(sys.argv) > 3:
        A, c = threshold(mode, int(sys.argv[2]), int(sys.argv[3]), refined=len(sys.argv) < 5)
        print(mode, 'refined' if len(sys.argv) < 5 else 'crude', 'largest failing A in range:', A, c)
        sys.exit()
    print('target bounds', target_bounds())
    last_bad = None
    A = 4000
    while A <= 3_000_000:
        for refined in (True, False):
            c = check_A(A, mode, refined)
            if refined and not c['ok']:
                last_bad = A
            if A % 10000 == 0 or (A < 40000 and A % 2000 == 0):
                print(mode, 'refined' if refined else 'crude  ', A, 'OK  ' if c['ok'] else 'fail',
                      {k: c[k] for k in ('Btw', 'nsq', 'AB_lo', 'mT', 'D', 'mR', 'mTg', 'mOnes')},
                      'Ks', c['Ks'], flush=True)
        A += 1000 if A < 100000 else 25000
    print('last failing A (refined, scan step 1000 below 1e5, 25000 above):', last_bad)
