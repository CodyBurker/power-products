"""Twin-supply (T) levers below A0 (research/m4/levers/report.md, levers a, b).

M3 (T):   #AB >= nsq + 3 + T,  T <= sum_g K_g(span) + 19,  #AB >= sum_{v=6,10,18} (Phi(A/v) - 2).

Lever b1 (zero-sum quads, same gap family, same gadget type).  Squares have all 8 orientations
(+-p, +-q, either order), so four non-AB gadgets of one type (u, v) with squares (g, q_a), (g, q_b),
(g, q_c), (g, q_d), q_a + q_b = q_c + q_d, oriented (g, q_a), (g, q_b), (-g, -q_c), (-g, -q_d) have
total defect 2g v - 2g v + (q_a + q_b - q_c - q_d) u = 0.  Extract such quads from the twinless
q's of each family until none is left: the remainder is a Sidon set, so its i-th smallest element
is >= q_1 + i(i-1)/2 (distinct differences), giving the bound Sid_g(s) below.  A quad needs two
same-type pairs of non-AB gadgets: capacity H = sum_types floor(NP_type / 2),
NP_type >= floor((Phi(A/top) - 2) / 2) (gads_tile_count; star type one pair less).
  T_eff = max(sum_g K_g - 4 H, sum_g min(K_g, Sid_g)) + 19.
Lever a (D2, half-AB pairs): the half-AB types (tops 20, 70, 150 -> d5; 108, 144 -> d7; the
5 types with exactly one basis direction) take two same-family squares (g, q), (g, q') with g on
the non-basis direction (+g, -g) and q, q' as free-signed coefficients of d5 / d7.  Completeness of
d5 / d7 is automatic for q <= Qcap := (base sum of that direction) = Phi(A/v) - 3 (v = 10, 18);
larger q stay in the absorber.  h2 = sum over half tops (Phi(A/top) - 2) gadgets.
  demand_D2 = max(sum K_g + 10 - h2, sum_g min(K_g, L_g) + 10) + 19,
  L_g = max # distinct admissible q > Qcap with sum (q + g + 1) <= s, 10 = one unpaired per family.
Usage: tlevers.py lo hi   -> largest failing A for (T) under each lever (exact K_g, exact layout
                            NEED for nsq), and a table.
"""
import sys
from common import Phi, cdiv, gc, span, supply, Kex, TF, ladder
from cmap import n0_of_A
from facts import TILES, typ, val, AB1, AB2, AB3, E1, E2, D5, D7, STAR

BN = [E1, E2, D5, D7]
BN += [tuple(-x for x in b) for b in BN]
TYPES = {}
for t in TILES:
    ty = typ(t)
    if ty in (AB1, AB2, AB3):
        continue
    TYPES.setdefault(ty, []).append(val(t[3]))
HALF = {ty: tops for ty, tops in TYPES.items() if ty[0] in BN or ty[1] in BN}
FULL = {ty: tops for ty, tops in TYPES.items() if ty not in HALF}
assert len(TYPES) == 45 and len(HALF) == 8


def type_count_lo(tops, A):
    return max(0, max(Phi(A // v) - 2 for v in tops))


def NP(ty, tops, A):
    p = type_count_lo(tops, A) // 2
    if ty == STAR:
        p -= 1
    return max(0, p)


def H(A, types):
    return sum(NP(ty, tops, A) // 2 for ty, tops in types.items())


def adm(g):
    """admissible q >= g + 1 (q mod 210 in D_g), increasing (generator)."""
    q = g + 1
    while True:
        if q % 210 in TF.DG[g]:
            yield q
        q += 1


_A = {}


def adm_list(g, n=4000):
    if g not in _A:
        it = adm(g)
        _A[g] = [next(it) for _ in range(n)]
    return _A[g]


def sid(g, s):
    """max k: sum_{i<=k} (max(a_i, a_1 + ceil(i(i-1)/4)) + g + 1) <= s.  Weak-Sidon remainder (no
    a+b=c+d with a,b,c,d distinct): every difference occurs <= 2 times, so q_i - q_1 >= ceil(C(i,2)/2);
    plus the rank lemma q_i >= a_i."""
    a = adm_list(g)
    tot, k = 0, 0
    while True:
        i = k + 1
        q = max(a[i - 1], a[0] + cdiv(i * (i - 1), 4))
        if tot + q + g + 1 > s:
            return k
        tot += q + g + 1
        k += 1


def L_big(g, s, qcap):
    """max # distinct admissible q > qcap with sum (q + g + 1) <= s."""
    tot, k = 0, 0
    for q in adm_list(g):
        if q <= qcap:
            continue
        if tot + q + g + 1 > s:
            return k
        tot += q + g + 1
        k += 1


def h2(A):
    return sum(Phi(A // v) - 2 for tops in HALF.values() for v in tops[:1])


def evalA(A, extra=19):
    g_ = gc(A)
    s = span(A)
    NEED = 8 * g_ - 8 - cdiv(A, 6)
    nsq = ladder(NEED, 4)[1]
    sup = supply(A)
    K = {g: Kex(g, s) for g in range(1, 11)}
    SK = sum(K.values())
    base = nsq + 3
    m3 = sup - base - SK - extra
    Hall = H(A, TYPES)
    S_sid = sum(min(K[g], sid(g, s)) for g in K)
    b1 = sup - base - (max(SK - 4 * Hall, S_sid) + extra)
    qcap = min(Phi(A // 10), Phi(A // 18)) - 3
    hh = h2(A)
    SL = sum(min(K[g], L_big(g, s, qcap)) for g in K)
    a = sup - base - (max(SK + 10 - hh, SL + 10) + extra)
    Hf = H(A, FULL)
    # combination: D2 on the half types (small q), quads on the full types, Sidon remainder
    comb_dem = max(SK + 10 - hh - 4 * Hf, min(S_sid, SL) + 10)
    ab = sup - base - (comb_dem + extra)
    return dict(A=A, s=s, sup=sup, nsq=nsq, SK=SK, H=Hall, Sid=S_sid, h2=hh, SL=SL, Hf=Hf,
                m3=m3, b1=b1, a=a, ab=ab)


if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    rows = [evalA(A) for A in range(lo, hi + 1)]
    for k in ('m3', 'b1', 'a', 'ab'):
        bad = [r['A'] for r in rows if r[k] < 0]
        last = max(bad) if bad else None
        print(f"(T) lever {k:3s}: largest failing A = {last}, n0 = {n0_of_A(last + 1) if last else '<=' + str(n0_of_A(lo))}")
    for r in rows:
        if r['A'] % 1000 == 0 or r['A'] in (12810, 16122):
            print(r)
