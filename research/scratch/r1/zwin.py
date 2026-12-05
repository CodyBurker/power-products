"""R1: a (Z) condition for small n built on EXACT window counts (proposal Z-W).

Construction changes assumed (all explicit, tested end to end in e2e_two.py):
  * two-stage grouping of class pairs (r1/class_scheme_ni.py, TWOSTAGE): the class's own pairs of
    equal difference are grouped first, so almost all class squares ("stage 1") have shapes that
    are periodic in the class index and can be counted per class from the period tables;
  * no PRE blocks: after the <= 4 parity types (2 blocks each) and the big squares (max > X, to
    T0 and (d5, e1)), ALL squares, blocks included, are dealt by D'Hondt in sorted order;
  * orientation by a global rotation per type: T0: e2, e2, e1; (d5, e1): d5, e1; (d7, e1): d7, e1,
    e1, e1; one-basis types: the basis direction; others alternate.
Lemmas used (to be proven): the D'Hondt window lemma (AUDIT_tables, proven on paper), the dyadic
completeness criterion (Lemma C*: 1 in C and sum_{c <= 2^j} c >= 2^(j+1) - 1 for every 2^j < max C
=> C complete), Lemma R and Z* (Lean).
Lower bounds used here (all counts that Lean would compute per n):
  * window counts m_j = #regular squares with max in (2^(j-1), 2^j] (j >= 2), up to X; window 1 =
    blocks (Lemma H count); rough window: W_lb = (p210 - 1)//2 - A//211 - 1 squares with max 210
    (p210 = exact number of 210-pairs of the rough rows, computable from the partner list);
  * big-square bound nb = stage-1 squares with max > X (exact) + all stage-2 class squares + partner
    squares + 30 T + 35 hole squares + 2A/X + 2 rough.
In this script the 'exact' quantities are read off the real construction (they are the values a
period-table computation must reproduce); irregular squares are never counted in a window.
Usage: python zwin.py a b step"""
import sys
from collections import defaultdict, Counter
sys.path.insert(0, 'scripts')
sys.path.insert(0, 'research/scratch/r1')
sys.path.insert(0, 'research/scratch')
import class_scheme_ni as csn     # noqa: E402
sys.modules['class_scheme'] = csn
import explicit_construct as ec   # noqa: E402
import clean_balance as cb        # noqa: E402
import z_check as zc              # noqa: E402
ec.PAIRING[0] = 'class'
ec.ASSIGN[0] = 'proof'
csn.PROOF[0] = True
csn.NONISO[0] = False
csn.TWOSTAGE[0] = True
CAP = {}
_bal = cb.balance_clean
_asg = cb.assign_proof


def bal(gads, swap):
    CAP['gads'] = gads
    return _bal(gads, swap)


def asg(info, squares, N):
    CAP['info'] = info
    return _asg(info, squares, N)


cb.balance_clean = bal
cb.assign_proof = asg
B = zc.B
E1, E2, D5, D7 = B
ROT = {frozenset((E1, E2)): {E2: (2, 3), E1: (1, 3)}, frozenset((D5, E1)): {D5: (1, 2), E1: (1, 2)},
       frozenset((D7, E1)): {D7: (1, 4), E1: (3, 4)}}


def larger_count(k, d, c):
    """lower bound for #squares (of c consecutive ones of type k) whose larger coefficient goes to
    direction d."""
    u, v = k
    fs = frozenset(k)
    if fs in ROT:
        a, b = ROT[fs][d]
        return c * a // b
    if u in B and v not in B:
        return c if d == u else 0
    if v in B and u not in B:
        return c if d == v else 0
    return c // 2


def analyse(n):
    CAP.clear()
    csn.STAGE.clear()
    sol, msg = ec.construct(n)
    if sol is None:
        return None, msg
    st = ec.ROW_STATS[0]
    N = 2 * n
    X = N // 50
    A = int(msg.split('A=')[1].split()[0])
    info = CAP['info']
    caps = Counter(info)
    K = len(caps)
    AB = [k for k in caps if k[0] in B and k[1] in B]
    route = [k for k in AB if frozenset(k) in (frozenset((E1, E2)), frozenset((D5, E1)))]
    S1 = csn.STAGE['S1']
    stage2 = csn.STAGE.get('stage2', 0)
    I = st['top'] - st['M'] + 1
    blocks = (I - 12 - 7 * st['holes']) // 4 - 1
    W = (csn.STAGE['p210'] - 1) // 2 - A // 211 - 1
    npart = st['even_pairs']
    nb = sum(1 for _, p, q in S1 if max(p, q) > X) + stage2 + npart + 30 + 35 + 2 * (A // X) + 2
    # windows: list of (lo, hi, count, larger value lower bound, smaller value lower bound)
    J = X.bit_length()
    wins = [(0, 2, max(0, blocks - 8), 2, 1)]
    cnt = Counter()
    for _, p, q in S1:
        m = max(p, q)
        if 2 < m <= X:
            cnt[(m - 1).bit_length()] += 1
    for j in range(2, J + 1):
        lo, hi = 2 ** (j - 1), min(2 ** j, X)
        if lo >= X:
            break
        wins.append((lo, hi, cnt[j], lo + 1, 1))
    wins.append((209, 210, max(0, W), 210, 2))
    wins.sort(key=lambda w: w[1])
    pref = {k: 0 for k in caps}
    # parity types: 2 blocks each to <= 4 types (as assign_proof)
    pr = sorted(caps, key=lambda k: -caps[k])[:4]
    for k in pr:
        pref[k] = 2
    R = sum(caps[k] - pref[k] for k in route)
    ok, why = True, []
    if nb > R:
        ok = False
        why.append(f"Zr nb {nb} > room {R}")
    dirs = {d for k in caps for d in k}
    Lfin, chain_ok, worst = {}, {}, {}
    for d in dirs:
        Lfin[d] = 10 ** 18
        chain_ok[d] = True
        worst[d] = 10.0
    for nbig in (0, nb):
        back = {k: (-(-nbig * (caps[k] - pref[k]) // max(1, R)) + 1 if k in route else 0)
                for k in caps}
        capd = {k: max(0, caps[k] - pref[k] - back[k]) for k in caps}
        tot = sum(capd.values())
        mass = defaultdict(list)     # d -> list of (hi, mass of the window)
        for lo, hi, m, vl, vs in wins:
            add = defaultdict(int)
            for k in caps:
                c = max(0, capd[k] * (m - K) // max(1, tot) - 1)
                if c == 0:
                    continue
                for d in set(k):
                    ell = larger_count(k, d, c)
                    add[d] += ell * vl + (c - ell) * vs
            for d in dirs:
                mass[d].append((hi, add[d]))
        for d in dirs:
            need_top = N if d in (E1, E2, D5) else X
            L = 0
            for hi, ms in mass[d]:
                L += ms
                # elements in (hi, 2 hi] (capped at need_top) need L >= that - 1
                req = min(2 * hi, need_top) - 1
                if hi < need_top:
                    worst[d] = min(worst[d], L / req)
                    if L < req:
                        chain_ok[d] = False
            Lfin[d] = min(Lfin[d], L)
    for b in B:
        if not chain_ok[b]:
            ok = False
    rho = {d: (1 if chain_ok[d] else X) + 1 for d in dirs - set(B)}
    for b in B:
        lam = sum(abs(zc.coords(d)[b]) * rho[d] for d in rho) + 8
        if lam > Lfin[b]:
            ok = False
            why.append(f"Z3 {B.index(b)} {lam} > {Lfin[b]}")
    ncomplete = sum(chain_ok[d] for d in dirs - set(B))
    return ok, dict(A=A, I=I, blocks=blocks, W=W, nb=nb, R=R, K=K,
                    basis_chain=[round(worst[b], 2) for b in B],
                    basis_final_over_need=[round(Lfin[b] / (N if b != D7 else X), 2) for b in B],
                    nonbasis_complete=f"{ncomplete}/{len(dirs) - 4}", why=why)


if __name__ == '__main__':
    a, b, step = map(int, sys.argv[1:4])
    last = None
    for n in range(a, b + 1, step):
        ok, d = analyse(n)
        if not ok:
            last = n
        print(n, 'OK' if ok else 'FAIL', d, flush=True)
    print('LASTFAIL', a, b, step, last)
