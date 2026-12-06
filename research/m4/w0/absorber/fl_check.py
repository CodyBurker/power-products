"""Real-data check of the provable two-stage floating ladder FL2 (notes.md §2-§3).  Untrusted aid.

For n: M3 layout, B = hi - 108, gap pairing of E ∩ [1, B] (gp_aux rule, as w1_check.py), P = starts
of the gap-1 pairs inside gap-1 squares.  Parameters (R1, R2, Tcap1, Tcap2, seed b) come from the
WORST-CASE plan fl_worst.two_stage(A, delta) (they do not look at the data).  Then:
  * checks the density hypotheses on the data: stage 2: every (X - delta, X] with
    floor((A+1)/2) + 2 delta <= X <= A holds a start of P; stage 1: every (X - 5, X] in its range;
  * also checks the residue certificate: every 3-run of E in (A/2, A] with smooth parts in
    {1,2,3,4} (x mod 2520 in the run table) and no Del cell contains a start of a gap-1 NbPair;
  * runs the FL rule (T = min(S + 2 - delta, Tcap), X = min(u - T, y_prev - 2), y = largest start
    <= X) and checks Q <= S + 1 at every step, y > X - delta, disjointness, final S >= max q of
    every non-ladder square (and >= the weak NEED = 2A + 26 - ceil(A/6) - 1 of the plan),
    Complete(1 :: Q's), and that >= b + 51 natural blocks survive.
Usage: fl_check.py n1 n2 [step] [delta]"""
import bisect
import os
import sys
from collections import defaultdict
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import construct_nt as nt  # noqa: E402  (cwd = repo root)
from fl_worst import two_stage  # noqa: E402

DF = 5


def gap_pairing(L):
    groups = defaultdict(list)
    for a, b in zip(L[0::2], L[1::2]):
        groups[b - a].append(a)
    SQ, LP = [], []
    for g, xs in groups.items():
        xs.sort()
        if len(xs) % 2:
            LP.append((xs.pop(0), g))
        for a1, a2 in zip(xs[0::2], xs[1::2]):
            SQ.append((a1, g, a2 - a1))
    return SQ, LP


def complete(desc):
    s = 0
    for c in reversed(desc):
        if c > s + 1:
            return False
        s += c
    return True


def run_stage(S, uppers, starts, delta, Tcap, c, used, log):
    """uppers: list used in decreasing order; starts: sorted list of available lower starts."""
    yprev = c + 2
    Qs = []
    for u in uppers:
        T = min(S + 2 - delta, Tcap)
        assert T >= 1, ('T', T)
        X = min(u - T, yprev - 2)
        i = bisect.bisect_right(starts, X) - 1
        while i >= 0 and starts[i] in used:
            i -= 1
        assert i >= 0, 'no lower start'
        y = starts[i]
        assert y > X - delta, ('density', X, y, delta)
        assert y + 1 < u
        Q = u - y
        assert T <= Q <= S + 1, ('Q bound', T, Q, S)
        used.add(y)
        used.add(u)
        Qs.append(Q)
        S += Q
        yprev = y
    log.append(S)
    return S, Qs


def check(n, delta=127):
    Lay = nt.layout(n)
    A, Atop, hi = Lay['A'], Lay['Atop'], Lay['hi']
    if A + 210 > hi:
        return dict(n=n, ok=False, why='room')
    plan = two_stage(A, delta)
    if plan.get('fail'):
        return dict(n=n, ok=False, why='plan fails', A=A)
    B = hi - 108
    E = sorted(Lay['E'])
    Es = set(E)
    L = [x for x in E if x <= B]
    SQ, LP = gap_pairing(L)
    g1 = [s for s in SQ if s[1] == 1]
    P = sorted(y for a, g, d in g1 for y in (a, a + d))
    Pset = set(P)
    # residue certificate: 3-runs with smooth parts in {1,2,3,4} in (A/2, A] contain an NbPair start
    nb = {L[2 * i]: L[2 * i + 1] for i in range(len(L) // 2)}

    def spok(x):
        for s in (1, 2, 3, 4):
            if x % s == 0 and gcd(x // s, 210) == 1:
                return True
        return False
    # Del = cells of the swap gadget g' (the last base gadget when Atop != A)
    Del = {s * Lay['bs'][-1][1] for s in Lay['bs'][-1][0]} if Atop != A else set()
    for x in range(A // 2 + 1, A - 1):
        if all(spok(x + i) for i in range(3)):
            if any((x + i) in Del for i in range(3)):
                continue
            assert all((x + i) in Es for i in range(3)), ('cert E', x)
            assert nb.get(x) == x + 1 or nb.get(x + 1) == x + 2, ('cert pair', x)
    R1, R2, T1, T2, b = plan['R1'], plan['R2'], plan['Tcap1'], plan['Tcap2'], plan['seed_blocks']
    up2 = [y for y in P if y >= A + 2][:R2]
    h2 = up2[-1] - A
    assert h2 <= 2 * R2 + 4, ('h2', h2)
    used = set()
    log = []
    S = 2 * b + 1
    Qall = []
    if R1:
        up1 = [y for y in P if y + 1 <= B][-R1:]
        c1 = up1[0] - 2
        h1 = up1[-1] - c1
        assert h1 <= 2 * R1 + 4, ('h1', h1)
        lo1 = A + h2 + 2
        st1 = [y for y in P if lo1 <= y <= c1]
        for X in range(lo1 + DF - 1, c1 + 1):          # density check, stage 1
            j = bisect.bisect_right(st1, X) - 1
            assert j >= 0 and st1[j] > X - DF, ('dens1', X)
        S, Q1 = run_stage(S, sorted(up1, reverse=True), st1, DF, T1, c1, used, log)
        Qall += Q1
    assert S >= max(h2 + delta - 2, delta), ('stage1 short', S)
    Xlo = (A + 1) // 2 + 2 * delta
    st2 = [y for y in P if (A + 1) // 2 < y <= A]
    for X in range(Xlo, A + 1):                       # density check, stage 2
        j = bisect.bisect_right(st2, X) - 1
        assert j >= 0 and st2[j] > X - delta, ('dens2', X)
    S, Q2 = run_stage(S, sorted(up2, reverse=True), st2, delta, T2, A, used, log)
    Qall += Q2
    # remaining squares: other gap squares; gap-1 pairs not used re-matched consecutively
    rest_pairs = sorted(y for y in P if y not in used)
    rest1 = [(a, 1, c - a) for a, c in zip(rest_pairs[0::2], rest_pairs[1::2])]
    other = [s for s in SQ if s[1] != 1]
    qmax = max(max(d, g) for a, g, d in other + rest1)
    blocks_left = sum(1 for a, g, d in g1 if g == 1 and d == 2 and a not in used and a + 2 not in used)
    seq = sorted(Qall + [2] * b + [1], reverse=True)
    ok = (S >= qmax and S >= plan['NEED'] and complete(seq) and blocks_left >= b + 51)
    return dict(n=n, A=A, hiA=hi - A, ok=ok, Lad=b + R1 + R2, b=b, R1=R1, R2=R2, S=S, qmax=qmax,
                NEEDweak=plan['NEED'], blocks_left=blocks_left, stages=log)


if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    st = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    d = int(sys.argv[4]) if len(sys.argv) > 4 else 127
    for n in range(a, b + 1, st):
        try:
            print(check(n, d), flush=True)
        except (AssertionError, StopIteration, KeyError, IndexError) as e:
            print(dict(n=n, ok=False, why=repr(e)[:150]), flush=True)
