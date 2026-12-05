"""R1: (Z) variants of z_check.check (same lemmas, parametrised accounting / rules).

  cur   : z_check.check as it stands (S = S_ideal + 201, perturbation term in nbig, H = S + 18).
  exact : exact accounting of the configuration: S = S_ideal + 3 (parity elements only), no
          perturbed-class term in nbig, H = S + 3 + 2.  (For the actual configuration the exact
          values would be computed per n; the sample in e1var_actual shows |S_act - S_id| small.)
  orient: exact + orientation rules re-balanced (fractions FR): (d7, e1): d7 takes the larger
          in 1 of 4 only (was: always), e1 in the others.
  route : orient + the max = 210 squares go only to the AB types (D'Hondt among them, after the big
          squares), so W (lower bound of #rough 210-squares) is shared by 3 types instead of K = 48;
          orientation fractions FR['route'].
Prints per n: ok flags and min_b s210(b)/need(b), and which conditions fail (Zb reported apart).
Usage: python zvar.py a b step
"""
import sys
from collections import defaultdict
sys.path.insert(0, 'research/scratch')
import capacity_check as cc   # noqa: E402
import singleton_count as sc  # noqa: E402
import z_check as zc          # noqa: E402

B = zc.B
E1, E2, D5, D7 = B
PRE = zc.PRE


# orientation fractions (larger coefficient to: e2 in T0, d5 in (d5, e1), d7 in (d7, e1))
FR = {'orient': (2 / 3, 1 / 2, 1 / 4), 'route': (0.55,0.7,0.4)}


def share(k, c, var):
    u, v = k
    if var in ('cur', 'exact'):
        return zc.orient_share(k, c)
    t, p5, p7 = FR[var]
    if {u, v} == {D7, E1}:
        return {D7: int(c * p7), E1: c - int(c * p7) - 1}
    if {u, v} == {E1, E2}:
        return {E2: int(c * t), E1: c - int(c * t) - 1}
    if {u, v} == {D5, E1}:
        return {D5: int(c * p5), E1: c - int(c * p5) - 1}
    return zc.orient_share(k, c)


def check(n, A, I, types, var):
    N = 2 * n
    X = N // 50
    caps = defaultdict(int)
    for m, k in types:
        if m <= A:
            caps[k] += cc.phi(A // m)
    lo = {k: max(0, c - 3) for k, c in caps.items()}
    K = len(caps)
    G = sum(caps.values())
    AB = [k for k in caps if k[0] in B and k[1] in B]
    names = {'T0': {E1, E2}, 'd5e1': {D5, E1}, 'd7e1': {D7, E1}}
    route = [k for k in AB if any(set(k) == names[r] for r in ('T0', 'd5e1'))]
    bad = []
    blocks = (I - 12 - 7 * zc.HOLES) // 4 - 1
    zb = blocks >= 8 + PRE * len(AB) and all(lo[k] // 2 >= PRE + 2 for k in AB)
    Sid = sc.singletons(A)[0]
    if var == 'cur':
        S, H = Sid + 201, Sid + 201 + 18
        nb = zc.nbig_bound(A, X, S)
    else:
        S, H = Sid + 3, Sid + 3 + 2
        parts = {}
        zc.nbig_bound(A, X, S, parts)
        nb = parts['cls'] + parts['last'] + parts['other']
    pref = {k: (PRE if k in AB else 0) + 2 for k in caps}
    R = sum(lo[k] - pref[k] for k in route)
    if nb > R:
        bad.append('Zr')
    rows = 0
    for r in zc.RES:
        cnt = (A - r) // 210 - (A // 6 - r) // 210 if A >= r else 0
        rows += max(0, cnt) // 2
    p210 = rows - (3 * H + 1) // 2 - 24
    W = (p210 - 1) // 2 - A // 211 - 1
    dirs = {d for k in caps for d in k}
    s210 = {d: 10 ** 18 for d in dirs}
    for nbig in (0, nb):
        back = {k: (-(-nbig * (lo[k] - pref[k] + 6) // max(1, R)) + 1 if k in route else 0)
                for k in caps}
        capd = {k: max(0, lo[k] - pref[k] - back[k]) for k in caps}
        got = defaultdict(int)
        if var == 'route':
            room = sum(capd[k] for k in AB)
            w = min(W, room)
            tot = sum(capd[k] for k in AB) + 2 * 3
            for k in AB:
                c = max(0, capd[k] * (w - 3) // tot - 1)
                for d, x in share(k, c, var).items():
                    got[d] += x
        else:
            tot = G - sum(pref.values()) - nbig + 4 * K
            for k in caps:
                c = max(0, capd[k] * (W - K) // max(1, tot) - 1)
                for d, x in share(k, c, var).items():
                    got[d] += x
        for d in dirs:
            s210[d] = min(s210[d], 210 * got[d] + (PRE if d in B else 0))
    big_dirs = {d for k in route for d in k}
    need = {b: (N if b in big_dirs else X) for b in B}
    for b in B:
        if s210[b] < need[b]:
            bad.append(f'Z1{B.index(b)}')
    rho = {d: (210 if s210[d] >= X - 210 else X) + 1 for d in dirs - set(B)}
    lam = {}
    for b in B:
        lam[b] = sum(abs(zc.coords(d)[b]) * rho[d] for d in rho) + 8
        if lam[b] > s210[b]:
            bad.append(f'Z3{B.index(b)}')
    m1 = min(s210[b] / need[b] for b in B)
    m3 = min(s210[b] / lam[b] for b in B)
    return bad, zb, round(m1, 3), round(m3, 3), W, nb, R


if __name__ == '__main__':
    a, b, step = map(int, sys.argv[1:4])
    vars_ = sys.argv[4].split(',') if len(sys.argv) > 4 else ['cur', 'exact', 'orient', 'route']
    ns, Aarr, Iarr = cc.all_n(b + 10)
    types = zc.tile_types(int(Aarr[b - 4]) + 10)
    last = {v: None for v in vars_}
    lastzb = None
    for n in range(a, b + 1, step):
        A, I = int(Aarr[n - 4]), int(Iarr[n - 4])
        out = []
        for v in vars_:
            bad, zb, m1, m3, W, nb, R = check(n, A, I, types, v)
            if bad:
                last[v] = n
            if not zb:
                lastzb = n
            out.append(f"{v}:{'OK' if not bad else ','.join(bad)} m1={m1} m3={m3} nb={nb} R={R}")
        if step >= 50:
            print(n, A, 'W', W, ' | '.join(out), flush=True)
    print('LASTFAIL', a, b, step, last, 'Zb lastfail', lastzb, flush=True)
