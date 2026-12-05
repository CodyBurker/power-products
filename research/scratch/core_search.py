"""Fixed exceptional cores for the square architecture.

Core = C (the first t column-1 tiles of the hybrid tiling, all their elements) plus j "top"
exponents N, N-1, ..., N-j+1.  Every element of C is used once (as a base or as an exponent);
the top numbers are exponents.  Pairs (a, b) with a in C; the pairing must be balanced for EVERY N:
for each prime p:  sum over pairs of sigma * v_p(a) * b = 0, where b = N - d for top exponents,
i.e.  (coefficient of N)  sum_top sigma v_p(a) = 0  and  (constant)  sum_C sigma b v_p(a)
- sum_top sigma d v_p(a) = 0.
#bases in the core = (4t + j)/2.  The rest of the construction needs n - #core bases = 4G.
Usage: python3 research/scratch/core_search.py
"""
import json
import sys

from ortools.sat.python import cp_model

sys.path.insert(0, 'scripts')
from verify import factor  # noqa: E402

PS = (2, 3, 5, 7)


def vp(a, p):
    return factor(a).get(p, 0)


def find_core(C, j, timeout=60):
    C = sorted(C)
    E = [('c', b) for b in C] + [('t', d) for d in range(j)]
    m = cp_model.CpModel()
    y = {}
    for a in C:
        for e in E:
            if e == ('c', a):
                continue
            y[a, e] = (m.NewBoolVar(''), m.NewBoolVar(''))   # (left, right)
    isbase = {a: m.NewBoolVar('') for a in C}
    for a in C:   # a base takes exactly one exponent iff it is a base
        m.Add(sum(l + r for (aa, e), (l, r) in y.items() if aa == a) == isbase[a])
    for e in E:   # each exponent slot used once; a C element used as exponent is not a base
        tot = sum(l + r for (a, ee), (l, r) in y.items() if ee == e)
        if e[0] == 'c':
            m.Add(tot == 1 - isbase[e[1]])
        else:
            m.Add(tot == 1)
    m.Add(sum(isbase.values()) == (len(C) + j) // 2)
    for p in PS:
        m.Add(sum(vp(a, p) * (l - r) for (a, e), (l, r) in y.items() if e[0] == 't') == 0)
        m.Add(sum(vp(a, p) * (e[1] if e[0] == 'c' else -e[1]) * (l - r)
                  for (a, e), (l, r) in y.items()) == 0)
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = timeout
    sv.parameters.num_workers = 4
    st = sv.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, sv.StatusName(st)
    L = [(a, e) for (a, e), (l, r) in y.items() if sv.Value(l)]
    R = [(a, e) for (a, e), (l, r) in y.items() if sv.Value(r)]
    return (L, R), sv.StatusName(st)


def check_core(L, R, Ns=(100, 1001, 123457)):
    from fractions import Fraction
    for N in Ns:
        val = lambda e: e[1] if e[0] == 'c' else N - e[1]
        lhs = rhs = Fraction(1)
        for a, e in L:
            lhs *= Fraction(a) ** val(e)
        for a, e in R:
            rhs *= Fraction(a) ** val(e)
        if lhs != rhs:
            return False
    return True


if __name__ == '__main__':
    tiles = json.load(open('data/tilings/hybrid_S1000.json'))['tiles']
    out = {}
    for t in range(2, 6):
        C = {x for tl in tiles[:t] for x in tl}
        for j in (0, 6, 10):
            sol, st = find_core(C, j)
            nb = (4 * t + j) // 2
            ok = check_core(*sol) if sol else False
            print(f"t={t} j={j}: core bases {nb} (n ≡ {nb % 4} mod 4): {st} {ok}", flush=True)
            if sol and ok:
                out.setdefault(str(nb % 4), {'t': t, 'j': j, 'L': sol[0], 'R': sol[1]})
    json.dump(out, open('data/tilings/cores.json', 'w'))
    print("residues covered:", sorted(out))
