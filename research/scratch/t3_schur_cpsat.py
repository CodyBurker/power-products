"""Scratch: exact-cover test — does the T3 exponent set split into Schur triples?

Same setup as t3_schur_greedy.py (class-1 bases: any d uncovered 3-smooth numbers, d = n - |TB|),
but solved exactly with CP-SAT: one boolean per candidate triple (a, b, a+b) inside E; every
element of E is covered at most once; exactly |T3 triples| triples are chosen (so d elements of
E are left over for the class-1 bases). Ignores the 2/3 balance.
Usage: python3 research/scratch/t3_schur_cpsat.py N_FROM N_TO [TIMEOUT]
"""
import sys
import time

from ortools.sat.python import cp_model

sys.path.insert(0, 'research/scratch')
from t3_schur_greedy import triples, is_smooth  # noqa: E402


def exponent_set(n):
    N = 2 * n
    T = triples(N)
    TB = {x for t in T for x in t}
    d = n - len(TB)
    smooth = [x for x in range(1, N + 1) if is_smooth(x)]
    S1 = set(smooth[:d])
    E = [x for x in range(1, N + 1) if x not in TB and x not in S1]
    return T, E, d


def solve(n, timeout):
    N = 2 * n
    T = triples(N)
    TB = {x for t in T for x in t}
    d = n - len(TB)
    E = [x for x in range(1, N + 1) if x not in TB]  # exponents, plus the d class-1 bases
    Es = set(E)
    cand = [(a, c - a, c) for c in E for a in E if a < c - a and (c - a) in Es]
    md = cp_model.CpModel()
    x = [md.NewBoolVar('') for _ in cand]
    cover = {e: [] for e in E}
    for v, t in zip(x, cand):
        for e in t:
            cover[e].append(v)
    for e in E:
        md.Add(sum(cover[e]) <= 1)
    md.Add(sum(x) == len(T))
    # uncovered elements: d class-1 bases (must be 3-smooth) + d leftover exponents
    unc = {e: md.NewBoolVar('') for e in E}
    for e in E:
        md.Add(sum(cover[e]) + unc[e] == 1)
    md.Add(sum(unc[e] for e in E if is_smooth(e)) >= d)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = 4
    st = s.Solve(md)
    return s.StatusName(st), len(cand), round(s.WallTime(), 1)


if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    to = float(sys.argv[3]) if len(sys.argv) > 3 else 60
    for n in range(a, b + 1):
        print(n, *solve(n, to), flush=True)
