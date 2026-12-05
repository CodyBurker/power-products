"""Find FIXED exceptional gadgets: bases b_1..b_r (distinct small 7-smooth numbers, 1 allowed),
sides σ_i = ±1 and exponent offsets d_i (a permutation of D, default D = {0, ..., r-1}) with
    Σ σ_i v_p(b_i) = 0   and   Σ σ_i d_i v_p(b_i) = 0      for p = 2, 3, 5, 7.
Then the pairs (b_i, e0 + d_i) are balanced for EVERY e0 (log-imbalance is affine in e0 with
both coefficients zero). Such a gadget can replace the per-n CP-SAT repair: the exponent side
only has to leave a translate e0 + D uncovered.
Usage: python3 research/scratch/fixed_gadget.py R [BASE_MAX] [GAP]   (D = {0..R-1} or spaced by GAP)
"""
import sys

from ortools.sat.python import cp_model

PS = (2, 3, 5, 7)


def v(x, p):
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def smooth(X):
    out = [1]
    for p in PS:
        out = [a * p ** e for a in out for e in range(64) if a * p ** e <= X]
    return sorted(set(out))


def find(r, bmax=64, gap=1, timeout=60, forbid=()):
    B = smooth(bmax)
    D = [gap * i for i in range(r)]
    m = cp_model.CpModel()
    yL = {(b, d): m.NewBoolVar('') for b in B for d in D}
    yR = {(b, d): m.NewBoolVar('') for b in B for d in D}
    for b in B:
        m.Add(sum(yL[b, d] + yR[b, d] for d in D) <= 1)
    for d in D:
        m.Add(sum(yL[b, d] + yR[b, d] for b in B) == 1)
    for p in PS:
        m.Add(sum(v(b, p) * (yL[b, d] - yR[b, d]) for b in B for d in D) == 0)
        m.Add(sum(d * v(b, p) * (yL[b, d] - yR[b, d]) for b in B for d in D) == 0)
    for prev in forbid:                      # a different base set from each previous gadget
        m.Add(sum(yL[b, d] + yR[b, d] for b in prev for d in D) <= len(prev) - 1)
    # prefer small bases
    m.Minimize(sum(b * (yL[b, d] + yR[b, d]) for b in B for d in D))
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = timeout
    sv.parameters.num_workers = 4
    st = sv.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return sv.StatusName(st), None
    L = sorted((b, d) for (b, d), x in yL.items() if sv.Value(x))
    R = sorted((b, d) for (b, d), x in yR.items() if sv.Value(x))
    return sv.StatusName(st), (L, R)


def check(L, R, e0s=(0, 1, 1000, 123457)):
    from fractions import Fraction
    for e0 in e0s:
        lhs = 1
        for b, d in L:
            lhs *= Fraction(b) ** (e0 + d)
        rhs = 1
        for b, d in R:
            rhs *= Fraction(b) ** (e0 + d)
        if lhs != rhs:
            return False
    return True


if __name__ == '__main__':
    r = int(sys.argv[1])
    bmax = int(sys.argv[2]) if len(sys.argv) > 2 else 64
    gap = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    st, sol = find(r, bmax, gap)
    print(r, st, sol, check(*sol) if sol else '')
