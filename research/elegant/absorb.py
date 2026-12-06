"""2-adic balance (D) for uniform.py designs via the E5 absorber (untrusted discovery aid).

Items = whole columns (flip = swap sides of the whole column) and the single cells of column 1.
Each group is put on consecutive positions of its column in an order with small |defect|;
the column's defect is the sum. Absorber (E5, Absorber1D.lean `absorber`): if the item sizes,
sorted ascending, are *complete* (each ≤ 1 + sum of the smaller ones) and the total has the right
parity, some choice of flips reaches the target. Parity switch: one T1 column {3a | a, 2a}
changes its defect from a to 4a.
"""
import sys
from itertools import permutations
import uniform as U
from uniform import v2


def arrangements(P, M):
    els = [(x, 1) for x in P] + [(x, -1) for x in M]
    out = {}
    for perm in permutations(els):
        D = sum(i * s * x for i, (x, s) in enumerate(perm))
        if D not in out:
            out[D] = list(perm)
    return out


def realize2(n, cols, assign, junk, extra, special):
    colseq = {}
    t1cols = []
    for k, gs in assign.items():
        seq = []
        tot = 0
        for kind, P, M in gs:
            arr = arrangements(P, M)
            best = min(arr, key=lambda D: (abs(D), D))
            if best and -best in arr and (tot > 0) == (best > 0) and tot != 0:
                best = -best
            seq += arr[best]
            tot += best
            if kind == 'T' and len(gs) == 1 and len(M) == 2 and M[1] == 2 * M[0] and P[0] == 3 * M[0]:
                t1cols.append(k)
        colseq[k] = seq
    if extra:
        e = special['e']; j = special['j']
        colseq[j] = [(e + 6, 1), (e + 2, -1), (e + 4, -1)]
        colseq[3] = [(e + 8, -1), (e + 10, -1), (e + 18, 1)] + colseq.get(3, [])
    for c, x in zip(cols[1], junk):
        colseq[('c1', c)] = [(x, 1)]

    def cells(k):
        return [k[1]] if isinstance(k, tuple) else cols[k]

    def colD(k):
        return sum(v2(c) * s * x for c, (x, s) in zip(cells(k), colseq[k]))

    fixed = {special['j'], 3} if extra else set()
    target = -sum(colD(k) for k in fixed)
    sizes = {k: abs(colD(k)) for k in colseq if k not in fixed}
    if (sum(sizes.values()) + target) % 2:
        k = min(t1cols, key=lambda k: min(x for x, s in colseq[k]))
        a = min(x for x, s in colseq[k])
        colseq[k] = [(a, -1), (2 * a, -1), (3 * a, 1)]      # defect 4a (even) instead of a
        sizes[k] = abs(colD(k))
    order = sorted(sizes, key=lambda k: sizes[k])
    run = 0
    bad = None
    for k in order:
        if sizes[k] > run + 1:
            bad = (k, sizes[k], run)
            break
        run += sizes[k]
    t = target
    sign = {}
    for k in reversed(order):
        d = colD(k)
        sign[k] = (1 if d >= 0 else -1) * (1 if t >= 0 else -1)
        t -= sign[k] * d
    f = {}
    for k, seq in colseq.items():
        sg = sign.get(k, 1)
        cs = cells(k)
        assert len(cs) == len(seq), (k, len(cs), len(seq))
        for c, (x, s) in zip(cs, seq):
            f[c] = sg * s * x
    if extra:
        f[extra] = special['e']
    return f, bad, t, sorted(sizes.values())


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    for n in range(lo, hi + 1, step):
        try:
            cols, assign, junk, extra, special, info = U.build(n)
            f, bad, t, sz = realize2(n, cols, assign, junk, extra, special)
            print(n, n % 4, U.check(n, f, extra), "complete" if bad is None else f"INCOMPLETE {bad}",
                  "smallest", [s for s in sz if s][:6], flush=True)
        except U.Fail as ex:
            print(n, n % 4, "FAIL", ex, flush=True)
