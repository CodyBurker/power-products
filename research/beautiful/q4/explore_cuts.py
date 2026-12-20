"""Agent Q, exploration: frame(n, d, j) with column 1 = 1..2^K (K forced by the count), d dropped top
roots, j extra B-columns.  For each run (by residue class of the exponents) list the (bottom, top)
leftover counts b, t <= 7 for which the middle splits into symmetric windows."""
import sys


def frame(n, d, j):
    N = 2 * n
    roots = list(range(3, N // 4 + 1, 2))
    if d:
        roots = roots[:-d]
    mB = len([c for c in roots if 8 * c > N])
    B = roots[len(roots) - (mB + j):]
    A = roots[:len(roots) - (mB + j)]
    if not A or 3 * B[0] <= N // 4:
        return None
    K = n - 4 * len(roots) - 1
    if K < 0 or 2 ** K > N:
        return None
    bases = {2 ** i for i in range(K + 1)}
    for c in A:
        bases |= {c, 2 * c, 4 * c, 8 * c}
    for c in B:
        bases |= {c, 2 * c, 3 * c, 4 * c}
    if len(bases) != n:
        return None
    exps = [x for x in range(1, N + 1) if x not in bases]
    runs = {'O': [x for x in exps if x % 2], 'V': [x for x in exps if x % 4 == 2],
            'M': [x for x in exps if x % 8 == 0], 'F': [x for x in exps if x % 8 == 4]}
    return dict(N=N, K=K, A=A, B=B, runs=runs, mB=mB)


def sym(mid):
    if len(mid) % 4:
        return False
    return all(mid[i] + mid[i + 3] == mid[i + 1] + mid[i + 2] for i in range(0, len(mid), 4))


def cuts(run, lim=7):
    return [(b, t) for b in range(lim + 1) for t in range(lim + 1 - b)
            if b + t <= len(run) and sym(run[b:len(run) - t])]


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for n in range(lo, hi):
        out = []
        for d in (0, 1):
            for j in range(4):
                f = frame(n, d, j)
                if f is None:
                    continue
                mins = {}
                for r, run in f['runs'].items():
                    cs = cuts(run)
                    mins[r] = min((b + t for b, t in cs), default=None)
                if None in mins.values():
                    continue
                pool = sum(mins.values())
                out.append(f"d{d}j{j} B%4={len(f['B']) % 4} K={f['K']} min={pool} " +
                           ",".join(f"{r}{v}" for r, v in mins.items()))
        print(n, n % 32, " | ".join(o for o in out))
