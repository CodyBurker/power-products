"""Measurement for a class-free exponent partition (idea "M3"): sort E, pair consecutive
elements, group pairs by gap, join consecutive equal-gap pairs into squares (gap, q).
Reports: gap histogram, leftover pairs, distinct shapes, squares not in equal-shape pairs,
versus the number of non-AB gadgets (which need equal-shape square pairs)."""
import sys
from collections import Counter, defaultdict
sys.path[:0] = ['scripts', 'research/scratch', 'research/scratch/m1']
import explicit_construct as ec
import square_construct as sc
from construct_m1 import as_basis


def measure(n):
    N = 2 * n
    cL, cR, C, top, ncore = ec.core_pairs(n)
    G = (n - ncore) // 4
    first = {tuple(tl) for tl in ec.TILES[:len(C) // 4]}
    sc.TILING[0] = 'hybrid'
    every = sorted((tk for tk in sc.base_squares(N - len(top) - 1)
                    if not (tk[1] == 1 and tuple(tk[0]) in first)), key=lambda tk: tk[0][3] * tk[1])
    bs = every[:G]
    A = bs[-1][0][3] * bs[-1][1]
    cells = {s * k for t, k in bs for s in t}
    E = sorted(set(range(1, N + 1)) - cells - C - set(top))
    pairs = defaultdict(list)
    for a, b in zip(E[0::2], E[1::2]):
        pairs[b - a].append(a)
    gaps = {g: len(v) for g, v in sorted(pairs.items())}
    shapes = Counter()
    left = 0
    sumq = 0
    qmax = 0
    for g, xs in pairs.items():
        left += len(xs) % 2
        for a, b in zip(xs[0::2], xs[1::2]):
            shapes[(g, b - a)] += 1
            sumq += b - a
            qmax = max(qmax, b - a)
    nsq = sum(shapes.values())
    odd = sum(c % 2 for c in shapes.values())
    nab = 0
    for t, k in bs:
        u = sc.sub(sc.vec(t[1]), sc.vec(t[0]))
        v = sc.sub(sc.vec(t[2]), sc.vec(t[0]))
        if as_basis(u) and as_basis(v):
            nab += 1
    top5 = shapes.most_common(5)
    print(f"n={n} A={A} G={G} |E|={len(E)} minE={E[0]} gaps={gaps}")
    print(f"   squares={nsq} leftover pairs={left} distinct shapes={len(shapes)} "
          f"unpaired-by-shape={odd} nonAB gadgets={G - nab} AB={nab} "
          f"slack={nab - odd} sum q={sumq} ({sumq / N:.2f} N) qmax={qmax} top={top5}")


for n in map(int, sys.argv[1:]):
    measure(n)
