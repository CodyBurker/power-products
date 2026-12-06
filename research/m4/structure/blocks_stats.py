"""Natural blocks and gap-1 pairs below A (inputs for the floating ladder and natural Fill).
Untrusted discovery aid."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import construct_w as w  # noqa: E402
import construct_nt as nt  # noqa: E402

for n in map(int, sys.argv[1:]):
    L = nt.layout(n)
    A, Atop, hi = L['A'], L['Atop'], L['hi']
    sq, _ = w.make_squares(L['E'])
    blocks_low = sum(1 for x, p, q in sq if (p, q) == (1, 2) and x + 3 <= A)
    blocks_top = sum(1 for x, p, q in sq if (p, q) == (1, 2) and x > A)
    pairs, _ = nt.pair_E(L['E'])
    g1 = sorted(a for a, b in pairs if b - a == 1 and b <= A)
    # largest distance between consecutive gap-1 pairs in windows, by region
    def maxgap(lo, hi_):
        ys = [y for y in g1 if lo <= y <= hi_]
        return max((b - a for a, b in zip(ys, ys[1:])), default=None), len(ys)
    print(f"n={n} A={A} hi-A={hi - A}: natural blocks below A {blocks_low}, in top {blocks_top}; "
          f"gap-1 pairs below A {len(g1)}; max spacing/count in (A/2,A]: {maxgap(A // 2, A)}, "
          f"(A/3,A/2]: {maxgap(A // 3, A // 2)}, (A/6,A/3]: {maxgap(A // 6, A // 3)}")
