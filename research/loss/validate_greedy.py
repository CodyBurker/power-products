#!/usr/bin/env python3
"""Validate the fast greedy packing against the exact CP-SAT max_pack used earlier."""
import sys
sys.path.insert(0, "/home/cody/src/power-products/research/scratch")
sys.path.insert(0, "/tmp")
from parallelogram_cover_p import smooth_upto            # their reference: exact max_pack
from parallelogram_cover_p import max_pack              # noqa: E402
from loss_sweep import smooth_with_vectors, parallelograms, best_cover  # noqa: E402

LIMIT = 700
items = smooth_with_vectors(LIMIT)
vecs_all = [v for _, v in items]

print(f"{'X':>6} {'|S|':>5} {'exact':>6} {'greedy':>7} {'loss_exact':>11} {'loss_greedy':>12}")
for X in (10, 30, 100, 168, 300, 600):
    R = smooth_upto(X, [2,3,5,7])                       # their 7-smooth set <= X
    k = len(R)
    exact = max_pack(R)
    v = vecs_all[:k]
    c = parallelograms(v)
    g = best_cover(v, c)
    print(f"{X:>6} {k:>5} {exact:>6} {g:>7} {k-exact:>11} {k-g:>12}")

# also the geometric mean gap over the first ~200 prefixes
import statistics
gaps = []
for k in range(8, len(items) + 1, 7):
    R = [m for m, _ in items[:k]]
    v = vecs_all[:k]
    e = max_pack(R)
    g = best_cover(v, parallelograms(v))
    gaps.append(e - g)
print(f"\nover {len(gaps)} prefixes: greedy shortfall vs exact max = "
      f"mean {statistics.mean(gaps):.2f}, max {max(gaps)}")
