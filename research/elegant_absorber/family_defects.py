"""Smallest achievable 2-defect of E1's explicit families on consecutive positions (TESTED aid).

A zero-sum group placed on consecutive positions 0..L-1 of a column has defect
sum(pos * value), independent of the starting position. We minimise |defect| over placements.
Families (research/elegant/proof_draft.md section 3):
  L3 triple          (a, -(a+b), b), b - a = 4
  double 5-gadget    {y, y+4 | x, x+2, 16m+2}, {y+2, y+6 | x+4, x+6, 16m-2}, y - x = 8m
  6-group            {x, x+4, w+4 | x+2, x+6, w}
  4-block            {a, c+d | a+d, c}  (square p = d, q = c - a)
Usage: python3 family_defects.py N
"""
import itertools
import random
import sys


def mind(vals):
    assert sum(vals) == 0
    return min(abs(sum(i * v for i, v in enumerate(p))) for p in itertools.permutations(vals))


def main(N, trials=300, seed=1):
    rng = random.Random(seed)
    worst = {}

    def rec(name, d):
        worst[name] = max(worst.get(name, 0), d)

    for _ in range(trials):
        # double 5-gadget: x odd in (N/2, N], m with 16m +- 2 in (N/2, N], y = x + 8m <= N
        m = rng.randrange(N // 32 + 1, N // 16)
        x = rng.randrange(N // 4 + 1, max(N // 4 + 3, N - 8 * m - 8)) | 1
        y = x + 8 * m
        if y + 6 <= N:
            rec("5-gadget A", mind([y, y + 4, -x, -(x + 2), -(16 * m + 2)]))
            rec("5-gadget B", mind([y + 2, y + 6, -(x + 4), -(x + 6), -(16 * m - 2)]))
        x = rng.randrange(N // 4 + 1, N - 8) | 1
        w = rng.randrange(N // 2 + 1, N - 6) // 4 * 4 + 2
        rec("6-group", mind([x, x + 4, w + 4, -(x + 2), -(x + 6), -w]))
        a = rng.randrange(N // 2, N - 40) | 1
        c = a + 4 * rng.randrange(1, 10)
        rec("4-block, near dominoes (q<=40)", mind([a, c + 2, -(a + 2), -c]))
        c = rng.randrange(a + 4, N - 2) | 1
        rec("4-block, any dominoes", mind([a, c + 2, -(a + 2), -c]))
    return worst


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    for k, v in main(N).items():
        print("N=%d  %-32s max min|defect| = %d  (N/4 = %d)" % (N, k, v, N // 4))
