"""2-defects of a 4-block (square) on four consecutive column positions (untrusted aid).

Square values with signs: +x, -(x+p), -(x+q), +(x+p+q). The defect sum(pos * value) is
x * (sum of + positions - sum of - positions) + (terms in p, q), so it is small only for the
"parallelogram" placements (+ on {0,3}, - on {1,2}, or the reverse). Claim (TESTED below for
p < q < 120, x = 10^6 + 1): the x-independent achievable sizes are exactly
    {2p+q, p+2q, |q-2p|, 2q-p},
so the smallest is |q - 2p| (0 for the GP-AP gadget q = 2p).
Coins used in Absorber1D.lean: (1,3)-square -> {1, 5, 7}; (1,4)-square -> {2, 6, 7, 9}.
"""
import itertools


def small_defects(p, q, x=10**6 + 1):
    vals = [x, -(x + p), -(x + q), x + p + q]
    out = set()
    for perm in itertools.permutations(range(4)):
        d = abs(sum(pi * v for pi, v in zip(perm, vals)))
        if d < x // 2:
            out.add(d)
    return sorted(out)


if __name__ == "__main__":
    bad = 0
    for p in range(1, 40):
        for q in range(p + 1, 120):
            if set(small_defects(p, q)) != {2 * p + q, p + 2 * q, abs(q - 2 * p), 2 * q - p}:
                bad += 1
    print("formula failures:", bad)
    for p, q in [(1, 2), (1, 3), (1, 4), (2, 4), (2, 16)]:
        print(p, q, small_defects(p, q))
