"""2-adic defect of the D5 / D7 groups (untrusted aid; the identities are re-checked in Lean).

A group placed on consecutive positions p (cells k 2^p) contributes D = sum p_i s_i (s_i signed
exponents).  Since the group sums to 0, D does not change when all positions are shifted, so it
is enough to place it on positions 0..s-1.  Elements are linear forms in (x, m, K, 1) with
y = x + 8m and, for the D7 steps of the run, z = x + 8K where K = J7 (z_i - x_{J5+i} = 8 J7).
We list placements whose defect has no x- and no m-term.
"""
import itertools


def lf(cx=0, cm=0, cK=0, c=0):
    return (cx, cm, cK, c)


def neg(t):
    return tuple(-a for a in t)


G = {
    'A5': [lf(1, 8, 0, 0), lf(1, 8, 0, 4), neg(lf(1, 0, 0, 0)), neg(lf(1, 0, 0, 2)),
           neg(lf(0, 16, 0, 2))],
    'B5': [lf(1, 8, 0, 2), lf(1, 8, 0, 6), neg(lf(1, 0, 0, 4)), neg(lf(1, 0, 0, 6)),
           neg(lf(0, 16, 0, -2))],
    'A7': [lf(1, 8, 0, 0), lf(1, 8, 0, 2), lf(1, 0, 8, 2), neg(lf(1, 0, 0, 0)),
           neg(lf(1, 0, 0, 2)), neg(lf(1, 0, 8, 0)), neg(lf(0, 16, 0, 2))],
    'B7': [lf(1, 8, 0, 4), lf(1, 8, 0, 6), lf(1, 0, 8, 4), neg(lf(1, 0, 0, 4)),
           neg(lf(1, 0, 0, 6)), neg(lf(1, 0, 8, 6)), neg(lf(0, 16, 0, -2))],
}

if __name__ == "__main__":
    for name, els in G.items():
        assert all(sum(e[i] for e in els) == 0 for i in range(4)), name
        best = []
        for p in itertools.permutations(range(len(els))):
            D = [sum(pi * e[i] for pi, e in zip(p, els)) for i in range(4)]
            if D[0] == 0 and D[1] == 0:
                best.append((abs(D[2]) * 1000 + abs(D[3]), D, p))
        best.sort()
        print(name, "placements without x, m terms:", len(best))
        for b in best[:4]:
            print("   defect = %d*J7 + %d, positions of the listed elements %s" % (b[1][2], b[1][3], b[2]))
