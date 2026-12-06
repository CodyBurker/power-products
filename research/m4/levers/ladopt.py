"""Shortest designed region for a given NEED and a given amount L of 'free' integers (filler blocks
+ patch region) that must lie inside the region (research/m4/levers/report.md, lever c).

A designed region is built from rung 0 (one block, S = 1, length 4) by rungs (Q, j): j squares
(x, 1, Q) on a lower block of 2j and an upper block of 2j integers at distance Q.  A rung either
  wraps the current segment (length c) plus f free integers: Q = c + f + 2j, new length c + f + 4j, or
  sits beside it with only f free integers in its gap:       Q = f + 2j,     new length c + f + 4j,
and needs Q <= S + 1 (completeness, Lemma 4); S grows by j Q.  Free integers come in multiples
of 4 (blocks), Q - 2j must be >= 0.  Free integers not placed in a gap are appended (length +f).
best(NEED, L) = least final length with S >= NEED, all L free integers used; also returns nsq.
The M3 design (core 364, J = 4) is one point of this space: check `python3 ladopt.py check`.
"""
import sys
from functools import lru_cache

sys.setrecursionlimit(10000)


def best(NEED, L, max_rungs=7):
    """Branch and bound over rung sequences (j, f, wrap)."""
    best_val = [None]

    def rec(c, S, rem, nsq, depth, path):
        cand = c + rem
        if S >= NEED:
            if best_val[0] is None or (cand, nsq) < best_val[0][:2]:
                best_val[0] = (cand, nsq, path)
            return
        if depth >= max_rungs:
            return
        if best_val[0] is not None and c + rem >= best_val[0][0]:
            return
        # candidate free amounts: 0, everything that fits, a few multiples of 4 in between
        for wrap in (True, False):
            base = c if wrap else 0
            fmax_fit = S + 1 - base - 2
            if fmax_fit < 0:
                continue
            fopts = {0, min(rem, (fmax_fit // 4) * 4)}
            for k in (1, 2, 4):
                fopts.add(min(rem, ((fmax_fit // 4) * 4) // k // 4 * 4))
            for f in sorted(fopts):
                if f < 0 or f > rem:
                    continue
                jmax = (S + 1 - base - f) // 2
                if jmax < 1:
                    continue
                # j choices: the least j reaching NEED (if any), jmax, and a few in between
                jopts = {jmax}
                for j in range(1, jmax + 1):
                    if S + j * (base + f + 2 * j) >= NEED:
                        jopts.add(j)
                        break
                for frac in (2, 4):
                    if jmax // frac >= 1:
                        jopts.add(jmax // frac)
                for j in jopts:
                    Q = base + f + 2 * j
                    if Q < 2 * j or Q > S + 1:
                        continue
                    if not wrap and (Q - 2 * j) != f:
                        continue
                    rec(c + f + 4 * j, S + j * Q, rem - f, nsq + j, depth + 1,
                        path + ((Q, j, f, 'w' if wrap else 's'),))

    rec(4, 1, L, 1, 0, ())
    return best_val[0]


if __name__ == '__main__':
    if sys.argv[1] == 'check':
        sys.path[:0] = ['../../scratch/m3/proof']
        from ladder import ladder
        for NEED in (9000, 11265, 14241):
            print(NEED, 'M3 design', ladder(NEED, 4)[:2], 'optimised L=308', best(NEED, 308)[:2])
    else:
        NEED = int(sys.argv[1])
        for L in map(int, sys.argv[2:]):
            print(NEED, L, best(NEED, L))
