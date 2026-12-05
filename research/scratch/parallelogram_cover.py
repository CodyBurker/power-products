"""Scratch: upper bound for 'column-pure' cube covers.

Column m (coprime to 6) has cells T_m = {3-smooth t <= N/m}. In a twin-column cube the base cells
of a column are a disjoint union of parallelograms {t1,t2,t3,t4} with t1*t4 = t2*t3. Compute, for
each distinct T, the max number of cells coverable by disjoint parallelograms (exact search),
then the total over columns m <= N/3 (columns > N/3 have <= 2 cells: never bases).
Also report coverage when single-column 3-cubes (8 cells) are allowed — they are unions of two
parallelograms, so they do not increase the bound.
"""
import sys
from functools import lru_cache
from itertools import combinations
from math import gcd


def smooth_upto(X):
    out = []
    a = 1
    while a <= X:
        b = a
        while b <= X:
            out.append(b)
            b *= 3
        a *= 2
    return sorted(out)


def best_cover(T):
    T = tuple(sorted(T))
    paras = [q for q in combinations(T, 4)
             if any(q[i] * q[j] == q[k] * q[l] for (i, j, k, l) in ((0, 3, 1, 2), (0, 2, 1, 3), (0, 1, 2, 3)))]

    @lru_cache(None)
    def go(rem):
        if not rem:
            return 0
        x = rem[0]
        best = go(rem[1:])  # leave x uncovered
        rs = set(rem)
        for q in paras:
            if q[0] == x and all(y in rs for y in q):
                best = max(best, 4 + go(tuple(y for y in rem if y not in q)))
        return best
    return go(T)


def coverage(N):
    cache = {}
    tot = 0
    for m in range(5, N // 3 + 1):
        if gcd(m, 6) != 1:
            continue
        X = N // m
        if X not in cache:
            cache[X] = best_cover(smooth_upto(X))
        tot += cache[X]
    # column 1 (3-smooth numbers) contributes at most its size
    return tot, len(smooth_upto(N))


if __name__ == '__main__':
    for N in map(int, sys.argv[1:]):
        tot, c1 = coverage(N)
        print(f"N={N}: max parallelogram-covered cells (cols 5..N/3) = {tot} = {tot / N:.4f} N;"
              f" + column 1 ({c1}) ; need N/2 = {N // 2}")
