"""Patch windows for leftover pairs (M3 step 2), found by exhaustive search and stored as a table.

A window for gap g is a run [w, w+L) of consecutive integers with a marked partner pair
(w+t, w+t+g) such that the rest of the run is a disjoint union of additive squares.
Odd g: single windows, L = 2g, partner (0, g), the other pairs (i, i+g), i = 1..g-1, joined two by
two into squares (i, 1, g) (rule, no search).
Gaps 11..20 occur at most once (only around the rough cell k of the swapped-in gadget, which is
missing from E); they get windows too.
Even g: a single window is impossible by parity (the run minus a same-parity pair has an odd
number of odd elements), so even gaps are patched two at a time: a double window for {g, g'}
with two partner pairs. Found here by exhaustive search (smallest L, then lexicographic).
Usage: python3 research/scratch/m3/windows.py   (prints the table)"""
from functools import lru_cache
from itertools import combinations


def squares_cover(rest):
    """Partition of the sorted tuple `rest` into additive squares (x, p, q), or None."""
    rest = tuple(sorted(rest))

    @lru_cache(maxsize=None)
    def go(s):
        if not s:
            return ()
        x = s[0]
        ss = set(s)
        for b in s[1:]:
            for c in s[1:]:
                if c <= b:
                    continue
                d = b + c - x
                if d in ss and d != b and d != c:
                    nxt = tuple(y for y in s if y not in (x, b, c, d))
                    r = go(nxt)
                    if r is not None:
                        return ((x, b - x, c - x),) + r
        return None
    return go(rest)


def odd_window(g):
    sq = [(i, 1, g) for i in range(1, g, 2)]
    return 2 * g, [(0, g)], sq


def double_window(g1, g2, Lmax=40):
    for L in range(4, Lmax + 1, 4):
        for t1 in range(L - g1):
            for t2 in range(L - g2):
                pts = {t1, t1 + g1, t2, t2 + g2}
                if len(pts) < 4:
                    continue
                rest = [x for x in range(L) if x not in pts]
                if sum(x % 2 for x in rest) % 2:
                    continue
                c = squares_cover(rest)
                if c is not None:
                    return L, [(t1, g1), (t2, g2)], list(c)
    return None


def table():
    T = {}
    for g in range(1, 21, 2):
        T[(g,)] = odd_window(g)
    for g1, g2 in combinations(range(2, 21, 2), 2):
        if g1 <= 10:
            T[(g1, g2)] = double_window(g1, g2)
    return T


WINDOWS = None


def get_table():
    global WINDOWS
    if WINDOWS is None:
        WINDOWS = table()
    return WINDOWS


if __name__ == '__main__':
    T = get_table()
    tot_odd = sum(T[(g,)][0] for g in (5, 7, 9, 19))
    for k, (L, pp, sq) in T.items():
        # check
        pts = sorted([t for t, g in pp] + [t + g for t, g in pp] +
                     [x + i * p + j * q for x, p, q in sq for i in (0, 1) for j in (0, 1)])
        assert pts == list(range(L)), k
        print(k, 'L =', L, 'partners', pp, 'squares', sq)
    print('sum of odd windows', tot_odd, ' max double', max(T[k][0] for k in T if len(k) == 2))
