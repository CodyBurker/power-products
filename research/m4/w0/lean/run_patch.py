"""Window-free parity fix (W0 item 2, I2b): the smallest "patch" run [0, m) that absorbs the
leftover pairs of the gap pairing.

Setting (as M3's WindowSpec, but with a run of m consecutive free cells instead of 108): leftover
pairs (a, g) with distinct gaps g in G (1 <= g <= 20, at most one g > 10, an even number of odd
and of even gaps) lie below the run.  Each leftover gets a partner pair (x, x + g) in the run and
forms the square (a, a + g, x, x + g) (shape (g, x - a), min side g).  The other run cells are
covered by squares (x, x + p, x + Q, x + p + Q), 0 < p < Q, here restricted to SHAPES.

For every admissible G this computes the least m (iterative deepening DFS) and the set of
non-block shapes used; prints the worst case.
Usage: python run_patch.py [maxsmall] [bigs]   e.g. python run_patch.py 10 11-20
"""
import itertools
import sys

MAXS = int(sys.argv[1]) if len(sys.argv) > 1 else 10
BIG = sys.argv[2] if len(sys.argv) > 2 else '11-20'
lo, hi = (int(x) for x in BIG.split('-'))
BIGS = list(range(lo, hi + 1)) if lo <= hi else []
SHAPES = [(1, 2)] + [(1, d) for d in range(3, 12)] + [(2, d) for d in range(3, 12)]


def solve(G, m):
    cov = [False] * m
    todo = sorted(G, reverse=True)
    used = []

    def first():
        for i in range(m):
            if not cov[i]:
                return i
        return -1

    def rec(rem):
        x = first()
        if x < 0:
            return not rem
        # partner pair at x
        for g in list(rem):
            if x + g < m and not cov[x + g]:
                cov[x] = cov[x + g] = True
                rem.remove(g)
                used.append(('pair', x, g))
                if rec(rem):
                    return True
                used.pop()
                rem.add(g)
                cov[x] = cov[x + g] = False
        for p, Q in SHAPES:
            cells = (x, x + p, x + Q, x + p + Q)
            if cells[3] < m and not any(cov[c] for c in cells):
                for c in cells:
                    cov[c] = True
                used.append(('sq', x, p, Q))
                if rec(rem):
                    return True
                used.pop()
                for c in cells:
                    cov[c] = False
        return False

    if rec(set(G)):
        return list(used)
    return None


def admissible(G):
    odd = sum(1 for g in G if g % 2)
    ev = len(G) - odd
    return odd % 2 == 0 and ev % 2 == 0


def main():
    small = list(range(1, MAXS + 1))
    worst = (0, None, None)
    res = {}
    for r in range(len(small) + 1):
        for S in itertools.combinations(small, r):
            for big in [None] + BIGS:
                G = list(S) + ([big] if big else [])
                if not admissible(G):
                    continue
                need = 2 * len(G)
                m = need + (-need) % 4  # m - 2|G| must be a multiple of 4
                while True:
                    sol = solve(G, m)
                    if sol is not None:
                        break
                    m += 4
                shapes = sorted({(s[2], s[3]) for s in sol if s[0] == 'sq' and (s[2], s[3]) != (1, 2)})
                res[tuple(G)] = (m, shapes, sol)
                if m > worst[0]:
                    worst = (m, G, sol)
    ms = [v[0] for v in res.values()]
    nshape = max(len(v[1]) for v in res.values())
    print(f"admissible G: {len(res)}; worst m = {worst[0]} at G = {worst[1]}")
    print(f"  witness: {worst[2]}")
    print(f"max number of distinct non-block filler shapes: {nshape}")
    allshapes = sorted({s for v in res.values() for s in v[1]})
    print(f"filler shapes used overall: {allshapes}")
    for mm in sorted(set(ms)):
        print(f"  m = {mm}: {ms.count(mm)} sets")


main()
