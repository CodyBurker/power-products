"""Tables for the window-free parity fix (W0 item 2): writes Lean-ready witnesses.

* small table: for every 10-bit mask S of gaps in [1, 10] with an even number of odd and of even
  gaps, a covering of [0, MS) (MS = 16) by one partner pair (x, x + g) per g in S and filler
  squares (x, p, Q) (cells x, x+p, x+Q, x+p+Q), padded by blocks (p, Q) = (1, 2).
* big table: for every b in [11, 20] and s in [1, 10] with s = b mod 2, a covering of [0, MB)
  by partner pairs for b and s and fillers.
Output: run_tables.json and the Lean table text run_tables.lean.txt.
Usage: python run_tables.py MS MB
"""
import json
import sys

MS = int(sys.argv[1]) if len(sys.argv) > 1 else 16
MB = int(sys.argv[2]) if len(sys.argv) > 2 else 24
SHAPES = [(1, 2)] + [(1, d) for d in range(3, 12)] + [(2, d) for d in range(3, 12)]


def solve(G, m):
    cov = [False] * m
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
        for g in sorted(set(rem), reverse=True):
            if x + g < m and not cov[x + g]:
                cov[x] = cov[x + g] = True
                rem.remove(g)
                used.append(('pair', x, g))
                if rec(rem):
                    return True
                used.pop()
                rem.append(g)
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

    return list(used) if rec(list(G)) else None


def best(G, m):
    """Least m' <= m with a solution, padded with blocks to exactly m."""
    need = 2 * len(G)
    mm = need + (-need) % 4
    while mm <= m:
        sol = solve(G, mm)
        if sol is not None:
            for x in range(mm, m, 4):
                sol.append(('sq', x, 1, 2))
            return sol
        mm += 4
    return None


def extras(l):
    o = sum(g % 2 for g in l)
    e = len(l) - o
    if o % 2 and e % 2:
        return None
    return ([1] if o % 2 else []) + ([2] if e % 2 else [])


if len(sys.argv) > 3:
    SHAPES[:] = [(1, 2)] + [tuple(int(t) for t in sh.split(',')) for sh in sys.argv[3].split(';')]
small = {}
for mask in range(1024):
    l = [g for g in range(1, 11) if mask >> (g - 1) & 1]
    ex = extras(l)
    if ex is None:
        continue
    sol = best(l + ex, MS)
    assert sol is not None, l
    small[mask] = (l, ex, sol)
big = {}
for b in range(11, 21):
    sol = best([b, 1 if b % 2 else 2], MB)
    assert sol is not None, b
    big[b] = sol


def shp(v):
    return {(t[2], t[3]) for t in v if t[0] == 'sq' and (t[2], t[3]) != (1, 2)}


print(f"small table: {len(small)} keys, run {MS}, max non-block filler shapes "
      f"{max(len(shp(v[2])) for v in small.values())}, union {sorted(set().union(*[shp(v[2]) for v in small.values()]))}")
print(f"big table: {len(big)}, run {MB}, max non-block filler shapes {max(len(shp(v)) for v in big.values())}, "
      f"union {sorted(set().union(*[shp(v) for v in big.values()]))}")
json.dump({'MS': MS, 'MB': MB, 'small': {str(k): v for k, v in small.items()},
           'big': {str(k): v for k, v in big.items()}},
          open('research/m4/w0/lean/run_tables.json' if False else 'run_tables.json', 'w'))
