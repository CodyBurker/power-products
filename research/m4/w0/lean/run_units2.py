"""Run-parity search with explicit witnesses (W0 item 2).

Perfect matchings of [0, m) into pairs (a, a + g), 1 <= g <= D, such that
  * pairs of equal gap have disjoint hulls (a + g < a' for a < a'), if HULL=1;
  * the parity of the number of pairs of gap g equals [g in v] for every g >= 2.
BFS over positions; state = tuple of (offset, gap) of reserved future cells + parity bitmask.
For every v subset of {2..D} with an even number of even elements, record the least m and one
witness matching.  Writes the table to run_table_D{D}_H{HULL}.txt (one line per v: v-bitmask m pairs).
Usage: python run_units2.py D HULL [mmax]
"""
import sys

D = int(sys.argv[1])
HULL = int(sys.argv[2])
MMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 40

# state: (reserved, par) -> witness pairs (tuple); reserved: tuple of sorted (offset, gap)
start = ((), 0)
layer = {start: ()}
best = {}
for x in range(MMAX + 1):
    for (res, par), wit in layer.items():
        if not res and x % 2 == 0 and par not in best:
            best[par] = (x, wit)
    new = {}
    for (res, par), wit in layer.items():
        if res and res[0][0] == 0:
            nres = tuple((o - 1, g) for o, g in res[1:])
            key = (nres, par)
            if key not in new:
                new[key] = wit
            continue
        used = {o for o, _ in res}
        opengaps = {g for _, g in res}
        for g in range(1, D + 1):
            if g in used:
                continue
            if HULL and g in opengaps:
                continue
            p2 = par ^ (1 << (g - 2)) if g >= 2 else par
            nres = tuple(sorted([(o - 1, gg) for o, gg in res] + [(g - 1, g)]))
            key = (nres, p2)
            if key not in new:
                new[key] = wit + ((x, x + g),)
    layer = new

nv = 1 << (D - 1)


def valid(v):
    ev = sum(1 for g in range(2, D + 1) if (v >> (g - 2)) & 1 and g % 2 == 0)
    return ev % 2 == 0


vs = [v for v in range(nv) if valid(v)]
miss = [v for v in vs if v not in best]
print(f"D={D} HULL={HULL}: valid v {len(vs)}, realised {len(vs) - len(miss)}, missing {len(miss)}")
worst = max(best[v][0] for v in vs if v in best)
wv = [v for v in vs if v in best and best[v][0] == worst]
print("worst m:", worst, "e.g. v =", [g for g in range(2, D + 1) if (wv[0] >> (g - 2)) & 1],
      best[wv[0]][1])
with open(f"research/m4/w0/lean/run_table_D{D}_H{HULL}.txt", "w") as f:
    for v in vs:
        if v in best:
            m, w = best[v]
            f.write(f"{v} {m} {list(w)}\n")
