"""Agent H round 2: worked example in the frame at N = 64 (n = 32) built from natural pieces:
6 triples s + v = b (s odd in (16,32], v = 2 mod 4 in (32,64], b odd in (32,64]),
2 ladder quads (arithmetic progressions of odd numbers), 1 five, 1 free exponent z on the cell 1.
Balance: one triple's order fixes parity; non-ladder tiles mirrored greedily; the ladder cancels
the rest.  Exact check of the final products.  Run: python3 frame_example64.py"""
import sys
from itertools import combinations, permutations, product
from math import prod
from frame_example import E, columns, D, orders, ladder_values, signed_versions

N = 64
S = [x for x in E(N) if x % 2 and x <= N // 2]
V = [x for x in E(N) if x % 2 == 0]
B = [x for x in E(N) if x % 2 and x > N // 2]

def search():
    """two AP quads of odd numbers (the ladder), then an exact cover of the rest by six zero-sum
    triples, one zero-sum five and the free exponent z (backtracking on the smallest element)."""
    Ev = E(N)
    aps = [q for q in combinations(Ev, 4) if q[0] % 2 and q[1] - q[0] == q[2] - q[1] == q[3] - q[2]]
    trip = [t for t in combinations(Ev, 3) if signed_versions(t)]
    for q1, q2 in combinations(aps, 2):
        if set(q1) & set(q2): continue
        rest0 = [x for x in Ev if x not in q1 + q2]
        def rec(rest, acc):
            if len(acc) == 6:
                for z in rest:
                    F = [x for x in rest if x != z]
                    if signed_versions(F):
                        yield acc, F, z
                return
            x = rest[0]
            # x is in a triple, or x is z / in the five (then skip it: put it aside)
            for t in trip:
                if t[0] == x and t[1] in rest and t[2] in rest:
                    yield from rec([y for y in rest if y not in t], acc + [t])
            if len(rest) > 6 + 3 * (6 - len(acc)) - 6 + 0 and False:
                pass
        def rec2(rest, aside, acc):
            if len(acc) == 6:
                pool = aside + rest
                if len(pool) != 6: return
                for z in pool:
                    F = [x for x in pool if x != z]
                    if signed_versions(F):
                        yield acc, F, z
                return
            if not rest: return
            x = rest[0]
            if len(aside) < 6:
                yield from rec2(rest[1:], aside + [x], acc)
            for t in trip:
                if t[0] == x and t[1] in rest and t[2] in rest:
                    yield from rec2([y for y in rest if y not in t], aside, acc + [list(t)])
        for acc, F, z in rec2(rest0, [], []):
            yield q1, q2, acc, F, z

def balance(triples, five, quads):
    others = [tuple(t) for t in triples] + [tuple(five)]
    def tri_order(t, kind):
        t = sorted(t); b = t[2]; s, v = (t[0], t[1]) if t[0] + t[1] == b else (None, None)
        s, v = t[0], t[1]          # the largest is the sum of the other two
        return {"v-s": (s, -b, v), "2s+v": (-b, v, s), "s+2v": (-b, s, v)}[kind]
    for kind in ("v-s", "2s+v"):
        ch = {t: tri_order(t, "v-s") for t in others[:6]}
        ch[others[0]] = tri_order(others[0], kind)      # parity choice
        ch[others[6]] = min(orders(others[6]), key=lambda o: abs(D(o)))
        run, final, steps = 0, {}, []
        for t in sorted(others, key=lambda t: -abs(D(ch[t]))):
            o = ch[t]
            if run * D(o) > 0: o = tuple(reversed(o))
            final[t] = o; run += D(o); steps.append((list(o), D(o), run))
        lv = [ladder_values(q) for q in quads]
        for (a, oa), (b, ob) in product(lv[0].items(), lv[1].items()):
            if a + b == -run and a != 0 and b != 0:
                final[quads[0]], final[quads[1]] = oa, ob
                return final, steps, run, (a, b), kind
    return None

for q1, q2, triples, five, z in search():
    r = balance(triples, five, [q1, q2])
    if r: break
final, steps, run, (a, b), kind = r
cols = columns(N)
plan = {1: [3, 3], 3: [5], 5: [4], 7: [4], 9: [3], 11: [3], 13: [3], 15: [3]}
pool = {}
for t, o in final.items(): pool.setdefault(len(t), []).append(o)
lhs, rhs = [(1, z)], []
print(f"=== N = {N} (n = {N//2}); z = {z} on the cell 1 (1^{z} = 1) ===")
print("tiles: triples", triples, " five", five, " ladder quads", q1, q2)
print("greedy mirroring (tile, D, running sum):")
for st in steps: print("   ", st)
print(f"non-ladder total {run}; ladder quads (steps {q1[1]-q1[0]}, {q2[1]-q2[0]}) set to {a} and {b} (each from {{0, ±3d, ±4d, ±5d}})")
for k in sorted(cols):
    cells = cols[k][1:] if k == 1 else cols[k]
    seq = [pool[s].pop(0) for s in plan[k]]
    flat = [v for o in seq for v in o]
    print(f"  column {k:>2} cells {cells}: " + " | ".join(f"{list(o)} D={D(o)}" for o in seq))
    for c, v in zip(cells, flat): (lhs if v > 0 else rhs).append((c, abs(v)))
assert sorted(v for pr in lhs + rhs for v in pr) == list(range(1, N + 1))
ok = prod(x ** y for x, y in lhs) == prod(x ** y for x, y in rhs)
print("total D =", sum(D(o) for o in final.values()))
print("LHS:", " * ".join(f"{x}^{y}" for x, y in sorted(lhs)))
print("RHS:", " * ".join(f"{x}^{y}" for x, y in sorted(rhs)))
print("products equal (exact):", ok)
sys.exit(0 if ok else 1)
