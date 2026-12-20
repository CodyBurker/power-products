"""B6: complementary pairs of tiles.  For two neighbouring tiles of a family (entries affine in the
symbols), list the pairs of orders (O1, O2) with D(O1) + D(O2) identically 0 (after possibly
turning one over, i.e. D1 = D2 or D1 = -D2), or equal to a small constant."""
from itertools import permutations
from collections import defaultdict
import sympy as sp

def torques(entries):
    out = defaultdict(list)
    for perm in permutations(range(len(entries))):
        d = sp.expand(sum(j * entries[e][1] * entries[e][2] for j, e in enumerate(perm)))
        out[d].append(perm)
    return out

def name(entries, p):
    return "(" + ", ".join(('+' if entries[e][1] > 0 else '-') + str(entries[e][2]) for e in p) + ")"

def pairs(title, E1, E2, maxconst=20, show=4):
    T1, T2 = torques(E1), torques(E2)
    found = defaultdict(list)
    for d1 in T1:
        for d2 in T2:
            r = sp.expand(d1 + d2)
            if r.is_number and abs(r) <= maxconst:
                found[int(abs(r))].append((d1, d2))
    print(f"== {title}")
    for r in sorted(found):
        fs = found[r]
        print(f"   |D1 + D2| = {r}: {len(fs)} pairs of torque forms")
        for d1, d2 in fs[:show]:
            print(f"      D1 = {d1}  by {name(E1, T1[d1][0])};   D2 = {d2}  by {name(E2, T2[d2][0])}")
    if not found:
        print("   none")

s, v, x, w = sp.symbols('s v x w')
def five(s, v, lo, hi, stretch):
    return [("s", +1, s), ("v", +1, v), ("hi", +1, hi), ("b", -1, s + v + stretch), ("lo", -1, lo)]
# two neighbouring fold fives sharing one coin x, x+2, x+4, x+6, re-cut into {x, x+4}, {x+2, x+6}
pairs("fives i, i+1 (stretch 4), pairs {x,x+4},{x+2,x+6}", five(s, v, x, x + 4, 4), five(s + 2, v - 4, x + 2, x + 6, 4))
pairs("fives i, i+1 (stretch 4), pairs {x+2,x+6},{x,x+4}", five(s, v, x + 2, x + 6, 4), five(s + 2, v - 4, x, x + 4, 4))
pairs("fives i, i+1 (stretch 2), dominoes {x,x+2},{x+4,x+6}", five(s, v, x, x + 2, 2), five(s + 2, v - 4, x + 4, x + 6, 2))
pairs("fives i, i+1 (stretch 2), dominoes {x+4,x+6},{x,x+2}", five(s, v, x + 4, x + 6, 2), five(s + 2, v - 4, x, x + 2, 2))
pairs("fives i, i+1 (stretch 4), V-dominoes {w,w+4},{w+8,w+12}", five(s, v, w, w + 4, 4), five(s + 2, v - 4, w + 8, w + 12, 4))
pairs("fives i, i+1 (stretch 4), V-dominoes {w+8,w+12},{w,w+4}", five(s, v, w + 8, w + 12, 4), five(s + 2, v - 4, w, w + 4, 4))
def six(w, x):
    return [("w+4", +1, w + 4), ("w", -1, w), ("x", +1, x), ("x+2", -1, x + 2), ("x+4", +1, x + 4), ("x+6", -1, x + 6)]
pairs("free sixes j, j+1: (w, x), (w+8, x+8)", six(w, x), six(w + 8, x + 8))
pairs("free sixes j, j+1: (w, x), (w+8, x-8)", six(w, x), six(w + 8, x - 8))
