"""Python cross-check for the greedy X-sign lemma (W0, item 1).

Parses `fixedTiles` from PowerProducts/Tiling.lean, forms the 45 non-AB types and the star type
exactly as in WindowsTargets.lean (`nonABTypes`, `sDef`, `basisCoord`), and computes
  B3 = sum over non-AB types of max_sw |(bc1, bc2, bc3)(sDef ty sw)|^2  + 2 * (same for star)
  B2 = same with (bc2, bc3) only
  E1 = sum of max_sw |bc0| (+ 2 * star)  (sign-independent: = tgtT 0 = 310)
The greedy lemma gives |t_b| <= floor(sqrt(B)) for b in the chosen coordinates.
Also runs the greedy on random orders/orientations as a sanity check.
Usage: python greedy_check.py <repo root>"""
import math
import os
import random
import re
import sys

root = sys.argv[1] if len(sys.argv) > 1 else '.'
src = open(os.path.join(root, 'PowerProducts/Tiling.lean')).read()
body = src[src.index('def fixedTiles'):src.index('def inFixed')]
tiles = []
for m in re.finditer(r'⟨(.*?)⟩', body):
    vs = [tuple(int(x) for x in t.split(',')) for t in re.findall(r'\(([^()]*)\)', m.group(1))]
    tiles.append(vs)
assert len(tiles) == 49


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def bv(i):
    return [(1, 0, 0, 0), (0, 1, 0, 0), (-2, 0, 1, 0), (0, 2, 0, -1)][i]


AB = {(bv(0), bv(1)), (bv(2), bv(0)), (bv(3), bv(0))}
types = []
for t in tiles:
    ty = (sub(t[1], t[0]), sub(t[2], t[0]))
    if ty not in AB and ty not in types:
        types.append(ty)
star = ((3, 0, 0, -1), (2, -1, 0, 0))
assert len(types) == 45 and star in types


def sdef(ty, sw):
    a, b = (1, 2) if sw else (2, 1)
    return tuple(a * u + b * v for u, v in zip(*ty))


def bc(w):
    return (w[0] + 2 * w[2], w[1] + 2 * w[3], w[2], -w[3])


for w in [(1, 2, 3, 4), (0, 0, 0, 1)]:
    c = bc(w)
    r = tuple(sum(c[b] * bv(b)[i] for b in range(4)) for i in range(4))
    assert r == w, r
items = types + [star, star]


def B(coords):
    return sum(max(sum(bc(sdef(ty, sw))[j] ** 2 for j in coords) for sw in (False, True))
               for ty in items)


E1 = sum(max(abs(bc(sdef(ty, sw))[0]) for sw in (False, True)) for ty in items)
B3, B2 = B((1, 2, 3)), B((2, 3))
print(f"items {len(items)} (45 non-AB types incl. star, + 2 extra star)")
print(f"E1 (sum max |e1|) = {E1}")
print(f"B3 = {B3}, isqrt = {math.isqrt(B3)}")
print(f"B2 = {B2}, isqrt = {math.isqrt(B2)}")
for j in range(4):
    s = sum(max(abs(bc(sdef(ty, sw))[j]) for sw in (False, True)) for ty in items)
    print(f"  coord {j}: sum max|c| = {s}")
random.seed(1)
worst3 = worst2 = 0
for trial in range(20000):
    it = items[:]
    random.shuffle(it)
    for coords, tag in (((1, 2, 3), 3), ((2, 3), 2)):
        S = [0, 0, 0, 0]
        for ty in it:
            w = bc(sdef(ty, random.random() < .5))
            dot = sum(S[j] * w[j] for j in coords)
            e = -1 if dot > 0 else 1
            S = [S[j] + e * w[j] for j in range(4)]
        n2 = sum(S[j] ** 2 for j in coords)
        assert n2 <= (B3 if tag == 3 else B2)
        m = max(abs(S[j]) for j in coords)
        if tag == 3:
            worst3 = max(worst3, m)
        else:
            worst2 = max(worst2, m)
print(f"random greedy runs: max coord seen 3d {worst3}, 2d {worst2}")
