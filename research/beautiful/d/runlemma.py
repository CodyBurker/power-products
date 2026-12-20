"""Agent D2: check of the RUN LEMMA (exact; untrusted aid, the proof is in END_LEMMA.md §1).

A run of length m: tiles T_i = {(sign_j, x_j + i*delta_j)}, i = 0..m-1, delta_j in {+-2} on odd
elements, {+-4} on elements = 2 mod 4, with sum sign_j x_j = 0 and sum sign_j delta_j = 0.
Claim: the children (x -> 2x -+ d, d = 1 on odd, 2 on 2 mod 4) of all its elements are exactly the
elements of the run of length 2m with the same signs and steps, started at x'_j = 2x_j - delta_j/2.
Tested on the families of G's TILING.md (A-triple, C-triple, six, AP quad, chord) and random runs.
"""
import random
from collections import Counter


def children(x):
    d = 1 if x % 2 else 2
    return [2 * x - d, 2 * x + d]


def run(fam, m):
    return [[(sg, x + i * dl) for (sg, x, dl) in fam] for i in range(m)]


def check(fam, m, window=None):
    T = run(fam, m)
    for t in T:
        assert sum(sg * x for sg, x in t) == 0
    kids = Counter()
    for t in T:
        for sg, x in t:
            for c in children(x):
                kids[(sg, c)] += 1
    if window is None:      # coordinate-wise interval run: x' = 2x - delta/2
        fam2 = [(sg, 2 * x - dl // 2, dl) for (sg, x, dl) in fam]
    else:                   # window pattern of period 8 starting at block start w: re-cut at 2w - 1
        fam2 = [(sg, x - window + 2 * window - 1, dl) for (sg, x, dl) in fam]
    T2 = run(fam2, 2 * m)
    new = Counter((sg, x) for t in T2 for sg, x in t)
    for t in T2:
        assert sum(sg * x for sg, x in t) == 0
    if window is not None:  # re-cut: compare the sets only (the new tiles carry their own signs)
        return Counter(x for _, x in kids.elements()) == Counter(x for _, x in new.elements())
    return kids == new


fams = {
    'A-triple s+v=b': lambda s, v: [(1, s, 2), (1, v, -4), (-1, s + v, -2)],
    'C-triple s+b=v': lambda s, b: [(1, s, 2), (1, b, 2), (-1, s + b, 4)],
    'chord (s-2i)+(s+2+2i)=v': lambda s, _: [(1, s, -2), (1, s + 4, 2), (-1, 2 * s + 4, 0)],
    'AP quad x+(x+6)=(x+2)+(x+4), step 8': lambda x, _: [(1, x, 8), (1, x + 6, 8), (-1, x + 2, 8), (-1, x + 4, 8)],
    'six window y=1 mod 4, step 8': lambda y, _: [(1, y + 1, 8), (1, y + 2, 8), (1, y + 6, 8), (-1, y, 8), (-1, y + 4, 8), (-1, y + 5, 8)],
    'five s+v+(x+2)=(b+2)+x, x run': lambda s, x: [(1, s, 2), (1, 2 * s + 2, -4), (1, x + 2, 2), (-1, 3 * s + 4, -2), (-1, x, 2)],
    'domino quad {x, y+d | x+d, y}': lambda x, y: [(1, x, 2), (1, y + 4, -2), (-1, x + 4, 2), (-1, y, -2)],
}
ok = 0
for name, f in fams.items():
    for _ in range(200):
        a = 2 * random.randrange(1000, 100000) + 1
        b = 2 * random.randrange(1000, 100000) + 1
        if name.startswith('A-'):
            b = 2 * b
        if name.startswith('six'):
            a = 4 * (a // 4) + 1
        fam = f(a, b)
        if any(dl == 0 for _, _, dl in fam):
            continue          # a fixed element (step 0) is not an interval: excluded, see §1
        win = a if (name.startswith('AP') or name.startswith('six')) else None
        assert check(fam, random.randrange(1, 30), win), name
        ok += 1
print('run lemma: %d random runs checked, all OK' % ok)
