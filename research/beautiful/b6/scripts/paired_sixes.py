"""B6: is there a 'paired sixes' identity?  Take the natural material of two free sixes:
four consecutive elements of W (w, w+4, w+8, w+12) and eight consecutive odd numbers
(x, x+2, ..., x+14).  Enumerate every split into two zero-sum sixes A, B (identically in w, x)
and every order of each; report the splits with D(A) = +-D(B) identically.
Elements are (kind, offset): value = w + off (kind 'w') or x + off (kind 'x')."""
import sys
from itertools import combinations, permutations, product
from collections import defaultdict

def material(mode):
    if mode == 'W4+O8':
        return [('w', 0), ('w', 4), ('w', 8), ('w', 12)] + [('x', 2 * i) for i in range(8)]
    if mode == 'O12':       # twelve consecutive odd numbers (three coins)
        return [('x', 2 * i) for i in range(12)]
    if mode == 'W2+O10':
        return [('w', 0), ('w', 4)] + [('x', 2 * i) for i in range(10)]
    raise SystemExit("mode?")

def signings(elems):
    """all sign vectors making the six identically zero-sum"""
    out = []
    for sg in product((1, -1), repeat=6):
        if sg[0] < 0:
            continue                               # up to the global flip
        cw = sum(s for s, (k, o) in zip(sg, elems) if k == 'w')
        cx = sum(s for s, (k, o) in zip(sg, elems) if k == 'x')
        c0 = sum(s * o for s, (k, o) in zip(sg, elems))
        if cw == 0 and cx == 0 and c0 == 0:
            out.append(sg)
    return out

def torques(elems, sg):
    res = defaultdict(list)
    for perm in permutations(range(6)):
        a = sum(j * sg[e] for j, e in enumerate(perm) if elems[e][0] == 'w')
        b = sum(j * sg[e] for j, e in enumerate(perm) if elems[e][0] == 'x')
        c = sum(j * sg[e] * elems[e][1] for j, e in enumerate(perm))
        res[(a, b, c)].append(perm)
    return res

def show(elems, sg, perm):
    def nm(k, o):
        return (k + (f"+{o}" if o else ""))
    return "(" + ", ".join(('+' if sg[e] > 0 else '-') + nm(*elems[e]) for e in perm) + ")"

mode = sys.argv[1] if len(sys.argv) > 1 else 'W4+O8'
M = material(mode)
found = 0
nsplit = 0
for A in combinations(range(12), 6):
    if 0 not in A:
        continue                                   # A contains the first element (unordered split)
    Bc = [i for i in range(12) if i not in A]
    EA, EB = [M[i] for i in A], [M[i] for i in Bc]
    SA, SB = signings(EA), signings(EB)
    if not SA or not SB:
        continue
    for sa in SA:
        TA = torques(EA, sa)
        for sb in SB:
            nsplit += 1
            TB = torques(EB, sb)
            for (a, b, c), pa in TA.items():
                for key in ((a, b, c), (-a, -b, -c)):
                    if key in TB:
                        found += 1
                        if found <= 12:
                            print("A =", show(EA, sa, pa[0]), " B =", show(EB, sb, TB[key][0]),
                                  " D(A) = %d w + %d x + %d" % (a, b, c), " D(B) = %+d * D(A)" % (1 if key == (a, b, c) else -1))
                        break
print(f"mode {mode}: {nsplit} zero-sum splits (with signs); {found} (split, torque form) with D(A) = +-D(B)")
