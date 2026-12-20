"""B6: enumerate the orders of a tile family and the torque as an affine function of the family
index.  A family = signed entries, each (value at index 0, step per index); torque of an order =
sum offset * entry.  Reports, for each family, the orders whose torque is CONSTANT along the
family ("conserved torque"), and the minimal |slope| otherwise."""
from itertools import permutations
import sympy as sp

def analyse(name, entries, show=6):
    """entries: list of (label, sign, sympy value0, step) ; signed entry = sign*(value0 + step*i)."""
    k = len(entries)
    res = {}
    for perm in permutations(range(k)):
        # perm[j] = entry at offset j
        const = sum(j * entries[e][1] * entries[e][2] for j, e in enumerate(perm))
        slope = sum(j * entries[e][1] * entries[e][3] for j, e in enumerate(perm))
        res[perm] = (sp.expand(const), slope)
    zero = [(p, c) for p, (c, s) in res.items() if s == 0]
    print(f"== {name}: {k} entries, {len(res)} orders; slopes: {sorted(set(abs(s) for c, s in res.values()))}")
    seen = set()
    for p, c in zero:
        # reversal gives -D: keep one of each
        key = sp.expand(c)
        if sp.expand(-c) in seen:
            continue
        seen.add(key)
        if len(seen) <= show:
            print("   const torque:", [(('+' if entries[e][1] > 0 else '-') + entries[e][0]) for e in p], " D =", c)
    print(f"   {len(seen)} constant-torque orders up to reversal")
    return res

s, v, x, w, y, C, D = sp.symbols('s v x w y C D')
# slide triple: s' + b' = v' ; s', b' step +2, v' step +4 ; b' = s' + D
analyse("slide triple", [("s'", +1, s, 2), ("b'", +1, s + D, 2), ("v'", -1, 2 * s + D, 4)])
# fold triple: s + v = b ; s +2, v -4, b -2
analyse("fold triple", [("s", +1, s, 2), ("v", +1, v, -4), ("b", -1, s + v, -2)])
# five (baseline): {s, v, x+4 | b+4, x}, pairs = consecutive V-dominoes (x step 8)
for t in (8, -8, 4, -4, 2, -2, 16, -16, 12, -12):
    analyse(f"five, stretch 4, pair step {t}", [("s", +1, s, 2), ("v", +1, v, -4), ("b+4", -1, s + v + 4, -2),
                                   ("x+4", +1, x + 4, t), ("x", -1, x, t)], show=3)
for t in (4, -4, 8, -8):
    analyse(f"five, stretch 2, domino step {t}", [("s", +1, s, 2), ("v", +1, v, -4), ("b+2", -1, s + v + 2, -2),
                                   ("x+2", +1, x + 2, t), ("x", -1, x, t)], show=3)
# free six: {w+4, x, x+4 | w, x+2, x+6}
for tw, tx in ((8, 8), (8, -8), (16, 8), (8, 16), (8, 4), (4, 8), (2, 8)):
    analyse(f"free six, pair step {tw}, coin step {tx}",
            [("w+4", +1, w + 4, tw), ("w", -1, w, tw), ("x", +1, x, tx), ("x+2", -1, x + 2, tx),
             ("x+4", +1, x + 4, tx), ("x+6", -1, x + 6, tx)], show=3)
