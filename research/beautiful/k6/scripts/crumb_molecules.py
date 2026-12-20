"""Which sets of at most three crumbs on column 1 have torque 0 identically (exact in the anchor)?

A crumb = an exponent e on the cell 2^j, torque j * e, on either side.  Members near the bottoms
of the ladders are s + 2i (O) and 2s + 4u (V); near the tops they are M - 2i (O, M = N - 1) and
M + c - 4u (V, c = +1 for n odd, -1 for n even).  Levels 1..12 (the level 0 is free anyway).
Design-time enumeration (not part of any builder).  Usage: crumb_molecules.py
"""
from itertools import combinations, permutations, product


def search(members, name, maxlev=12, maxk=3):
    seen = {}
    for k in range(2, maxk + 1):
        for ms in combinations(members, k):
            for levs in permutations(range(1, maxlev + 1), k):
                for sg in product((1, -1), repeat=k):
                    if sg[0] < 0:
                        continue
                    if sum(s * l * m[0] for s, l, m in zip(sg, levs, ms)) == 0 and \
                       sum(s * l * m[1] for s, l, m in zip(sg, levs, ms)) == 0:
                        seen.setdefault(tuple(m[2] for m in ms), (levs, sg))
    print(f"{name}: {len(seen)} sets of members with a zero-torque placement")
    for key, (levs, sg) in seen.items():
        print("   ", " ".join(key), " levels", levs, " sides", sg)


if __name__ == "__main__":
    bottom = [(1, 2 * i, f"O+{2*i}") for i in range(4)] + [(2, 4 * u, f"V+{4*u}") for u in range(4)]
    search(bottom, "bottoms")
    for c in (1, -1):
        top = [(1, -2 * i, f"O-{2*i}") for i in range(4)] + [(1, c - 4 * u, f"V{c:+d}-{4*u}") for u in range(4)]
        search(top, f"tops (top of V = top of O {c:+d})")
    print("completed")
