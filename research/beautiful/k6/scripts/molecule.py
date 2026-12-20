"""Agent K: design-time search for SEAM MOLECULES (not used by the builder at run time).

A molecule = a small set of exponents near the top of S (O-members tau + off, V-members
2 tau + off, optionally the number 1) cut into zero-sum tiles whose torques cancel identically in
tau.  Used to decide which residue classes can be closed exactly, and how.

    molecule.py "O offsets" "V offsets" [--one] [--max K]

Elements: O: tau + o (o even), V: 2 tau + v (v = 0 mod 4), one: the constant 1.
Tile torque D = c * tau + k for an order; a molecule needs sum of signed (c, k) = (0, 0).
"""
import sys
from itertools import combinations, permutations, product


def tiles_of(elems):
    """all zero-sum signed subsets of size 3..6 (identically in tau), each with the set of
    torques (c, k) over all orders; the sign pattern is normalised (first element +)."""
    out = []
    n = len(elems)
    for size in (3, 4, 5, 6):
        for sub in combinations(range(n), size):
            for signs in product((1, -1), repeat=size - 1):
                sg = (1,) + signs
                if sum(s * elems[i][0] for s, i in zip(sg, sub)) or sum(s * elems[i][1] for s, i in zip(sg, sub)):
                    continue
                ds = {}
                for perm in permutations(range(size)):
                    c = sum(pos * sg[j] * elems[sub[j]][0] for j, pos in enumerate(perm))
                    k = sum(pos * sg[j] * elems[sub[j]][1] for j, pos in enumerate(perm))
                    if (c, k) not in ds and (-c, -k) not in ds:
                        ds[(c, k)] = perm
                out.append((frozenset(sub), sub, sg, ds))
    return out


def name(e):
    c, k, _ = e
    if c == 0:
        return str(k)
    base = "t" if c == 1 else "2t"
    return base + (f"{k:+d}" if k else "")


def search(elems, max_sol=10, max_tiles=4):
    tl = tiles_of(elems)
    full = frozenset(range(len(elems)))
    sols = []

    def rec(used, chosen, start):
        if len(sols) >= max_sol:
            return
        if used == full:
            # choose a torque for each tile with signed sum zero
            def pick(i, c, k, acc):
                if len(sols) >= max_sol:
                    return
                if i == len(chosen):
                    if c == 0 and k == 0:
                        sols.append(list(acc))
                    return
                fs, sub, sg, ds = chosen[i]
                for (dc, dk), perm in ds.items():
                    for s in (1, -1):
                        pick(i + 1, c + s * dc, k + s * dk, acc + [(sub, sg, perm, s, (dc, dk))])
            pick(0, 0, 0, [])
            return
        if len(chosen) >= max_tiles:
            return
        first = min(full - used)
        for idx in range(len(tl)):
            fs = tl[idx][0]
            if first in fs and not (fs & used):
                rec(used | fs, chosen + [tl[idx]], idx)
    rec(frozenset(), [], 0)
    return sols


def show(elems, sol):
    parts = []
    for sub, sg, perm, s, d in sol:
        order = sorted(range(len(sub)), key=lambda j: perm[j])
        txt = " ".join(("+" if sg[j] * s > 0 else "-") + name(elems[sub[j]]) for j in order)
        parts.append(f"[{txt}] D={s * d[0]}t{s * d[1]:+d}")
    return "  |  ".join(parts)


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    Oo = [int(x) for x in args[0].split()] if args[0].strip() else []
    Vo = [int(x) for x in args[1].split()] if len(args) > 1 and args[1].strip() else []
    elems = [(1, o, 'O') for o in Oo] + [(2, v, 'V') for v in Vo]
    if '--one' in sys.argv:
        elems.append((0, 1, '1'))
    mt = 4
    if '--max' in sys.argv:
        mt = int(sys.argv[sys.argv.index('--max') + 1])
    sols = search(elems, max_sol=12, max_tiles=mt)
    print(f"elements: {[name(e) for e in elems]}; molecules found (first {len(sols)}):")
    for s in sols:
        print("  ", show(elems, s))
