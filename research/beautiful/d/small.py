"""Agent D: smallest N' for which the gadget lemma holds (direct solve per N', fixed gadget sizes
from verify_all.py, plus room for one reserve run quad at each end and two around each site)."""
import sys
from gadget import reachable, ENDS
from gadget2 import SITES, site_elems
from ends import end_elems
import verify_all as V

SIZES = {}
for line in open('verify_all_out.txt'):
    if line.startswith('pc='):
        p = line.split()
        pc, t = int(p[0][3]), int(p[1][2])
        r = eval(line[line.index('r=') + 2:line.index(' Nmod')])
        g = eval(line[line.index('g=') + 2:line.index(' sites')])
        s = eval(line[line.index('sites=') + 6:])
        SIZES[(pc, t, r)] = (g, s)
fails = []
for Np in range(int(sys.argv[1]), int(sys.argv[2]), 2):
    N = (Np - 2) // 2 if (Np // 2) % 2 == 1 else Np // 2
    t = 1 if (Np // 2) % 2 == 1 else 0
    N = (Np - 2 * t) // 2
    if N % 2:
        continue
    pc = (N // 2) % 4
    cc = (Np // 2) % 4
    for (pc2, t2, cc2, r, gp) in reachable():
        if pc2 != pc or t2 != t:
            continue
        g, s = SIZES[(pc, t, r)]
        gs = (0,) + s[1:] + (0,) * (len(SITES) - 3)
        # room: windows plus reserves must be disjoint
        allel = []
        for e, ge in zip(ENDS, g):
            allel += end_elems(Np, e, 0, ge + 4)
        for site, gg in zip(SITES, gs):
            if gg:
                allel += site_elems(Np, site[0], site[1], site[2], gg + 8)
        if len(allel) != len(set(allel)) or min(allel) <= Np // 4:
            fails.append((Np, pc, t, r, 'overlap'))
            continue
        res = V.solve(Np, g, gs, pc, t, cc)
        if not isinstance(res, tuple):
            fails.append((Np, pc, t, r, res))
print('failures:', len(fails))
print('largest failing N\':', max(f[0] for f in fails) if fails else None)
print(fails[-10:])
