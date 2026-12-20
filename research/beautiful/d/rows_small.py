"""Agent D2: smallest N' for the 16 rows of rows_out.txt: re-solve each row at one large N', read
the tiling by ranks, and check it exactly at every N' of its class in [40, 8192], together with
room for one reserve run quad per end and two per side of each site (all windows disjoint, inside
their chains)."""
import re
from gadget import ENDS
from gadget2 import SITES, site_elems
from ends import end_elems
import verify_all as V
from rows import solve_min, FREE

worst = 0
for line in open('rows_out.txt'):
    pc, t, cc = (int(x) for x in re.findall(r'pc=(\d) t=(\d) cc=(\d)', line)[0])
    mod, ncl = (int(x) for x in re.findall(r"N'mod(\d+)=(\d+)", line)[0])
    g = eval(re.search(r'g=(\([^)]*\))', line).group(1))
    sv = eval(re.search(r'sites=(\([^)]*\))', line).group(1))
    gs = (0,) + sv + (0,) * (len(SITES) - 3)
    nfree = {0: 1, 1: 2, 2: 0, 3: 1}[cc]
    Np0 = (1 << 21) + ncl
    one = cc == 2
    tiles, frees, _ = solve_min(Np0, g, gs, nfree, one, allowed=None if (pc == 1 or cc == 2) else FREE[(pc, t)])
    ranks = V.gset(Np0, g, gs); ranks[1] = 'ONE'
    rt = [[(1 if v > 0 else -1, ranks[abs(v)]) for v in tt] for tt in tiles]
    rf = [ranks[x] for x in frees if x != 1]
    bad = []
    for Np in range(ncl if ncl >= 40 else ncl + mod * ((40 - ncl) // mod + 1), 8192, mod):
        allel = []
        for e, ge in zip(ENDS, g):
            allel += end_elems(Np, e, 0, ge + 4)
        for site, gg in zip(SITES, gs):
            if gg:
                allel += site_elems(Np, site[0], site[1], site[2], gg + 8)
        room = len(allel) == len(set(allel)) and min(allel) > Np // 4 and max(allel) <= Np
        ok = room and V.check(Np, g, gs, rt, rf, one)
        if not ok:
            bad.append(Np)
    mx = max(bad) if bad else None
    worst = max(worst, mx or 0)
    print('pc=%d t=%d r-row g=%s sites=%s: failing N\' (room or tiling) up to %s, count %d' % (pc, t, g, sv, mx, len(bad)), flush=True)
print('all rows valid for every N\' >', worst)
