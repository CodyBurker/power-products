"""Agent D: uniform verification of the gadget lemma over residue classes (exact checks).

For each transition (parent class pc, step t) and each reachable end residue r', and each residue
class of the parent N mod MOD (N = 2 pc mod 8), find a gadget tiling at one large N', express it
by RANKS (end e, k-th extreme element; site s, k-th element of the block), and check that the same
rank tiling is a valid tiling (zero-sum, exact cover of the gadget set minus free) at many N' of
the same class, of sizes 2^12 .. 2^30.  Output: one line per (transition, r', class) + summary.
Usage: verify_all.py MOD
"""
import sys
import itertools
from gadget import ENDS, reachable, try_gadget
from gadget2 import SITES, site_elems, try2
from ends import end_elems

MOD = int(sys.argv[1]) if len(sys.argv) > 1 else 128


def gset(N, gend, gs):
    ranks = {}
    for e, ge in zip(ENDS, gend):
        for k, x in enumerate(end_elems(N, e, 0, ge)):
            ranks[x] = (e, k)
    for s, g in zip(SITES, gs):
        for k, x in enumerate(site_elems(N, s[0], s[1], s[2], g)):
            ranks[x] = (s, k)
    return ranks


def check(Np, gend, gs, rtiles, rfree, one):
    ranks = gset(Np, gend, gs)
    inv = {v: k for k, v in ranks.items()}
    if len(inv) != len(ranks):
        return False
    used = []
    for t in rtiles:
        vals = [sg * (1 if r == 'ONE' else inv[r]) for sg, r in t]
        if sum(vals) != 0:
            return False
        used += [r for sg, r in t]
    used += list(rfree)
    want = set(ranks.values()) | ({'ONE'} if one else set())
    return len(used) == len(set(used)) and set(used) | ({'ONE'} if one else set()) == want


def solve(Np, gend, gs, pc, t, cc):
    if pc == 1:
        res = try2(Np, gend, gs, 0 if cc == 2 else 1, cc == 2, timeout=10)
    else:
        from gadget import FREE
        free = FREE[(pc, t)]
        if cc == 2:
            res = try2(Np, gend, gs, 0, True, timeout=10)
        else:
            res = try_gadget(Np, gend, free, timeout=10)
    return res


if __name__ == '__main__':
    bad = 0
    total = 0
    seen = set()
    only1 = len(sys.argv) > 2
    for (pc, t, cc, r, gp) in reachable():
        if only1 and pc != 1:
            continue
        if (pc, t, r) in seen:
            continue
        seen.add((pc, t, r))
        for cls in range(2 * pc, MOD, 8):
            # candidate sizes, smallest first
            opts = []
            for js in itertools.product(range(3), repeat=4):
                gend = tuple(ri + 4 * j for ri, j in zip(r, js))
                for gsv in (itertools.product((0, 4), repeat=2) if pc == 1 else [(0, 0)]):
                    gs = (0,) + gsv + (0,) * (len(SITES) - 3)
                    opts.append((sum(gend) + sum(gs), gend, gs))
            opts.sort()
            ok = False
            for tot, gend, gs in opts:
                N0 = (1 << 22) + cls
                Np = 2 * N0 + 2 * t
                res = solve(Np, gend, gs, pc, t, cc)
                if not isinstance(res, tuple):
                    continue
                tiles, frees = res
                ranks = gset(Np, gend, gs)
                ranks[1] = 'ONE'
                rtiles = [[(1 if v > 0 else -1, ranks[abs(v)]) for v in tt] for tt in tiles]
                rfree = [ranks[x] for x in frees if x != 1]
                one = cc == 2 or 1 in frees
                good = True
                for mag in range(12, 31, 2):
                    for jj in range(2):
                        M = (1 << mag) + MOD * (3 + 5 * jj) + cls
                        if not check(2 * M + 2 * t, gend, gs, rtiles, rfree, cc == 2):
                            good = False
                            break
                    if not good:
                        break
                if good:
                    ok = True
                    break
            total += 1
            if not ok:
                bad += 1
            print('pc=%d t=%d cc=%d r=%s Nmod%d=%d: %s g=%s sites=%s' % (pc, t, cc, r, MOD, cls,
                  'OK' if ok else 'FAIL', gend if ok else '-', gs[:3] if ok else '-'))
            sys.stdout.flush()
    print('summary: %d of %d (transition, residue, class) cases verified, %d failed' % (total - bad, total, bad))
