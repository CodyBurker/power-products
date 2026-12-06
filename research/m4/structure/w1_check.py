"""W1 feasibility check (Python mirror of lean/W1Interfaces.lean `w1_of_parts`).

For n: M3 layout; B = hi - 108; gap pairing of E ∩ [1, B] (gp_aux rule: leftover = lowest pair
of an odd gap group, squares joined from the top); M3 windows on (B, hi]; then a *reshape*:
  * all gap-1 squares are split into gap-1 pairs; a floating ladder is built greedily from them
    (Q_i <= 2 + sum of previous Q, i.e. 1 :: Q complete with the rung-0 block's 1 counted by
    ZSpec's `1 ::`), until |Lad| >= 33 and sum Q >= NEED = max q over the rest - 1;
  * the other gap-1 pairs are re-matched consecutively; blk0 + 50 Fill blocks are taken from
    the resulting blocks;
  * twin count of Rest: twinlessNB (non-block shapes of odd multiplicity), and the same after
    greedy zero-sum quads per gap (q_a + q_b = q_c + q_d).
Checks the hypotheses of ZSpecW / NumW: (T) tw + |Lad| + 5 <= #AB, targets (221, 105, 93) and
the greedy-X variant (44, 44, 44).  Untrusted discovery aid; prints one line per n.
Usage: python3 w1_check.py n1 n2 [step]"""
import os
import sys
from collections import Counter, defaultdict
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import construct_nt as nt  # noqa: E402  (cwd = repo root, paths set)
from windows import get_table  # noqa: E402


def Phi(x):
    return sum(1 for k in range(1, x + 1) if gcd(k, 210) == 1)


def gap_pairing(L):
    groups = defaultdict(list)
    for a, b in zip(L[0::2], L[1::2]):
        groups[b - a].append(a)
    SQ, LP = [], []
    for g, xs in groups.items():
        xs.sort()
        if len(xs) % 2:
            LP.append((xs.pop(0), g))
        for a1, a2 in zip(xs[0::2], xs[1::2]):
            d = a2 - a1
            SQ.append((a1, g, d) if d > g else (a1, d, g))
    return SQ, LP


def windows(LP, P0):
    W = get_table()
    out = []
    odd = [p for p in LP if p[1] % 2]
    ev = sorted(p for p in LP if p[1] % 2 == 0)
    x = P0
    for a, g in odd:
        Lw, pp, sq = W[(g,)]
        (t, _), = pp
        out.append((a, g, x + t - a))
        out += [(x + s, p, q) for s, p, q in sq]
        x += Lw
    for (a1, g1), (a2, g2) in zip(ev[0::2], ev[1::2]):
        if g1 > g2:
            (a1, g1), (a2, g2) = (a2, g2), (a1, g1)
        Lw, pp, sq = W[(g1, g2)]
        (t1, _), (t2, _) = pp
        out.append((a1, g1, x + t1 - a1))
        out.append((a2, g2, x + t2 - a2))
        out += [(x + s, p, q) for s, p, q in sq]
        x += Lw
    assert x <= P0 + 108 and (P0 + 108 - x) % 4 == 0
    out += [(y, 1, 2) for y in range(x, P0 + 108, 4)]
    return out


def norm(x, p, q):
    return (x, min(p, q), max(p, q))


def quads_reduce(shapes):
    """shapes: Counter of (p, q) twinless shapes (one each). Greedy zero-sum quads per p."""
    byp = defaultdict(list)
    for (p, q) in shapes:
        byp[p].append(q)
    left = 0
    for p, qs in byp.items():
        qs = sorted(qs)
        alive = set(qs)
        changed = True
        while changed:
            changed = False
            s = sorted(alive)
            sums = {}
            for i in range(len(s)):
                for j in range(i + 1, len(s)):
                    t = s[i] + s[j]
                    if t in sums:
                        a, b = sums[t]
                        if len({a, b, s[i], s[j]}) == 4:
                            alive -= {a, b, s[i], s[j]}
                            changed = True
                            break
                    else:
                        sums[t] = (s[i], s[j])
                if changed:
                    break
        left += len(alive)
    return left


def check(n):
    Lay = nt.layout(n)
    A, Atop, hi, G = Lay['A'], Lay['Atop'], Lay['hi'], Lay['G']
    if A + 210 > hi:
        return dict(n=n, ok=False, why='room A+210>hi', hiA=hi - A)
    B = hi - 108
    E = sorted(Lay['E'])
    L = [x for x in E if x <= B]
    SQ, LP = gap_pairing(L)
    SQ += windows(LP, B + 1)
    SQ = [norm(*s) for s in SQ]
    assert sorted(z for x, p, q in SQ for z in (x, x + p, x + q, x + p + q)) == E
    # gap-1 pairs from all (1, Q) squares
    g1 = sorted(y for x, p, q in SQ if p == 1 for y in (x, x + q))
    other = [s for s in SQ if s[1] != 1]
    NEED = max(q for x, p, q in other) - 1 if other else 0
    # floating ladder: repeatedly take the highest unused pair u and the lowest unused l with
    # u - l <= S + 2 (S = sum so far; ZSpec's C = 1 :: Q needs Q_i <= 1 + 1 + S)
    import bisect
    avail = list(g1)
    Lad, S = [], 0
    while len(Lad) < 33 or S < NEED:
        if len(avail) < 2:
            return dict(n=n, ok=False, why='ladder: pairs exhausted', S=S, NEED=NEED)
        u = avail.pop()
        i = bisect.bisect_left(avail, u - (S + 2))
        if len(Lad) < 33 and S >= NEED:
            i = len(avail) - 1          # short rungs only (ones for e2/d5/d7), keep big pairs
        if i >= len(avail):
            return dict(n=n, ok=False, why='ladder: no partner', S=S)
        l = avail.pop(i)
        Q = u - l
        Lad.append((l, 1, Q))
        S += Q
    # re-match the remaining gap-1 pairs consecutively
    rest1 = [(a, 1, b - a) for a, b in zip(avail[0::2], avail[1::2])]
    if len(avail) % 2:
        return dict(n=n, ok=False, why='odd gap-1 pairs')
    blocks = [s for s in rest1 if s[2] == 2]
    if len(blocks) < 51:
        return dict(n=n, ok=False, why=f'blocks {len(blocks)} < 51')
    Rest = [s for s in rest1 if s not in blocks[:51]] + other
    if max(q for x, p, q in Rest) > S + 1:
        return dict(n=n, ok=False, why='q > S+1')
    sh = Counter((p, q) for x, p, q in Rest if (p, q) != (1, 2))
    tw = sum(1 for m in sh.values() if m % 2)
    twq = quads_reduce([k for k, m in sh.items() if m % 2])
    ab1, ab2, ab3 = Phi(A // 6) - 2, Phi(A // 10) - 2, Phi(A // 18) - 2
    sup = ab1 + ab2 + ab3
    return dict(n=n, A=A, hiA=hi - A, Lad=len(Lad), S=S, NEED=NEED, blocks=len(blocks), tw=tw,
                tw_quads=twq, supply=sup, T_plain=sup - tw - len(Lad) - 5,
                T_quads=sup - twq - len(Lad) - 5, Tg_m3=min(ab1 - 221, ab2 - 105, ab3 - 93),
                Tg_greedy=min(ab1, ab2, ab3) - 44, ok=True)


if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    st = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    for n in range(a, b + 1, st):
        try:
            print(check(n), flush=True)
        except (AssertionError, StopIteration, KeyError) as e:
            print(dict(n=n, ok=False, why=repr(e)[:100]), flush=True)
