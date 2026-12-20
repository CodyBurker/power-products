"""B6: what is left when every family is balanced in pairs?
Inventory of build_pf (mode pairs).  Balanced identically and left out: paired fives, paired sixes,
coins and V-coins (zero order), slide triples two by two (all have torque Delta), fold triples two by
two in the order (-b, v, s) (all have torque C = v + 2s).  The LONE set U: the last fold / slide triple
if their number is odd, the old five / six (F, H odd), the 1-triple, the irregular quads (two dominoes
not adjacent) and the window quad.  Prints statistics of U and of the least |sum of +-D over U|."""
import sys
from itertools import product
from collections import Counter
from build import Fail, torque
from build_pf import build

lo, hi = int(sys.argv[1]), int(sys.argv[2])
MODE = sys.argv[3] if len(sys.argv) > 3 else 'pairs'
sizes, kinds, perfect, ratios, bankfail, sliderfail, worst = Counter(), Counter(), [], [], [], [], (0, None)
for n in range(lo, hi + 1):
    try:
        lhs, rhs, info = build(n, MODE)
    except Fail:
        continue
    N = 2 * n
    U, fold, slide = [], [], []
    for it in info['items']:
        t = it['tile']
        if it.get('paired') or it['kind'] == 'coin':
            continue
        if it['kind'] == 'triple':
            es = sorted(e for e, _ in t)
            if es[0] == 1:
                U.append(('one', abs(torque(t))))
            elif es[1] % 2 == 0:                      # fold: s odd, v even, b odd ; v is the middle value? no: classify by parity
                pass
            ev = [e for e in es if e % 2 == 0][0]
            od = [e for e in es if e % 2]
            if es[0] == 1:
                continue
            if ev == max(es):
                slide.append(max(od) - min(od))        # Delta = b' - s'
            else:
                fold.append(ev + 2 * min(od))          # C = v + 2 s
        elif it['kind'] == 'quad':
            d = abs(torque(t))
            if d:
                U.append(('quad', d))
        else:
            U.append((it['kind'], abs(torque(t))))
    assert len(set(fold)) <= 1 and len(set(slide)) <= 1, (n, fold, slide)
    if len(fold) % 2:
        U.append(('fold', fold[0]))
    if len(slide) % 2:
        U.append(('slide', slide[0]))
    sizes[len(U)] += 1
    kinds[tuple(sorted(k for k, _ in U))] += 1
    ds = [d for _, d in U]
    best = min(abs(sum(s * d for s, d in zip(sg, ds))) for sg in product((1, -1), repeat=len(ds))) if ds else 0
    if not ds:
        perfect.append(n)
    ratios.append(best / N)
    if best / N > worst[0]:
        worst = (best / N, n)
    if best > 10 * info['bank'] or best % 2:
        bankfail.append(n)
    k = len(fold) - len(fold) % 2
    if best > 6 * (k - 1) + 10:
        sliderfail.append(n)
print(f"range {lo}..{hi}: {sum(sizes.values())} n built")
print("size of the lone set U:", sorted(sizes.items()))
print("perfect n (U empty):", len(perfect), perfect[:25])
print("most frequent compositions:", kinds.most_common(8))
ratios.sort()
print("least |signed sum over U| / N: median %.3f, 90%% %.3f, max %.3f at n = %d" % (ratios[len(ratios) // 2], ratios[9 * len(ratios) // 10], worst[0], worst[1]))
print("n where the least sum is odd or exceeds 10 x bank:", len(bankfail), "last", bankfail[-1] if bankfail else None)
print("n where the least sum exceeds one fold slider (6(k-1)+10):", len(sliderfail), "last", sliderfail[-1] if sliderfail else None)
