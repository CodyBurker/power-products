"""Measure the plain gap pairing of E (no reservation): per gap value, #pairs, #squares,
#twinless squares (odd-multiplicity shapes), their q's, and where they live."""
import sys
from collections import Counter, defaultdict
sys.path.insert(0, 'research/scratch/m3')
from m3_layout import layout

for n in map(int, sys.argv[1:]):
    L = layout(n)
    A, N, E = L['A'], L['N'], sorted(L['E'])
    pairs = defaultdict(list)
    for a, b in zip(E[0::2], E[1::2]):
        pairs[b - a].append(a)
    tot_tw = 0
    out = []
    for g in sorted(pairs):
        xs = pairs[g]
        sh = Counter()
        where = {}
        for a, b in zip(xs[0::2], xs[1::2]):
            sh[b - a] += 1
            where[b - a] = a
        tw = sorted(q for q, c in sh.items() if c % 2)
        tot_tw += len(tw)
        out.append(f"g={g}: pairs={len(xs)} sq={len(xs)//2} tw={len(tw)} sumq_tw={sum(tw)} qmax={max(sh) if sh else 0} tw_q={tw[:12]}{'...' if len(tw)>12 else ''}")
    print(f"n={n} A={A} N={N} minE={E[0]} G={L['G']} twinless={tot_tw} sqrt(2N)={(2*N)**.5:.0f}")
    for o in out:
        print("   ", o)
