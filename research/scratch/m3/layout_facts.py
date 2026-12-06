"""Check the layout facts assumed by the 'sharp' model of bounds_m3.py on a range of n:
(hi - A)/A, hi/A, Atop - A, A/n, min E vs A/6, max consecutive gap of E.
Usage: python3 research/scratch/m3/layout_facts.py a b step"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from m3_layout import layout
a, b, step = map(int, sys.argv[1:4])
agg = dict(min_room=9, max_hi=0, max_dtop=0, min_An=9, max_An=0, max_gap=0, min_minE6=9)
for n in range(a, b + 1, step):
    L = layout(n)
    A, hi, At, E = L['A'], L['hi'], L['Atop'], sorted(L['E'])
    gap = max(y - x for x, y in zip(E, E[1:]))
    r = dict(room=(hi - A) / A, hi=hi / A, dtop=At - A, An=A / n, gap=gap, minE6=6 * E[0] / A)
    agg['min_room'] = min(agg['min_room'], r['room']); agg['max_hi'] = max(agg['max_hi'], r['hi'])
    agg['max_dtop'] = max(agg['max_dtop'], r['dtop']); agg['min_An'] = min(agg['min_An'], r['An'])
    agg['max_An'] = max(agg['max_An'], r['An']); agg['max_gap'] = max(agg['max_gap'], gap)
    agg['min_minE6'] = min(agg['min_minE6'], r['minE6'])
    print(n, {k: round(v, 4) for k, v in r.items()}, flush=True)
print('AGG', a, b, step, {k: round(v, 4) for k, v in agg.items()})
