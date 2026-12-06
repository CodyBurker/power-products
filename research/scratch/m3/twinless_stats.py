"""Measured twinless squares (shapes of odd multiplicity) per gap value versus the provable bound
K_g(span) of bounds_m3 (span = Atop - ceil(A/6) + 1), on given n.
Usage: python3 research/scratch/m3/twinless_stats.py n1 n2 ..."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from construct_m3 import construct
from bounds_m3 import K, C_EXTRA

for n in map(int, sys.argv[1:]):
    st = {}
    construct(n, st)
    A, Atop = st['A'], st['Atop']
    span = Atop - (A + 5) // 6 + 1
    Kr = [K(g, span) for g in range(1, 11)]
    Kc = [K(g, span, False) for g in range(1, 11)]
    tw = st['twinless_by_gap']
    print(f"n={n} A={A} span={span} twinless={st['twinless']} (by tag {st['twinless_by_tag']}) "
          f"bound refined={sum(Kr) + C_EXTRA} crude={sum(Kc) + C_EXTRA}  ratio={(sum(Kr) + C_EXTRA) / st['twinless']:.1f}")
    for g in range(1, 11):
        print(f"   g={g:2d} measured={tw.get(g, 0):4d} maxq={st['tw_gap_maxq'].get(g, 0):6d} "
              f"sumq={st['tw_gap_sumq'].get(g, 0):7d} ({st['tw_gap_sumq'].get(g, 0) / span:.3f} span)  K_refined={Kr[g - 1]:4d} K_crude={Kc[g - 1]:4d}")
