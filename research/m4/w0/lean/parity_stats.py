"""Statistics for the W0 gap-group parity fix (`construct_nt.pair_E`), item 2 of H2.

For each n: E from the M3 `layout`, consecutive pairing of sorted E, the set `odd` of gap values
with an odd number of pairs, and what `pair_E` needs (stage 1 single windows / stage 2 / retry).
Also tests simple *uniform* rules (see notes.md §2):
  R1: every odd gap g has a 2-window or 3-window move whose toggle is exactly {g, g'} for another
      odd g' (pairwise cancellation).
Usage: python parity_stats.py n0 n1 step
"""
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, '../../structure')))
import construct_nt as nt  # noqa: E402  (chdir to repo root)
from construct_nt import layout, matchings  # noqa: E402


def stats(n, maxgap=30):
    Lay = layout(n)
    E = sorted(Lay['E'])
    pairs = list(zip(E[0::2], E[1::2]))
    cnt = Counter(b - a for a, b in pairs)
    odd = sorted(g for g, c in cnt.items() if c % 2)
    gaps = [E[i + 1] - E[i] for i in range(len(E) - 1)]
    # all single-window toggles
    togs = Counter()
    for w in (2, 3):
        for i in range(len(pairs) - w + 1):
            old = Counter(b - a for a, b in pairs[i:i + w])
            xs = sorted(z for pr in pairs[i:i + w] for z in pr)
            for m in matchings(xs):
                new = Counter(b - a for a, b in m)
                if max(new) > maxgap:
                    continue
                tog = frozenset(g for g in set(old) | set(new) if (old[g] + new[g]) % 2)
                if len(tog) == 2:
                    togs[tog] += 1
    oddset = set(odd)
    pairable = {g: sorted(h for h in oddset if h != g and togs[frozenset((g, h))]) for g in odd}
    try:
        _, fixes = nt.pair_E(E)
        ok = True
    except Exception as ex:  # noqa: BLE001
        fixes, ok = str(ex), False
    return dict(n=n, A=Lay['A'], lenE=len(E), maxgap=max(gaps), odd=odd, fixes=fixes, ok=ok,
                pairable=pairable, ntog2=len(togs))


if __name__ == '__main__':
    n0, n1, st = (int(x) for x in sys.argv[1:4])
    for n in range(n0, n1 + 1, st):
        try:
            s = stats(n)
        except Exception as ex:  # noqa: BLE001
            print(n, 'layout failed', type(ex).__name__)
            continue
        print(s['n'], s['A'], s['lenE'], 'maxgap', s['maxgap'], 'odd', s['odd'], 'fixes',
              s['fixes'], 'ok', s['ok'], 'distinct 2-toggles', s['ntog2'],
              'pairable', {g: len(v) for g, v in s['pairable'].items()}, flush=True)
