"""Run-parity lemma search (W0 item 2, H2): perfect matchings of a run of consecutive integers
[0, m) into pairs with gaps <= D whose gap-count parity vector, restricted to gaps >= 2, is a
prescribed set v.  (Gap 1 parity is fixed automatically by the global count, see notes.md.)

Computes, for every v subset of {2..Dv}, the least m (even) for which such a matching exists, using
gaps <= D.  Prints the worst case over v and, per g, the least m for v = {g}.
Usage: python run_units.py D Dv [mmax]
"""
import sys

D = int(sys.argv[1])
Dv = int(sys.argv[2])
MMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 80
# parity bit for gap g >= 2 is 1 << (g - 2); gaps > Dv are tracked too (must end even)
NB = D - 1
best = {}
states = {(0, 0)}
full = (1 << NB) - 1
for x in range(MMAX + 1):
    for mask, par in states:
        if mask == 0 and x % 2 == 0:
            if par >> (Dv - 1) == 0 and par not in best:  # no odd gap > Dv
                best[par] = x
    new = set()
    for mask, par in states:
        if mask & 1:
            new.add((mask >> 1, par))
            continue
        for g in range(1, D + 1):
            if not (mask >> g) & 1:
                p2 = par ^ (1 << (g - 2)) if g >= 2 else par
                new.add(((mask | (1 << g)) >> 1, p2))
    states = new
nv = 1 << (Dv - 1)
missing = [v for v in range(nv) if v not in best]
print(f"D={D} Dv={Dv} mmax={MMAX}: realised {len(best)}/{nv} parity vectors; missing {len(missing)}")
if best:
    worst = max(best[v] for v in range(nv) if v in best)
    print("worst m over realised v:", worst)
for g in range(2, Dv + 1):
    print(f"  v={{{g}}}: m = {best.get(1 << (g - 2))}")
# additive check: is best[v] <= sum of singleton units?
viol = 0
for v in best:
    s = sum(best.get(1 << (g - 2), 10 ** 9) for g in range(2, Dv + 1) if (v >> (g - 2)) & 1)
    if best[v] > s:
        viol += 1
print("vectors where the joint run is longer than the sum of units:", viol)
