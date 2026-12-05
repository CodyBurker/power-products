"""Summary stats: |S| range and A/(2n) over the class-scheme range."""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
import class_scheme as cs

rows = []
for n in range(6000, 200001, 500):
    r = cs.analyse(n)
    rows.append((n, r['S'], r['A'] / (2 * n), r['A']))
    if n in (200000,):
        pass
print("n range:", rows[0][0], rows[-1][0])
print("|S| min/max:", min(r[1] for r in rows), max(r[1] for r in rows))
print("A/(2n) min/max: %.4f %.4f" % (min(r[2] for r in rows), max(r[2] for r in rows)))
for n in (6000, 20000, 50000, 100000, 200000):
    for r in rows:
        if r[0] == n:
            print(f"  n={n}: |S|={r[1]} A={r[3]} A/(2n)={r[2]:.4f}")
