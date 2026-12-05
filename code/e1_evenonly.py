"""Threshold for the even-only reading (only even singletons get partner pairs)."""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
import class_scheme as cs

def worst(n):
    r = cs.analyse(n); A, alpha = r['A'], r['alpha']
    e = sorted(v for v, sev in r['singletons'] if sev)
    order = [(e[2 * k], e[2 * k + 1] - e[2 * k]) for k in range(len(e) // 2)]
    order.sort()
    w = None
    for i, (_, D) in enumerate(order):
        m = 15 * ((A - alpha - D) // 210) - 12 * i
        if w is None or m < w[0]:
            w = (m, i, D)
    return w, len(order), r['S']

if __name__ == "__main__":
    last = None
    sample = list(range(10500, 14000)) + list(range(14000, 40001, 7))
    for n in sample:
        w, ip, S = worst(n)
        if w[0] <= 0:
            last = (n, w, ip, S)
    print("samples:", len(sample), "last failure:", last)
    for n in (11013, 12000, 15000, 20000, 25740):
        print(n, worst(n))
