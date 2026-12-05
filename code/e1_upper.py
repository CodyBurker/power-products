"""Upper-range check: does the per-pair E1 margin stay positive above 25000?"""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
import class_scheme as cs

def info(n):
    r = cs.analyse(n); A, alpha = r['A'], r['alpha']
    o = sorted(v for v, sev in r['singletons'] if not sev)
    e = sorted(v for v, sev in r['singletons'] if sev)
    order = []
    for v in (o, e):
        for k in range(len(v) // 2):
            order.append((v[2 * k], v[2 * k + 1] - v[2 * k]))
    order.sort()
    w = None
    for i, (_, D) in enumerate(order):
        m = 15 * ((A - alpha - D) // 210) - 12 * i
        if w is None or m < w[0]:
            w = (m, i, D)
    return w, len(order), r

if __name__ == "__main__":
    sample = list(range(27000, 34000)) + list(range(34000, 120001, 11))
    fails = []
    for n in sample:
        w, ip, r = info(n)
        if w[0] <= 0:
            fails.append((n, w, ip, r['S']))
    print("samples:", len(sample), "failures:", len(fails))
    print("last 15:", fails[-15:])
    mn = min((info(n)[0][0], n) for n in range(30000, 120001, 401))
    print("min margin sampled after 30000:", mn)
