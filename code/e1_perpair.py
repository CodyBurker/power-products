"""Per-pair exact E1 check and threshold, all singleton pairs by parity."""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
import class_scheme as cs

def worst_margin(n):
    r = cs.analyse(n)
    A, alpha = r['A'], r['alpha']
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

def main():
    lo, hi, st = 12000, 36000, 13
    vals = []
    for n in range(lo, hi + 1, st):
        w, ip, r = worst_margin(n)
        vals.append((n, w[0], w[1], w[2], ip, r['S'], r['A']))
    fails = [v for v in vals if v[1] <= 0]
    print("per-pair worst-margin failures:", len(fails), " last:", fails[-1] if fails else None)
    # first n after which every sampled value is ok
    firstok = None
    for idx in range(len(vals)):
        if all(v[1] > 0 for v in vals[idx:]):
            firstok = vals[idx][0]
            break
    print("first sampled n with all later ok:", firstok)
    lo2 = max(lo, (firstok or lo) - 2 * st)
    print("refining over", lo2, "..", (firstok or hi) + st, "step 1")
    prev = None
    for n in range(lo2, (firstok or hi) + st + 1):
        w, ip, r = worst_margin(n)
        if w[0] > 0 and prev is None:
            prev = (n, w, ip)
            print("  first ok:", n, "worst", w, "pairs", ip, "|S|", r['S'], "A", r['A'])
            break
    # monotonicity: last failure above 30000?
    high = [n for n in range(30000, 60001, 71) if worst_margin(n)[0][0] <= 0]
    print("failures sampled in [30000,60000]:", high[:5], "count", len(high))
    print("\nsummary sample:")
    for n in (20000, 22000, 24000, 25740, 28000, 32000):
        w, ip, r = worst_margin(n)
        print(f"  n={n} A={r['A']} |S|={r['S']} pairs={ip} worst={w}")

if __name__ == "__main__":
    main()
