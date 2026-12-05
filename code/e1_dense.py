"""Dense confirmation of the per-pair E1 threshold and the ratio 12i/(15*periods)."""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
import class_scheme as cs

def info(n):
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
    return w, len(order), r, A, alpha

def main():
    last_fail = None
    dense = list(range(24500, 27001)) + list(range(27000, 80001, 37))
    fails = []
    for n in dense:
        w, ip, r, A, alpha = info(n)
        if w[0] <= 0:
            fails.append((n, w))
    print("dense range", dense[0], "..", dense[-1], "failures:", len(fails))
    if fails:
        print("  last 10 failures:", fails[-10:])
    # ratio at tightest points
    print("\nratio 12i/(15*periods) at threshold region (worst pair):")
    for n in (24000, 24900, 24935, 25000, 25500, 25740, 26000, 26500, 28000, 30000, 40000, 60000):
        w, ip, r, A, alpha = info(n)
        i, D = w[1], w[2]
        p = (A - alpha - D) // 210
        print(f"  n={n} A={A} |S|={r['S']} pairs={ip} worst=(m={w[0]},i={i},D={D}) "
              f"periods={p} 15p={15*p} 12i={12*i} ratio={12*i/(15*p):.4f}")

if __name__ == "__main__":
    main()
