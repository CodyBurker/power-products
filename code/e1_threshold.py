"""Threshold for the E1 inequality, with i = number of SINGLETON PAIRS
regardless of parity (the brief's 'singleton pairs (by parity)'), and also the
even-only reading.  Conservative check uses the largest actual difference.

  needed:  15*floor((A - alpha - D)/210) > 12*i   for every pair.
"""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
import class_scheme as cs

def data(n):
    r = cs.analyse(n)
    A, alpha = r['A'], r['alpha']
    o = sorted(v for v, sev in r['singletons'] if not sev)
    e = sorted(v for v, sev in r['singletons'] if sev)
    def pairs_of(v):
        return [(v[2 * k + 1] - v[2 * k]) for k in range(len(v) // 2)]
    Do = pairs_of(o)
    De = pairs_of(e)
    i_all = len(Do) + len(De)
    i_even = len(De)
    Dall = Do + De
    Dmax = max(Dall) if Dall else 0
    Dmax_even = max(De) if De else 0
    m_all = 15 * ((A - alpha - Dmax) // 210) - 12 * i_all
    m_all_D2 = 15 * ((A - alpha - 2) // 210) - 12 * i_all
    m_even = 15 * ((A - alpha - Dmax_even) // 210) - 12 * i_even
    # per-pair exact margins (ordering by position: all pairs sorted by first element)
    order = []
    for v in (o, e):
        for k in range(len(v) // 2):
            order.append((v[2 * k], v[2 * k + 1] - v[2 * k]))
    order.sort()
    worst = None
    for i, (_, D) in enumerate(order):
        m = 15 * ((A - alpha - D) // 210) - 12 * i
        if worst is None or m < worst[0]:
            worst = (m, i, D)
    return dict(n=n, A=A, alpha=alpha, S=r['S'], i_all=i_all, i_even=i_even,
                Dmax=Dmax, Dmax_even=Dmax_even, m_all=m_all, m_all_D2=m_all_D2,
                m_even=m_even, worst=worst, ratio_all=12 * i_all / max(1, 15 * ((A - alpha - Dmax) // 210)),
                ratio_all_D2=12 * i_all / max(1, 15 * ((A - alpha - 2) // 210)),
                ratio_even=12 * i_even / max(1, 15 * ((A - alpha - Dmax_even) // 210)))

def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "scan"
    if mode == "scan":
        lo, hi, st = 8000, 80000, 53
        rows = []
        for n in range(lo, hi + 1, st):
            rows.append(data(n))
        for key in ('m_all', 'm_all_D2', 'm_even'):
            fails = [r for r in rows if r[key] <= 0]
            firstok = next((r['n'] for r in rows if r[key] > 0 and all(x[key] > 0 for x in rows if x['n'] >= r['n'])), None)
            print(f"{key}: failures={len(fails)}, last failure n={fails[-1]['n'] if fails else None}, "
                  f"first n after which all ok = {firstok}")
        # tightest ratio
        byratio = sorted(rows, key=lambda r: -r['ratio_all_D2'])
        print("\nlargest 12i/(15*periods), i all singletons, D=2:")
        for r in byratio[:6]:
            print(f"  n={r['n']} A={r['A']} |S|={r['S']} i={r['i_all']} Dmax={r['Dmax']} "
                  f"ratio_D2={r['ratio_all_D2']:.4f} ratio_Dmax={r['ratio_all']:.4f} m={r['m_all']}")
        print("\nsome margins:")
        for n in (15000, 20000, 23761, 24933, 25740, 30000, 40000, 60000):
            r = data(n)
            print(f"  n={n} |S|={r['S']} i_all={r['i_all']} i_even={r['i_even']} Dmax={r['Dmax']} "
                  f"m_all={r['m_all']} m_allD2={r['m_all_D2']} m_even={r['m_even']} "
                  f"worst_pair={r['worst']} ratioD2={r['ratio_all_D2']:.3f}")

if __name__ == "__main__":
    main()
