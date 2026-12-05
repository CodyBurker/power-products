"""Fine scan around the crossing; exact threshold and tightness of the argument.

Readings compared:
  all : i = #singleton pairs (all parities), per-pair D in position order
  allDmax : same i, but D = largest difference (conservative)
  even : i = #even-singleton pairs, per-pair D
"""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
import class_scheme as cs

def info(n):
    r = cs.analyse(n)
    A, alpha = r['A'], r['alpha']
    o = sorted(v for v, sev in r['singletons'] if not sev)
    e = sorted(v for v, sev in r['singletons'] if sev)
    def pairs(v):
        return [(v[2*k+1]-v[2*k]) for k in range(len(v)//2)]
    Do, De = pairs(o), pairs(e)
    # position order: merge by first element
    order = []
    for v in (o, e):
        for k in range(len(v)//2):
            order.append((v[2*k], v[2*k+1]-v[2*k]))
    order.sort()
    Dall = Do + De
    Dmax = max(Dall) if Dall else 0
    i_all = len(Dall)
    i_even = len(De)
    Dmax_even = max(De) if De else 0
    def perpair(Ds):
        w = None
        for i, D in enumerate(Ds):
            m = 15 * ((A - alpha - D) // 210) - 12 * i
            if w is None or m < w[0]:
                w = (m, i, D)
        return w
    allD = [D for _, D in order]
    return dict(n=n, A=A, alpha=alpha, S=r['S'], i_all=i_all, i_even=i_even,
                Dmax=Dmax, Dmax_even=Dmax_even,
                all_pp=perpair(allD),
                all_max=15*((A-alpha-Dmax)//210) - 12*i_all,
                even_pp=perpair(De),
                ratio_all=12*i_all/max(1,15*((A-alpha-Dmax)//210)),
                ratio_D2=12*i_all/max(1,15*((A-alpha-2)//210)))

def main():
    rows = [info(n) for n in range(23500, 27001)]
    for key, name in (('all_pp', 'all pairs, per-pair D, position order'),
                      ('all_max', 'all pairs, D=Dmax'),
                      ('even_pp', 'even pairs, per-pair D')):
        if key == 'all_max':
            vals = [(r['all_max'], r['n']) for r in rows]
        else:
            vals = [(r[key][0], r['n']) for r in rows]
        fails = [n for m, n in vals if m <= 0]
        print(f"{name}: last failure n={max(fails) if fails else None}; "
              f"first n with all n'>=n ok (dense)="
              f"{next((n for m,n in vals if all(mm>0 for mm,nn in vals if nn>=n)), None)}")
    print()
    for n in (25000, 25500, 25700, 25702, 25740, 25800, 26000, 26500):
        r = info(n)
        print(f"n={n} A={r['A']} |S|={r['S']} i_all={r['i_all']} i_even={r['i_even']} "
              f"Dmax={r['Dmax']} all_pp={r['all_pp']} all_max={r['all_max']} "
              f"ratioDmax={r['ratio_all']:.4f} ratioD2={r['ratio_D2']:.4f}")
    # tightest ratio among n >= threshold
    ok = [r for r in rows if r['all_max'] > 0]
    if ok:
        r = max(ok, key=lambda x: x['ratio_all'])
        print("\ntightest surviving point: n=%d 12i/(15p)=%.4f i=%d Dmax=%d margin=%d"
              % (r['n'], r['ratio_all'], r['i_all'], r['Dmax'], r['all_max']))

if __name__ == "__main__":
    main()
