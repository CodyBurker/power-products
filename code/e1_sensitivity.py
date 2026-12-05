"""Sensitivity: threshold n for  15*floor((A-alpha-Dmax)/210) > c*i
with i = #singleton pairs (all parities) and D = largest actual difference.
c=12 is the lemma's crude factor 6*2; smaller c = sharper true kill counts."""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
import class_scheme as cs

def row(n):
    r = cs.analyse(n)
    A, alpha = r['A'], r['alpha']
    o = sorted(v for v, sev in r['singletons'] if not sev)
    e = sorted(v for v, sev in r['singletons'] if sev)
    def gaps(v):
        return [v[2*k+1]-v[2*k] for k in range(len(v)//2)]
    Dal = gaps(o) + gaps(e)
    i_all = len(Dal)
    Dmax = max(Dal) if Dal else 0
    periods = (A - alpha - Dmax) // 210
    return A, periods, i_all, Dmax

def main():
    cs_list = [12, 8, 6, 4]
    lastfail = {c: None for c in cs_list}
    for n in range(8000, 45001, 29):
        A, p, i, D = row(n)
        for c in cs_list:
            if 15 * p <= c * i:
                lastfail[c] = n
    print("last n (step 29 grid) with 15*periods <= c*i, i=all singleton pairs, D=Dmax:")
    for c in cs_list:
        print(f"  c={c:2d}: {lastfail[c]}")

if __name__ == "__main__":
    main()
