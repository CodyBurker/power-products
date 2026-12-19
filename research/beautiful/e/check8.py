import json
from sympy import factorint
n=8; N=16
def bal(s):
    from collections import Counter
    c=Counter()
    for a,b,sg in s:
        for p,v in factorint(a).items(): c[p]+=sg*b*v
    return all(v==0 for v in c.values())
sols=[json.loads(l) for l in open('data_sols_n8.jsonl')]
print(len(sols), all(bal(s) for s in sols))
Bsets=set(tuple(sorted(a for a,b,s in x)) for x in sols)
print(len(Bsets))
# distinct canonical
def canon(sol):
    s1 = sorted((a, b, (1 if a == 1 else s)) for a, b, s in sol)
    s2 = sorted((a, b, (1 if a == 1 else -s)) for a, b, s in sol)
    return tuple(map(tuple,min(s1, s2)))
print('distinct', len({canon(s) for s in sols}))
