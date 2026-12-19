"""Structure statistics of exhaustive small-n solutions (Agent E)."""
import sys, json
from collections import Counter
def odd(x):
    while x % 2 == 0: x //= 2
    return x
def canon(sol):
    # normalise sides: base-1 pairs side +1; flip so that the multiset is canonical
    s1 = sorted((a, b, (1 if a == 1 else s)) for a, b, s in sol)
    s2 = sorted((a, b, (1 if a == 1 else -s)) for a, b, s in sol)
    return tuple(min(s1, s2))
for n in map(int, sys.argv[1:]):
    N = 2 * n
    sols = {canon(json.loads(l)) for l in open(f'data_sols_n{n}.jsonl')}
    print(f'== n={n}: {len(sols)} distinct solutions (sides unordered)')
    basefreq = Counter(); binary = 0; homog = 0; one_base = 0; one_exp = 0
    nb = Counter()
    for s in sols:
        B = [a for a, b, _ in s]
        for a in B: basefreq[a] += 1
        if all(odd(a) <= N / 4 for a in B if a != 1): binary += 1
        if sum(b * sg for a, b, sg in s if a != 1) == 0: homog += 1
        if 1 in B: one_base += 1
        else: one_exp += 1
    print(' base frequency:', {x: basefreq[x] for x in range(1, N + 1)})
    print(' never a base:', [x for x in range(1, N + 1) if basefreq[x] == 0])
    print(' always a base:', [x for x in range(1, N + 1) if basefreq[x] == len(sols)])
    print(f' all bases (except 1) with odd part <= N/4 (binary-type): {binary}')
    print(f' homogeneous (sum of signed exponents of non-1 bases = 0): {homog}')
    print(f' 1 is a base: {one_base}; 1 is an exponent: {one_exp}')
