"""Explore class structure of E (untrusted discovery aid)."""
import os
import sys
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../structure'))
import construct_nt as nt  # noqa: E402


def sv(x):
    s = 1
    for p in (2, 3, 5, 7):
        while x % p == 0:
            x //= p
            s *= p
    return s


if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        L = nt.layout(n)
        A, hi, E = L['A'], L['hi'], L['E']
        cls = defaultdict(list)
        for x in E:
            if x <= A:
                cls[sv(x)].append(x)
        top = [x for x in E if x > A]
        print(f"n={n} A={A} hi={hi} |E|={len(E)} top={len(top)} classes={len(cls)} Atop={L['Atop']}")
        lens = sorted(((len(v), s) for s, v in cls.items()), reverse=True)
        print('  biggest:', lens[:25])
        for T in (1, 2, 4, 8, 24, 48, 96):
            print(f'  classes with len<{T}: {sum(1 for l, s in lens if l < T)}, '
                  f'elements {sum(l for l, s in lens if l < T)}')
