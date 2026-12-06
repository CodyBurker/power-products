"""M4 stage-1 numeric cross-checks for the Lean statements (research/m4/lean/notes.md).

T1 (quad capacity form used in Lean):  sum_g K_g(s) + 160 + nsqbar(NEED) <= gc(A) - 4
T2 (weak-Sidon remainder, crude form):  sum_g Sid'_g(s) + 23 + nsqbar(NEED) + 6 <= Phi6+Phi10+Phi18
   Sid'_g(s) = max{k : k(2g+2) + sum_{i<k} ceil(i(i+1)/4) <= s}
with s = tspan(A) = A + 101 - ceil(A/6), NEED <= hi - ceil(A/6), hi <= 8 gc(A) - 8.
Usage: check_t4.py a0 a1
"""
import sys
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'levers'))
from common import gc, span, Kex, nsqbar, Phi, cdiv, hi_range  # noqa: E402


def f(k):
    return sum(-(-(i * (i + 1)) // 4) for i in range(k))


def sidc(g, s):
    k = 0
    while (k + 1) * (2 * g + 2) + f(k + 1) <= s:
        k += 1
    return k


def run(a0, a1, step=1):
    worst1 = worst2 = None
    for A in range(a0, a1 + 1, step):
        s = span(A)
        hlo, hhi = hi_range(A)
        NEED = hhi - cdiv(A, 6)
        nb = nsqbar(NEED)
        K = sum(Kex(g, s) for g in range(1, 11))
        S = sum(sidc(g, s) for g in range(1, 11))
        m1 = gc(A) - 4 - (K + 160 + nb)
        m2 = Phi(A // 6) + Phi(A // 10) + Phi(A // 18) - (S + 29 + nb)
        if worst1 is None or m1 < worst1[0]:
            worst1 = (m1, A, K)
        if worst2 is None or m2 < worst2[0]:
            worst2 = (m2, A, S)
    print('T1 worst (margin, A, sumK)', worst1, ' T2 worst (margin, A, sumSid)', worst2)


if __name__ == '__main__':
    run(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1)
