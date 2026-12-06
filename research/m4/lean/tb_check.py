"""TB(A) for W1's TwinCount with the quad twin count: TB A = c + sum_g Sid'_g(tspan A), and the
room left for LB in W1's (T): 35(TB + LB + 11) + 159 <= 8(A/6 + A/10 + A/18)."""


def sidF(k):
    return sum((i * (i + 1) + 3) // 4 for i in range(k))


def sid(g, s):
    k = 0
    while (k + 1) * (2 * g + 2) + sidF(k + 1) <= s:
        k += 1
    return k


def span(A):
    return A + 101 - (A + 5) // 6


def t1_low(A):
    """(T1)-type premise for the quad count at A: gadgets >= sum K + 18 + 91 + 1 + nsqBar + 50."""
    import os
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..',
                                    'scratch', 'm3', 'lean', 'lt'))
    from twin_grid import K_exact, gcF
    K = [K_exact(g, span(A)) for g in range(1, 11)]
    return sum(K), gcF(A)


if __name__ == '__main__':
    for A in [10010, 11000, 12000, 12810, 16000]:
        sK, G = t1_low(A)
        print('T1', A, 'sumK', sK, 'gcF', G, 'margin (nsqBar 60)',
              G - 4 - (sK + 18 + 91 + 1 + 60 + 50))
    c = 20
    for A in [10010, 11000, 12000, 12810, 14000, 16000, 20000, 30000, 50000, 100000]:
        S = [sid(g, span(A)) for g in range(1, 11)]
        rhs = 8 * (A // 6 + A // 10 + A // 18)
        TB = c + sum(S)
        print(A, S, sum(S), 'TB', TB, 'max LB', (rhs - 159) // 35 - TB - 11)
