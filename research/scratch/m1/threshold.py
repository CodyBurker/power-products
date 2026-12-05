"""Threshold A0 for the conditions of research/asymptotic_proof.md §5, with the exponent-box
bound for Psi and the Phi bounds 35*Phi(x) >= 8x - 61 (any real x), 35*Phi(x) <= 8x + 53.

Audit fixes (research/scratch/m1/AUDIT.md): (I2) with 52*h0 (b-range narrowed), (S1) with the
window cut at A (D - 106), c_(d5,e1), c_(d7,e1) >= Phi - 2, K from an UPPER bound on N
(N <= 2A + 26, since 4G = |B0| <= A), (R) squares counted in Q_W, and every A is covered:
interval [L, 1.01 L] is checked with supplies (monotone increasing lower bounds) at L and
demands (Psi, K, row-square count) at 1.01 L."""
from math import ceil


def flog(x, b):
    k = 0
    while b ** (k + 1) <= x:
        k += 1
    return k


def psi_box(A):
    return (flog(A, 2) + 1) * (flog(A, 3) + 1) * (flog(A, 5) + 1) * (flog(A, 7) + 1)


def phi_lo(x):
    return (8 * x - 61) / 35


def phi_hi(x):
    return (8 * x + 53) / 35


def ok(L, refined=False, H=None, crudeN=True):
    """All conditions for every A in [L, H] (H = 1.01 L by default)."""
    if H is None:
        H = 1.01 * L
    I = 0.0474 * L - 3900          # |I| >= N - A - 110 >= 1.04746 A - 3745 - A - 110
    ps = psi_box(H)
    s0 = (2 * psi_box(H / 2) + ps + 102) if refined else 95 * (ps + 3) + 99
    O = s0 + 1
    h0 = 3 * 48 + 2 * (s0 + O + 1)
    Nhi = 2 * H + 26 if crudeN else 1.0484 * H + 13 * ps + 26
    K = ceil(Nhi / 210) + 2
    c = [phi_lo(L / 6) - 1, phi_lo(L / 10) - 2, phi_lo(L / 18) - 2]
    rows_hi = (phi_hi(H) - phi_lo(H / 6) + 2) / 4
    r210 = (phi_lo(L) - phi_hi(L / 6) - 50 - 3 * O) / 4 - O - 3
    QW = rows_hi + 3 * h0 + 50 + 5 * ps + 661 + (24 * (ps + 3) if refined else 0)
    conds = {
        'S1': 8 / 35 * (I // 8 - 106) - 4 > s0,
        'I1': 0.75 * I - 6 - I / 8 > 26 * h0 and 0.75 * I - 6 - 210 * (O + 1) > 26 * h0,
        'I2': 210 * (O + 2) + 52 * h0 + 124 <= 0.75 * I,
        'Z1': phi_lo(L / 32) - 1 >= 2,
        'Z2': c[1] >= 222 + K and c[2] >= 222 + K and c[0] >= 222 + 2 * K,
        'Z3': QW + 4 <= sum(c),
        '210': r210 >= 4 * K,
        'blocks': I / 16 - 1 >= 661 + 50 + 47,
    }
    return all(conds.values()), conds


if __name__ == '__main__':
    for refined in (False, True):
        for crudeN in (True, False):
            A = 10 ** 6
            while not ok(A, refined, crudeN=crudeN)[0]:
                A = int(A * 1.01) + 1
            bad = [k for k in range(4000) if not ok(A * 1.01 ** k, refined, crudeN=crudeN)[0]]
            print('refined' if refined else 'simple ', 'N<=2A+26' if crudeN else 'N<=1.0484A+..',
                  'A0 ~ %.3g' % A, 'failing intervals above:', bad[:3])
