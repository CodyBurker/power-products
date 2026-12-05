"""Threshold A0 for the conditions of research/asymptotic_proof.md §5 (no refinement R),
with the exponent-box bound for Psi and the exact Phi bounds |35 Phi(x) - 8x| <= 53."""
from math import ceil


def flog(x, b):
    k = 0
    while b ** (k + 1) <= x:
        k += 1
    return k


def psi_box(A):
    return (flog(A, 2) + 1) * (flog(A, 3) + 1) * (flog(A, 5) + 1) * (flog(A, 7) + 1)


def phi_lo(x):
    return (8 * x - 53) / 35


def phi_hi(x):
    return (8 * x + 53) / 35


def ok(A, refined=False):
    N = 1.0474 * A - 1844 * 2   # 8G >= ... (B4), N >= 8G
    I = N - A - 110
    ps = psi_box(A)
    s0 = (3 * ps + 400) if refined else 95 * (ps + 3) + 99
    O = s0 + 1
    h0 = 3 * 48 + 2 * (s0 + O + 1)
    D = max(I // 8, 210 * (O + 1))
    K = ceil(N / 210) + 2
    c = [phi_lo(A / 6) - 1, phi_lo(A / 10) - 1, phi_lo(A / 18) - 1]
    rows_hi = (phi_hi(A) - phi_lo(A / 6) + 2) / 4
    r210 = (phi_lo(A) - phi_hi(A / 6) - 50 - 3 * O) / 4 - O - 3
    QW = rows_hi + 3 * h0 + 50 + 5 * ps + 661 + (s0 if refined else 0)
    conds = {
        'S1': 8 / 35 * (I // 8 - 7) - 4 > s0,
        'I1': 0.75 * I - 6 - D > 26 * h0,
        'I2': 210 * (O + 2) + 66 * h0 + 124 <= 0.75 * I,
        'Z2': c[1] >= 222 + K and c[2] >= 222 + K and c[0] >= 222 + 2 * K,
        'Z3': QW + 4 <= sum(c),
        '210': r210 >= 4 * K,
        'blocks': I / 16 - 1 >= 712,
    }
    return all(conds.values()), conds


if __name__ == '__main__':
    for refined in (False, True):
        A = 10 ** 6
        while not ok(A, refined)[0]:
            A = int(A * 1.05)
        # monotone from here? check a long geometric range above
        bad = [B for B in (int(A * 1.01 ** k) for k in range(4000)) if not ok(B, refined)[0]]
        print('refined' if refined else 'simple', 'A0 ~ %.3g' % A, 'later failures:', bad[:3],
              ok(A, refined)[1])
