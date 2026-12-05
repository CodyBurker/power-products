"""Exact check of the T0-min ratio bounds used by Lemma D (tail_check.py, proof_draft.md).

Claim.  For each parity class P of T0-mins (T0-min = 4^a 9^b 5^c 7^d; odd iff a = 0):
    (R1) for every real t >= L there is an element of P in (t, r1 t],      r1 = 1.1023,
    (R2) for every real t >= L there are two elements of P in (t, r2 t],   r2 = 1.2003,
with L = 10^5.  Consequently consecutive same-parity T0-mins >= L have ratio <= r1, and after
deleting any one element the gaps have ratio <= r2.

Proof.  P is closed under multiplication by m = 9 (odd) and m = 4 (even; the even class is
4 * {all T0-min shapes}, closed under x4 as well).  If (R) holds for every t in [L, mL), then for
t >= mL apply it to t / m (by induction on floor(log_m(t / L))) and multiply by m.  For
t in [L, mL) it is a finite check: with p_1 < p_2 < ... the elements of P, (R1) for all t in
[p_i, p_{i+1}) is p_{i+1} <= r1 p_i, and the t in [L, p_j) with p_{j-1} < L <= p_j need
p_j <= r1 L (the worst t is the left end of each interval since t -> r1 t increases).
(R2) likewise with p_{i+2} <= r2 p_i and p_{j+1} <= r2 L.  All comparisons in exact integers.
Usage: python3 research/scratch/t0_ratio_check.py
"""
from fractions import Fraction

L = 10 ** 5
R1, R2 = Fraction(11023, 10000), Fraction(12003, 10000)


def elements(odd, hi):
    out = []
    a_rng = [0] if odd else range(1, 40)
    for a in a_rng:
        x4 = 4 ** a
        if x4 > hi:
            break
        b9 = x4
        while b9 <= hi:
            c5 = b9
            while c5 <= hi:
                d7 = c5
                while d7 <= hi:
                    out.append(d7)
                    d7 *= 7
                c5 *= 5
            b9 *= 9
    return sorted(set(out))


def check(odd):
    m = 9 if odd else 4
    P = elements(odd, 2 * m * L)
    # positions: j = first index with P[j] >= L; check every t in [L, mL)
    j = next(i for i, p in enumerate(P) if p >= L)
    worst1, worst2 = Fraction(0), Fraction(0)
    # t in [L, P[j]) (if P[j] > L), also covers t = L
    starts = [Fraction(L)] + [Fraction(p) for p in P[j:] if p < m * L]
    for t in starts:
        above = [p for p in P if p > t][:2]
        worst1 = max(worst1, above[0] / t)
        worst2 = max(worst2, above[1] / t)
    return worst1, worst2


if __name__ == '__main__':
    ok = True
    for odd in (True, False):
        w1, w2 = check(odd)
        good = w1 <= R1 and w2 <= R2
        ok &= good
        print(f"{'odd ' if odd else 'even'}: sup ratio next {float(w1):.5f} (<= 1.1023: {w1 <= R1}), "
              f"two-step {float(w2):.5f} (<= 1.2003: {w2 <= R2})")
    print("T0 RATIO CLAIM PROVEN (for all t >= 1e5)" if ok else "T0 RATIO CLAIM FAILS")
