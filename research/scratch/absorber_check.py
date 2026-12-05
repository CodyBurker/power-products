"""Finite check of the absorber step of the row scheme (research/scratch/row_scheme.py).

Model.  Rough rows r (the 48 residues mod 210 coprime to 210).  Above A/6 each row is the full
progression r + 210*l.  A row has a state sigma_r in F2: a cell at level l may be used ("is OK")
iff l = sigma_r (mod 2) (the final run of the row starts at a level of parity sigma_r and must
keep even runs below the cell).  Levels can be chosen freely up to multiples of 2 inside a window,
so only parities matter.

Odd absorber for y (odd, residue y_r, level l_y): rows ra != rb, rc = (ra + rb - y_r) mod 210
rough and different from ra, rb, with carry k = floor((ra + rb - y_r) / 210):
        sigma_ra + sigma_rb + sigma_rc = l_y + k   (mod 2).
It exists for EVERY state sigma iff the system "every option fails" is inconsistent over F2.

Even pair (e, e + D), e even: rough partner cells o1, o2 with either
  parallel:  o2 = o1 + D        (rows r1, r2 = r1 + D mod 210, r2 != r1)
  symmetric: o1 + o2 = 2e + D   (rows r1, r2 = (2e + D - r1) mod 210, r2 != r1)
each giving one equation sigma_r1 + sigma_r2 = (level relation) per choice of r1.

Locks: up to K rows may be unavailable (their run below the window is closed).  The check then
asks for inconsistency after deleting every equation that uses one of K given rows, for all
K-subsets (K = 0, 1, 2 here).
Usage: python3 research/scratch/absorber_check.py [K]
"""
import itertools
import sys
from math import gcd

R = [r for r in range(210) if gcd(r, 210) == 1]
IDX = {r: i for i, r in enumerate(R)}


def consistent(eqs):
    """eqs: list of (mask, rhs) over F2 (mask = int bitmask of variables). Gaussian elimination."""
    piv = {}
    for m, b in eqs:
        while m:
            h = m.bit_length() - 1
            if h in piv:
                pm, pb = piv[h]
                m ^= pm
                b ^= pb
            else:
                piv[h] = (m, b)
                break
        else:
            if b:
                return False
    return True


def odd_failure_system(yr, ly):
    """Equations that a state sigma must satisfy for NO odd absorber to exist."""
    eqs = []
    for ra in R:
        for rb in R:
            if rb == ra:
                continue
            t = ra + rb - yr
            rc, k = t % 210, t // 210
            if rc not in IDX or rc in (ra, rb):
                continue
            m = (1 << IDX[ra]) ^ (1 << IDX[rb]) ^ (1 << IDX[rc])
            eqs.append((m, (ly + k + 1) % 2, (ra, rb, rc)))
    return eqs


def even_failure_system(er, le, D):
    """Equations for NO partner pair of the even pair (e, e+D), e = er + 210 le."""
    eqs = []
    Dr, Dl = D % 210, D // 210
    for r1 in R:
        # parallel: o2 = o1 + D, level(o2) = l1 + Dl + floor((r1 + Dr)/210)
        r2, k = (r1 + Dr) % 210, (r1 + Dr) // 210
        if r2 in IDX and r2 != r1:
            m = (1 << IDX[r1]) ^ (1 << IDX[r2])
            eqs.append((m, (Dl + k + 1) % 2, (r1, r2)))
        # symmetric: o1 + o2 = 2e + D = S; S = Sr + 210 Sl
        S = 2 * er + Dr + 210 * (2 * le + Dl)
        Sr, Sl = S % 210, S // 210
        t = Sr - r1
        r2, k = t % 210, t // 210
        if r2 in IDX and r2 != r1:
            # l1 + l2 = Sl + k  ->  sigma_r1 + sigma_r2 = Sl + k
            m = (1 << IDX[r1]) ^ (1 << IDX[r2])
            eqs.append((m, (Sl + k + 1) % 2, (r1, r2)))
    return eqs


def robust(eqs, K):
    """True iff for every set L of <= K locked rows the remaining failure system is
    inconsistent (so an absorber exists for every state)."""
    for k in range(K + 1):
        for L in itertools.combinations(range(len(R)), k):
            lm = sum(1 << i for i in L)
            rest = [(m, b) for m, b, _ in eqs if not m & lm]
            if consistent(rest):
                return False, tuple(R[i] for i in L)
    return True, None


if __name__ == '__main__':
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    bad = []
    for yr in range(1, 210, 2):
        for ly in (0, 1):
            ok, L = robust(odd_failure_system(yr, ly), K)
            if not ok:
                bad.append((yr, ly, L))
    print(f"odd absorbers, K = {K}: {210 - len(bad)} of 210 (residue, level parity) cases robust;"
          f" failures: {bad[:10]}", flush=True)
    bad = []
    tot = 0
    for er in range(0, 210, 2):
        for le in (0, 1):
            for D in range(2, 422, 2):          # D mod 420 and its level parity are what matter
                tot += 1
                ok, L = robust(even_failure_system(er, le, D), K)
                if not ok:
                    bad.append((er, le, D, L))
    print(f"even partners, K = {K}: {tot - len(bad)} of {tot} cases robust; failures: {bad[:10]}",
          flush=True)


def flip4_moves():
    """All pure-rough squares by rows: (ra, rb, rc, rd) distinct, ra + rd - rb - rc = 210 m.
    Validity at state sigma: sigma_a + sigma_b + sigma_c + sigma_d = m (mod 2)."""
    out = []
    for ra in R:
        for rb in R:
            for rc in R:
                t = rb + rc - ra
                rd, m = t % 210, -(t // 210)
                if rd in IDX and len({ra, rb, rc, rd}) == 4:
                    out.append(((1 << IDX[ra]) ^ (1 << IDX[rb]) ^ (1 << IDX[rc]) ^ (1 << IDX[rd]),
                                m % 2))
    return out


def flip4_check():
    """For all rows r1 != r2: every state sigma admits a valid flip-4 move containing r1 and
    not r2 (i.e. the system 'all such moves invalid' is inconsistent)."""
    mv = flip4_moves()
    bad = []
    for i1 in range(48):
        for i2 in range(48):
            if i1 == i2:
                continue
            eqs = [(m, (b + 1) % 2, None) for m, b in mv if m >> i1 & 1 and not m >> i2 & 1]
            if consistent([(m, b) for m, b, _ in eqs]):
                bad.append((R[i1], R[i2]))
    return len(mv), bad
