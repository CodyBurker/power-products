"""Task 3: find the threshold n for the E1 inequality under several readings of
what "i" counts, using the independently computed singleton data."""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
import class_scheme as cs

def margins(n):
    r = cs.analyse(n)
    A, alpha = r['A'], r['alpha']
    pairs = r['pairs']          # list of (i, D_i) for even-singleton pairs
    S = r['S']
    out = {}
    # (A) i = pair index over even-singleton pairs, D = actual D_i
    w = None
    for i, D in pairs:
        m = 15 * ((A - alpha - D) // 210) - 12 * i
        if w is None or m < w[0]:
            w = (m, i, D)
    out['A_evenpairs_actualD'] = w
    # (B) i = |S|//2, D = 2 (largest LHS, so weakest in D)
    iB = S // 2
    out['B_allS_D2'] = (15 * ((A - alpha - 2) // 210) - 12 * iB, iB, 2)
    # (C) i = |S|//2, D = actual pair differences (max i is iB though; use worst D)
    if pairs:
        Dmax = max(D for _, D in pairs)
        out['C_allS_actualDmax'] = (15 * ((A - alpha - Dmax) // 210) - 12 * iB, iB, Dmax)
    # (D) i = |S|//2, D = 0.21A
    D21 = int(0.21 * A)
    out['D_allS_021A'] = (15 * ((A - alpha - D21) // 210) - 12 * iB, iB, D21)
    # (E) i = #even singletons (double count), D = 2
    iE = r['n_even_sing']
    out['E_evenS_D2'] = (15 * ((A - alpha - 2) // 210) - 12 * iE, iE, 2)
    # (F) crude |S| <= 3 Psi + 3 and i = |S|/2, D=0.21A
    psi = sum(1 for s in cs.SMOOTH if s <= A)
    iF = (3 * psi + 3) // 2
    out['F_crudeS_021A'] = (15 * ((A - alpha - D21) // 210) - 12 * iF, iF, D21)
    return r, out

def main():
    variants = ['A_evenpairs_actualD', 'B_allS_D2', 'C_allS_actualDmax',
                'D_allS_021A', 'E_evenS_D2', 'F_crudeS_021A']
    first_ok = {v: None for v in variants}
    ns = list(range(6000, 40001, 100))
    for n in ns:
        r, out = margins(n)
        for v in variants:
            if first_ok[v] is None and out[v][0] > 0:
                first_ok[v] = n
    print("coarse scan: first n (multiple of 100) with margin > 0")
    for v in variants:
        print(f"  {v:24s} {first_ok[v]}")
    # refine each around its coarse crossing
    print("\nrefined (step 1):")
    for v in variants:
        c = first_ok[v]
        if c is None:
            print(f"  {v:24s} none up to 40000")
            continue
        lo = max(2, c - 100)
        found = None
        for n in range(lo, c + 1):
            r, out = margins(n)
            if out[v][0] > 0:
                found = n
                break
        print(f"  {v:24s} first n = {found}")
    # print some detail at a few n
    print("\ndetail:")
    for n in (10000, 12000, 13000, 14000, 15000, 20000, 25740):
        r, out = margins(n)
        print(f"n={n} A={r['A']} |S|={r['S']} even={r['n_even_sing']} pairs={len(r['pairs'])}")
        for v in variants:
            print(f"    {v:24s} margin={out[v][0]:8d}  i={out[v][1]:5d} D={out[v][2]}")

if __name__ == "__main__":
    main()
