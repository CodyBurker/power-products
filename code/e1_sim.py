"""Task 2: simulate the singleton/partner placement process and measure

  * the true number of blocked cells (used cells + row neighbours),
  * how many candidate o each blocked cell actually eliminates,
  * double counting when both o and o+D are blocked,
  * whether the crude bound  kills <= 2*|blocked| <= 12 i  is an
    over- or under-estimate.

Model (from the brief): row = single residue class mod 210; a used cell v
blocks {v-210, v, v+210}.  Before pair i there are 2i used "partner" cells
(each placed pair (o, o+D) contributes o and o+D).
"""
import random
from math import gcd

def rough(x):
    return gcd(x, 210) == 1

def run(A, Ds, pick="first", seed=0, use_neighbours=True):
    alpha = A // 6 + 1
    M = A
    rng = random.Random(seed)
    U = set()
    out = []
    for i, D in enumerate(Ds):
        C = [o for o in range(alpha, M - D) if rough(o) and rough(o + D)]
        Cset = set(C)
        B = set()
        if use_neighbours:
            for v in U:
                B.add(v - 210); B.add(v); B.add(v + 210)
        else:
            B = set(U)
        nkilled = ndouble = 0
        avail = []
        for o in C:
            b1 = o in B
            b2 = (o + D) in B
            if b1 or b2:
                nkilled += 1
                if b1 and b2:
                    ndouble += 1
            else:
                avail.append(o)
        # kills per blocked cell: o=b or o+D=b  <=> b in C or b-D in C
        max_per_b = 0
        sum_per_b = 0
        for b in B:
            k = (1 if b in Cset else 0) + (1 if (b - D) in Cset else 0)
            sum_per_b += k
            if k > max_per_b:
                max_per_b = k
        rec = dict(i=i, D=D, nC=len(C), nB=len(B), nkilled=nkilled,
                   ndouble=ndouble, navail=len(avail),
                   crude12=12 * i, crude2B=2 * len(B),
                   max_per_b=max_per_b, sum_per_b=sum_per_b)
        out.append(rec)
        if not avail:
            rec['placed'] = None
            break
        o = avail[0] if pick == "first" else avail[rng.randrange(len(avail))]
        U.add(o); U.add(o + D)
        rec['placed'] = o
    return out

def summarize(tag, out):
    bad12 = [r for r in out if r['nkilled'] > r['crude12']]
    bad2B = [r for r in out if r['nkilled'] > r['crude2B']]
    print(f"\n== {tag}: {len(out)} steps, {sum(1 for r in out if r['placed'] is None)} failures")
    print("   max(nkilled-12i)        =", max((r['nkilled'] - r['crude12'] for r in out), default=None))
    print("   max(nkilled-2|B|)       =", max((r['nkilled'] - r['crude2B'] for r in out), default=None))
    print("   steps nkilled>12i       =", len(bad12))
    print("   steps nkilled>2|B|      =", len(bad2B))
    print("   max kills per blocked cell =", max((r['max_per_b'] for r in out), default=None))
    print("   max ndouble             =", max((r['ndouble'] for r in out), default=None))
    print("   max sum_per_b           =", max((r['sum_per_b'] for r in out), default=None))
    last = out[-1]
    print("   last: i=%d |B|=%d nC=%d killed=%d double=%d 12i=%d  kills/12i=%.3f"
          % (last['i'], last['nB'], last['nC'], last['nkilled'], last['ndouble'],
             last['crude12'], last['nkilled'] / max(1, last['crude12'])))

def main():
    A = 200_000
    grid = [D for D in range(2, int(0.21 * A) + 1, 2)]
    rng = random.Random(12345)
    Ds = [rng.choice(grid) for _ in range(500)]
    summarize("random D in [2,0.21A], first-fit, neighbours", run(A, Ds, pick="first"))
    summarize("D=2 constant, first-fit, neighbours", run(A, [2] * 500, pick="first"))
    summarize("D=210 constant (excluded by construction)", run(A, [210] * 60, pick="first"))
    summarize("random D, first-fit, USED-ONLY blocking", run(A, Ds, pick="first", use_neighbours=False))
    summarize("random D, random-fit, neighbours", run(A, Ds, pick="random", seed=7))

    for D in (2, 6, 14, 210):
        alpha = A // 6 + 1
        p = (A - alpha - D) // 210
        print(f"A={A} D={D}: periods={p} 15*periods={15*p} i_max(12i<15p)={15*p//12}")

if __name__ == "__main__":
    main()
