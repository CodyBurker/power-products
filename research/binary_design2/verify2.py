"""Route B2, "lattice calculus": deterministic binary design for N = 2n (untrusted discovery aid).

Pieces (fixed lattice, no search):
  block   B_m  = {8m+1, 8m+3, 8m+5, 8m+7}          (4 consecutive odd numbers)
  V-domino W-_t = {16t+6, 16t+10},  W+_t = {16t-2, 16t+2}
Identities (valid for all integers):
  U3   B_m + W-_m           = two coin triples (x, x+4 | 2x+4), x = 8m+1, 8m+3   (defect 4)
  core B_m + B_m' + W+_(m'-m) = two fives {y, y+4 | x, x+2, v}  (x = 8m+1, y = 8m'+1)
                              or, with the V-domino swapped, two (4|2+V) pieces of charge +-4
  seven = charged half core + a difference-4 domino of a third block
  six   = B_m + any V-domino;   quad = B_m, or two V-dominoes, or two dominoes of equal difference
Columns: L = 3 coin triple; L = 1 (4) five + quads; L = 3 (4), L >= 7 seven + quads;
L = 0 (4) quads; L = 2 (4) six + quads.  Column 1 takes what is left.

Checks, per n: (Z) every element of E(N) used once, every group zero-sum, column sizes exact;
(D) the multiset of 2-adic defects |sum pos*sign*e| of the groups is a complete sequence with
even sum (hypotheses of `binary_absorber`, Absorber1D.lean).  Usage: verify2.py [lo hi] [-v].
"""
import sys
from itertools import permutations
from collections import Counter


class Fail(Exception):
    pass


# ---------------------------------------------------------------- placement patterns
def best_pattern(elems_fn, samples, want=None):
    """elems_fn(*params) -> list of (e, sign).  Among all orders of the positions 0..m-1 find the
    one whose defect is the same affine form on all samples and minimal there."""
    m = len(elems_fn(*samples[0]))
    best = None
    for perm in permutations(range(m)):
        ds = [abs(sum(p * s * e for p, (e, s) in zip(perm, elems_fn(*sm)))) for sm in samples]
        key = (max(ds), perm)
        if best is None or key < best:
            best = key
    return best[1]


def five(y, x):          # {y, y+4 | x, x+2, v}, v = 2(y-x)+2
    return [(y, 1), (y + 4, 1), (x, -1), (x + 2, -1), (2 * (y - x) + 2, -1)]


def seven_lo(y, x, z):   # half core of charge +4 and the domino (z | z+4)
    return [(y, 1), (y + 4, 1), (z, 1), (x, -1), (x + 2, -1), (2 * (y - x) - 2, -1), (z + 4, -1)]


def seven_hi(y, x, z):   # half core of charge -4 and the domino (z+4 | z):  y, x are the shifted
    return [(y, 1), (y + 4, 1), (z + 4, 1), (x, -1), (x + 2, -1), (2 * (y - x) + 6, -1), (z, -1)]


def six(x, w):           # {x, x+4, w+4 | x+2, x+6, w}
    return [(x, 1), (x + 4, 1), (w + 4, 1), (x + 2, -1), (x + 6, -1), (w, -1)]


def quad(x):             # block
    return [(x, 1), (x + 6, 1), (x + 2, -1), (x + 4, -1)]


S0 = [(9001, 5001), (9401, 5201), (8801, 5601)]
PAT5 = best_pattern(five, S0)
# sevens: 2z ~ x + y ; sixes: 2w ~ 3x  (loose links, see DESIGN2.md)
PAT7LO = best_pattern(seven_lo, [(y, x, (x + y) // 2 + d) for (y, x), d in zip(S0, (0, 8, -8))])
PAT7HI = best_pattern(seven_hi, [(y, x, (x + y) // 2 + d) for (y, x), d in zip(S0, (0, 8, -8))])
PAT6 = best_pattern(six, [(6001, 9002), (6401, 9606), (5601, 8402)])
PAT4 = best_pattern(quad, [(5001,), (7001,), (9001,)])


def free_pattern(es):
    """smallest defect over all orders (small groups only)."""
    best = None
    for perm in permutations(range(len(es))):
        d = abs(sum(p * s * e for p, (e, s) in zip(perm, es)))
        if best is None or d < best[0]:
            best = (d, perm)
    return best[1]


# ---------------------------------------------------------------- the design
def setup(n):
    N = 2 * n
    E = set(range(N // 4 + 1 + (N // 4) % 2, N + 1, 2))          # odd in (N/4, N]
    E |= {v for v in range(N // 2 + 1, N + 1) if v % 4 == 2}     # 2 mod 4 in (N/2, N]
    cols = {k: list(range((N // k).bit_length())) for k in range(1, N // 4 + 1, 2)}
    gadget = None
    if n % 4 == 2:                       # the base 1 becomes an exponent
        E.add(1)
        cols[1] = cols[1][1:]
    if n % 4 == 1:                       # square gadget (a^2)^e = a^(2e)
        a = int(N ** 0.5)
        while a * a > N or a % 2 == 0:
            a -= 1
        assert 4 * a * a > N
        e = N // 4 + 1 + (N // 4) % 2    # least odd > N/4
        E -= {e, 2 * e, a * a}
        cols[a] = cols[a][1:]
        gadget = (a, e)
    assert len(E) == sum(len(c) for c in cols.values()), n
    return N, E, cols, gadget


def design(n, stats=None):
    N, E, cols, gadget = setup(n)
    free = set(E)
    groups = []                          # (k, [(pos, e, sign)])
    ptr = {k: 0 for k in cols}

    def room(k):
        return len(cols[k]) - ptr[k]

    def put(k, es, pat):
        """place the signed elements es on the next len(es) cells of column k in the order pat."""
        if k != 1 and sum(e * s for e, s in es) != 0:
            raise Fail("not zero-sum")
        if room(k) < len(es):
            raise Fail("column overflow")
        base = cols[k][ptr[k]:ptr[k] + len(es)]
        ptr[k] += len(es)
        for e, _ in es:
            if e not in free:
                raise Fail("element %d not free" % e)
            free.discard(e)
        groups.append((k, [(base[p], e, s) for p, (e, s) in zip(pat, es)]))

    def blk(m):
        return all(8 * m + r in free for r in (1, 3, 5, 7))

    def vm(t):
        return 16 * t + 6 in free and 16 * t + 10 in free

    def vp(t):
        return 16 * t - 2 in free and 16 * t + 2 in free

    by_len = {}
    for k in sorted(cols):
        if k != 1:
            by_len.setdefault(len(cols[k]), []).append(k)

    # ---- columns of length 3: coin triples from U3(m), m ascending
    three = by_len.get(3, [])
    m = N // 32
    exotic = 0
    i = 0
    while i < len(three):
        while 8 * m + 1 <= N // 4:
            m += 1
        if blk(m) and vm(m):
            for x in (8 * m + 1, 8 * m + 3):
                if i < len(three):
                    put(three[i], [(x, 1), (2 * x + 4, -1), (x + 4, 1)], (0, 1, 2))
                    i += 1
            m += 1
        elif 16 * m + 10 <= N + 16:
            m += 1
        else:
            break
    while i < len(three):                # boundary columns: a triple from the loose elements
        loose = sorted(e for e in free if not blk((e - 1) // 8) and e % 2 == 1)
        loosev = sorted(e for e in free if e % 2 == 0 and not vm((e - 6) // 16)
                        and not vp((e + 2) // 16))
        cand = None
        pool = loose + loosev
        for a in pool:
            for b in pool:
                if a < b and (a + b) in free and (a + b) in pool:
                    es = [(a, 1), (b, 1), (a + b, -1)]
                    d = min(abs(sum(p * s * e for p, (e, s) in zip(pm, es)))
                            for pm in permutations(range(3)))
                    if cand is None or d < cand[0]:
                        cand = (d, es)
        if cand is None:
            raise Fail("no boundary triple for a column of length 3")
        put(three[i], cand[1], free_pattern(cand[1]))
        exotic += 1
        i += 1

    # ---- cores for the odd columns of length >= 5
    c1 = [k for L in sorted(by_len) if L % 4 == 1 for k in by_len[L]]
    c3 = [k for L in sorted(by_len) if L % 4 == 3 and L >= 7 for k in by_len[L]]
    c2 = [k for L in sorted(by_len) if L % 4 == 2 for k in by_len[L]]
    c0 = [k for L in sorted(by_len) if L % 4 == 0 for k in by_len[L]]
    mlo = min(mm for mm in range(N // 32, N // 8 + 1) if blk(mm) and 8 * mm > N // 2)
    mhi = max(mm for mm in range(N // 32, N // 8 + 1) if blk(mm))
    state = {"j": 0}

    def next_core():
        while True:
            j = state["j"]
            state["j"] += 1
            mm, t = mlo + j, mhi - mlo - 2 * j
            if 16 * t - 2 <= N // 2 or mm >= mhi - j:
                raise Fail("out of cores")
            if blk(mm) and blk(mm + t) and vp(t):
                return 8 * mm + 1, 8 * (mm + t) + 1

    def zero_five(k, y, x):
        put(k, five(y, x), PAT5)

    def take_block_near(target):
        mm0 = (target - 1) // 8
        for d in range(0, N // 8):
            for mm in (mm0 - d, mm0 + d):
                if mm > mlo and blk(mm):
                    return 8 * mm + 1
        raise Fail("no block")

    def take_v_near(target):
        best = None
        for t in range(N // 32, N // 16 + 2):
            for w, ok in ((16 * t - 2, vp(t)), (16 * t + 6, vm(t))):
                if ok and (best is None or abs(w - target) < abs(best - target)):
                    best = w
        if best is None:
            raise Fail("no V-domino")
        return best

    def six_group(k):
        # loose link 2w ~ 3x : take the block first (middle zone), then the nearest V-domino
        x = take_block_near(state["six_x"])
        state["six_x"] = x + 8
        w = take_v_near(3 * x // 2)
        put(k, six(x, w), PAT6)

    state["six_x"] = 8 * ((5 * N // 8) // 8) + 1

    # class 3 in pairs (charged core + a shared block z near (x+y)/2)
    odd3 = c3[-1] if len(c3) % 2 else None       # longest one stays for a five + six
    pairs3 = c3[:len(c3) - len(c3) % 2]
    for a, b in zip(pairs3[0::2], pairs3[1::2]):
        x, y = next_core()
        for e in (x, x + 2, x + 4, x + 6, y, y + 2, y + 4, y + 6, 2 * (y - x) - 2, 2 * (y - x) + 2):
            free.discard(e)                      # reserve, then give back just before placing
        z = take_block_near((x + y) // 2)
        for e in (x, x + 2, x + 4, x + 6, y, y + 2, y + 4, y + 6, 2 * (y - x) - 2, 2 * (y - x) + 2):
            free.add(e)
        put(a, seven_lo(y, x, z), PAT7LO)
        put(b, seven_hi(y + 2, x + 4, z + 2), PAT7HI)
    odd1 = c1[-1] if len(c1) % 2 else None
    pairs1 = c1[:len(c1) - len(c1) % 2]
    for a, b in zip(pairs1[0::2], pairs1[1::2]):
        x, y = next_core()
        zero_five(a, y, x)
        zero_five(b, y + 2, x + 4)
    spare = None
    if odd1 is not None or odd3 is not None:
        x, y = next_core()
        if odd1 is not None:
            zero_five(odd1, y, x)
        else:
            spare = five(y, x)
        if odd3 is not None:
            if len(cols[odd3]) < 11:
                raise Fail("unpaired class-3 column shorter than 11")
            zero_five(odd3, y + 2, x + 4)
            six_group(odd3)
        else:
            spare = five(y + 2, x + 4)
    for k in c2:
        six_group(k)

    # ---- quads: blocks first, then pairs of free V-dominoes, then pairs of loose dominoes
    quads = []
    for mm in range(N // 32, N // 8 + 1):
        if blk(mm):
            quads.append((quad(8 * mm + 1), PAT4))
    vd = [w for t in range(N // 32, N // 16 + 2)
          for w, ok in ((16 * t - 2, vp(t)), (16 * t + 6, vm(t))) if ok]
    for w1, w2 in zip(vd[0::2], vd[1::2]):
        es = [(w1, 1), (w2 + 4, 1), (w1 + 4, -1), (w2, -1)]
        quads.append((es, free_pattern(es)))
    quads.reverse()
    for k in c1 + c3 + c2 + c0:
        while room(k) >= 4:
            if not quads:
                raise Fail("out of quads")
            es, pat = quads.pop()
            put(k, es, pat)
        if room(k):
            raise Fail("column %d not filled" % k)

    # ---- column 1: everything left, one free group (signs chosen to make the defect small)
    rest = sorted(free)
    if len(rest) != len(cols[1]):
        raise Fail("column 1 count")
    pos = cols[1]
    best = None
    for order in (rest, rest[::-1]):
        terms = [p * e for p, e in zip(pos, order)]
        # meet-in-the-middle free: plain enumeration of signs (<= 2^15)
        sums = {0: ()}
        reach = [0]
        for t in terms:
            reach = list({r + t for r in reach} | {r - t for r in reach})
            if len(reach) > 4096:
                reach = sorted(reach, key=abs)[:4096]
        d = min(abs(r) for r in reach)
        if best is None or d < best[0]:
            best = (d, order)
    for e in rest:
        free.discard(e)
    col1_defect = best[0]

    # ---- checks
    used = Counter()
    defects = []
    for k, cells in groups:
        assert k != 1
        assert sum(s * e for _, e, s in cells) == 0
        for _, e, _ in cells:
            used[e] += 1
        defects.append(abs(sum(p * s * e for p, e, s in cells)))
    for e in rest:
        used[e] += 1
    assert set(used) == E and all(v == 1 for v in used.values()), "not a partition"
    sizes = Counter()
    seen = {}
    for k, cells in groups:
        sizes[k] += len(cells)
        for p, _, _ in cells:
            assert (k, p) not in seen
            seen[(k, p)] = 1
    assert all(sizes[k] == len(cols[k]) for k in cols if k != 1), "column size"
    defects.append(col1_defect)
    ds = sorted(defects)
    tot = 0
    first_gap = None
    for d in ds:
        if d > tot + 1 and first_gap is None:
            first_gap = (d, tot)
        tot += d
    info = dict(n=n, exotic=exotic, col1=col1_defect, maxdef=ds[-1], total=tot,
                parity=tot % 2, gap=first_gap, spare=spare is not None,
                small=[d for d in ds if 0 < d < 4][:6], rest=rest,
                hist=Counter(min(d, 99) for d in ds))
    return info


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("-")]
    verbose = "-v" in sys.argv
    lo, hi = (int(args[0]), int(args[1])) if len(args) >= 2 else (4096, 6000)
    okZ = okD = 0
    fails = Counter()
    gaps = Counter()
    worst = 0
    for n in range(lo, hi + 1):
        try:
            info = design(n)
        except Fail as f:
            fails[(str(f), (2 * n) % 32)] += 1
            if verbose:
                print(n, "FAIL", f)
            continue
        okZ += 1
        N = 2 * n
        worst = max(worst, info["maxdef"] / N)
        if info["gap"] is None and info["parity"] == 0:
            okD += 1
        else:
            gaps[("gap at %s" % (info["gap"][0] if info["gap"] and info["gap"][0] < 9 else
                                 ("big" if info["gap"] else "-")), "odd" if info["parity"] else "even")] += 1
        if verbose:
            print(n, "exotic", info["exotic"], "col1", info["col1"], "max", info["maxdef"],
                  "gap", info["gap"], "par", info["parity"], "small", info["small"])
    print("range %d..%d: (Z) ok %d / %d ; (Z)+(D) ok %d ; max defect / N = %.3f"
          % (lo, hi, okZ, hi - lo + 1, okD, worst))
    for k, v in sorted(fails.items()):
        print("  FAIL", k, v)
    for k, v in sorted(gaps.items()):
        print("  (D) open:", k, v)


if __name__ == "__main__":
    main()
