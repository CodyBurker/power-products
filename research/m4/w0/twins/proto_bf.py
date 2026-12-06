"""Design BF ("blocks first + rough chunks"), prototype.  Untrusted; every solution is checked by
scripts/verify.py (via construct_w.run).

Exponent partition of E:
  1. D := E ∩ (A/2, hi]: every maximal run of consecutive integers is cut into blocks from the
     bottom (shape (1, 2)); the r mod 4 top elements of each run are left over.
  2. S := E ∩ (A/6, A/2]: the rough numbers are cut into chunks of 96 consecutive rough numbers
     (two periods; all present in E), each giving the 24 M1 squares
     {ρ_j, ρ_{j+1}, ρ_j + 210, ρ_{j+1} + 210}, j = c, c+2, ..., c+46, shape (g_j, 210).
     All chunks have the same phase, so the chunk shapes have <= 5 odd multiplicities in total.
  3. The rest R (non-rough elements of S, rough leftovers, run leftovers of D) is paired
     consecutively with W0's local parity fix (construct_nt.pair_E) and same-gap pairs are joined
     into squares.
Then W0's back end (construct_w.construct_k: X, exact twins on non-AB pairs, natural absorber).
Usage: proto_bf.py n1 [n2 [step]] [--nochunk]
"""
import os
import sys
from collections import Counter, defaultdict
from math import gcd
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../structure'))
import construct_w as w  # noqa: E402
import construct_nt as nt  # noqa: E402

OPT = {'chunk': True, 'blocks': True}
GAPMAX = int(os.environ.get("GAPMAX", "10"))
STATS = {}


def _fix_parity(pairs, maxgap):
    """construct_nt.pair_E's local re-pairing, started from a given pair list."""
    import inspect
    src = inspect.getsource(nt.pair_E)
    src = src.replace("def pair_E(E, maxgap=30):", "def _pe(pairs, maxgap=30):")
    src = src.replace("    Es = sorted(E)\n    pairs = [(a, b) for a, b in zip(Es[0::2], Es[1::2])]\n", "    pairs = list(pairs)\n")
    ns = dict(vars(nt))
    exec(src, ns)
    return ns['_pe'](pairs, maxgap)


def bf_squares(E, A):
    """chunks in S, then a carry scan over the rest: runs cut into blocks (only above A/2),
    run leftovers paired inside the run (gap 1) or carried to the first element of the next run."""
    Es = sorted(E)
    Eset = set(Es)
    used = set()
    squares = []
    nch = 0
    pre_pairs = []
    if OPT['chunk']:
        # S-part (A/6, A/2]: rough numbers split into segments by the missing rough (kh) and by
        # the non-rough elements that cannot be paired among themselves (singletons); inside a
        # segment, consecutive roughs are paired with a fixed phase, and pair j is matched with
        # pair j + 48 (its translate by 210): squares (g, 210).  Unmatched pairs go to the pool.
        S_el = [x for x in Es if 2 * x <= A]
        ns = [x for x in S_el if gcd(x, 210) != 1]
        # non-rough elements: consecutive pairing among themselves where the gap is <= GAPMAX;
        # an element that cannot be paired that way takes its nearest rough neighbour (a cut).
        cuts = set()
        i = 0
        while i < len(ns):
            if i + 1 < len(ns) and ns[i + 1] - ns[i] <= GAPMAX:
                pre_pairs.append((ns[i], ns[i + 1]))
                used.update(ns[i:i + 2])
                i += 2
            else:
                x = ns[i]
                cand = [y for y in range(x - 10, x + 11) if y in Eset and gcd(y, 210) == 1 and y not in used
                        and 6 * y > A]
                y = min(cand, key=lambda y: abs(y - x))
                pre_pairs.append((min(x, y), max(x, y)))
                used.update((x, y))
                cuts.add(y)
                i += 1
        # consecutive pairing of the remaining rough numbers of S (gap <= 20: at most one rough
        # between two consecutive available ones is missing or cut), then translate matching
        avail = [k for k in S_el if gcd(k, 210) == 1 and k not in used]
        if len(avail) % 2:
            avail = avail[:-1]          # the top one goes to the D scan (it is < A/2 + 10 away)
        P = [(avail[t], avail[t + 1]) for t in range(0, len(avail), 2)]
        pset = {a: b for a, b in P}
        matched = set()
        for a, b in P:
            if a in matched:
                continue
            c = a + 210
            if c in pset and c not in matched and pset[c] == b + 210:
                squares.append((a, b - a, 210))
                matched.update((a, c))
                nch += 1
        for a, b in P:
            used.update((a, b))
            if a not in matched:
                pre_pairs.append((a, b))
    R = [x for x in Es if x not in used]
    runs, cur = [], [R[0]]
    for x in R[1:]:
        if x == cur[-1] + 1:
            cur.append(x)
        else:
            runs.append(cur)
            cur = [x]
    runs.append(cur)
    pairs, carry, nblk = [], None, 0
    for r in runs:
        i = 0
        if carry is not None:
            pairs.append((carry, r[0]))
            i, carry = 1, None
        if OPT['blocks'] and 2 * r[i] > A if i < len(r) else False:
            nb = (len(r) - i) // 4
        else:
            nb = 0
        for t in range(nb):
            squares.append((r[i + 4 * t], 1, 2))
        nblk += nb
        rest = r[i + 4 * nb:]
        while len(rest) >= 2:
            pairs.append((rest[0], rest[1]))
            rest = rest[2:]
        if rest:
            carry = rest[0]
    assert carry is None
    pairs += pre_pairs if OPT['chunk'] else []
    gmax = max(b - a for a, b in pairs)
    pairs.sort()
    try:
        pairs, fixes = _fix_parity(pairs, max(GAPMAX, 10))
    except RuntimeError:
        pairs, fixes = _fix_parity(pairs, 20)
    groups = defaultdict(list)
    for a, b in pairs:
        groups[b - a].append(a)
    rest = []
    for g, xs in groups.items():
        xs.sort()
        assert len(xs) % 2 == 0, ('odd gap group', g)
        for a1, a2 in zip(xs[0::2], xs[1::2]):
            d = a2 - a1
            rest.append((a1, g, d) if d > g else (a1, d, g))
    squares += rest
    sh = Counter((p, q) for _, p, q in squares)
    STATS.update(blocks_first=nblk, chunks=nch, pairs_maxgap=gmax, rest_sq=len(rest),
                 rest_nonblock=sum(1 for _, p, q in rest if (p, q) != (1, 2)),
                 maxp=max(p for _, p, q in squares),
                 p_gt10=sum(1 for _, p, q in squares if p > 10),
                 twinlessNB=sum(1 for s_, m in sh.items() if m % 2 and s_ != (1, 2)),
                 blocks_all=sh[(1, 2)], fixes=fixes)
    return squares, fixes


def run(n):
    try:
        L = nt.layout(n)
    except StopIteration:
        print(n, 'FAIL layout (no parity-swap gadget in the Python layout)', flush=True)
        return False, None
    orig = w.make_squares
    w.make_squares = lambda E: bf_squares(E, L['A'])
    try:
        STATS.clear()
        st = {}
        try:
            Lh, Rh = w.construct(n, st, L)
            ok, why = w.check(n, Lh, Rh, 0)
        except (AssertionError, RuntimeError, StopIteration) as e:
            ok, why = False, repr(e)[:200]
        st['why'] = why
    finally:
        w.make_squares = orig
    tw = STATS.get('twinlessNB')
    if ok:
        STATS['margin'] = st['AB'] - 6 - STATS['rest_sq']
    print(n, 'OK' if ok else 'FAIL', {k: st[k] for k in ('A', 'G', 'AB', 'nonAB_pairs', 'X') if k in st},
          dict(STATS), '' if ok else st['why'], flush=True)
    return ok, tw


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    if '--nochunk' in sys.argv:
        OPT['chunk'] = False
    if '--noblocks' in sys.argv:
        OPT['blocks'] = False
    a = int(args[0])
    b = int(args[1]) if len(args) > 1 else a
    step = int(args[2]) if len(args) > 2 else 1
    for n in range(a, b + 1, step):
        run(n)


def rest_stats(n):
    """per gap and region (S: x <= A/2, D: x > A/2): #squares, #distinct q, max q, #odd q."""
    L = nt.layout(n)
    A = L['A']
    sq, _ = bf_squares(L['E'], A)
    rest = [s for s in sq if s[2] != 210 and (s[1], s[2]) != (1, 2)]
    out = {}
    for reg in ('S', 'D'):
        part = [s for s in rest if (2 * s[0] <= A) == (reg == 'S')]
        by = defaultdict(Counter)
        for x, p, q in part:
            by[p][q] += 1
        out[reg] = {g: (sum(c.values()), len(c), max(c), sum(1 for m in c.values() if m % 2))
                    for g, c in sorted(by.items())}
    print(n, A, out)
