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
GAPMAX = 20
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
    if OPT['chunk']:
        rho = [k for k in range(A // 6 + 1, A // 2 + 1) if gcd(k, 210) == 1]
        c = 0
        while c + 96 <= len(rho):
            win = rho[c:c + 96]
            span_lo, span_hi = win[0], win[-1]
            inner = [x for x in Es if span_lo - GAPMAX <= x <= span_hi + GAPMAX and gcd(x, 210) != 1
                     and x not in used]
            ok_ns = len(inner) % 2 == 0 and all(b - a <= GAPMAX for a, b in zip(inner[0::2], inner[1::2]))
            # outer neighbours must not be stranded: require the inner list to start/end inside a margin
            if all(x in Eset for x in win) and ok_ns:
                for j in range(0, 48, 2):
                    a, b = win[j], win[j + 1]
                    assert win[j + 48] == a + 210 and win[j + 49] == b + 210
                    squares.append((a, b - a, 210))
                    used.update((a, b, a + 210, b + 210))
                nch += 1
            c += 96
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
    gmax = max(b - a for a, b in pairs)
    pairs.sort()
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
    L = nt.layout(n)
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
