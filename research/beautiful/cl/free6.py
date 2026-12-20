"""Agent CL: the FREE-SIXES variant (Agent N's proposal P1) in closed form.

No six block, no identity I3, no slide (t).  A six is one pair of difference 4 {w, w+4} and two
O-dominoes {x, x+2}, {y, y+2}:  (w+4) + x + y = w + (x+2) + (y+2).  Layout = CLOSURE.md 4.1
without the sixes: R2 and R3 merge into R23, W starts at x0.

For each n this file computes, WITHOUT building anything, the free runs, the parities, the
domino counts, the window quad, the pairs for fives and sixes, the re-cuts and the bank, and the
margin of every position obligation (FREE6.md section 3).  With --cross it compares the runs,
the window quad, the number of re-cuts and the bank with Agent N's builder
(origin/exp/beauty-n, n/scripts/build.py, build(n, free6=True); pass its path).

Usage:  free6.py LO HI              margins and obligations for every n in [LO, HI]
        free6.py LO HI --cross PATH_TO_N_BUILD_PY
        free6.py N --show
"""
import sys
import importlib.util
from parity import counts
from math import isqrt


class Bad(Exception):
    pass


def layout(n):
    N = 2 * n
    r8 = n % 8
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    eps = 1 if n % 4 == 1 else 0
    iota = 1 if r8 == 2 else 0
    theta = 1 if r8 in (1, 2, 4, 7) else 0
    zv = 1 if r8 in (0, 3, 5) else 0
    p = None
    if eps:
        p = isqrt(n)
        if p % 2 == 0:
            p -= 1
    m, F, H = counts(N, r8, p)
    S = (tau - sigma) // 2 + 1
    h = (S + m + iota) % 2                      # slide (h): c = eps (mod 2)
    c = S - m - eps - h - iota
    a = m - iota - c
    x0 = 2 * sigma + 4 * a + 4 * eps
    b_low = 3 * sigma + 2 * a - 2
    beta = tau + 2 * c + 2 * h + 2              # bottom of R23
    d = dict(n=n, N=N, r8=r8, sigma=sigma, tau=tau, S=S, eps=eps, iota=iota, theta=theta, zv=zv,
             p=p, m=m, F=F, H=H, h=h, c=c, a=a, x0=x0, b_low=b_low, beta=beta)
    # run = (bottom, number of elements); O step 2, V step 4
    d['R1'] = (sigma + 2 * a + 2 * eps + 2 * c, c + 2 * h + 2 * iota)
    d['R23'] = (beta, (b_low - beta) // 2)
    d['D'] = (3 * sigma + 4 * a - 2 * F - 2, 2)
    d['R4'] = (3 * sigma + 4 * a + 2, (N + 1 - 2 * theta - (3 * sigma + 4 * a + 2)) // 2)
    d['W'] = (x0, c + h + iota - zv)
    return d


def closure(d):
    """Dominoes, hole pair, window quad, sixes, fives, bank.  Returns a dict of numbers and the
    list of margins (name, value); raises Bad on a violated parity (never happens: FREE6.md)."""
    out = {}
    eps, F, H = d['eps'], d['F'], d['H']
    L1, L23, L4, LW = d['R1'][1], d['R23'][1], d['R4'][1], d['W'][1]
    if L1 % 2 != eps or L23 % 2 or L4 % 2 or LW % 2:
        raise Bad(f"parity: R1 {L1} R23 {L23} R4 {L4} W {LW}")
    free = L1 - eps + L23 + 2 + L4 + LW
    if free % 4 != (2 * (F + H)) % 4:
        raise Bad("free set is not 2(F+H) mod 4")
    # pieces of the O chain as (bottom, number of dominoes)
    pieces = []
    hp = 0
    hole_off = None
    if eps:
        q2 = d['p'] ** 2
        hole_off = (q2 - d['R1'][0]) // 2
        if not (0 <= hole_off < L1) or (q2 - d['R1'][0]) % 2:
            raise Bad("square not in R1")
        hp = hole_off % 2
        pieces.append((d['R1'][0], hole_off // 2))
        pieces.append((q2 + 2 + 2 * hp, (L1 - 1 - hole_off) // 2))
    else:
        pieces.append((d['R1'][0], L1 // 2))
    o = sum(k for _, k in pieces) + L23 // 2 + 1 + L4 // 2
    win = o % 2
    v = LW // 2
    # the window quad at the bottom of W: w = x0; offset of x0 - 1 in R23
    q = (d['x0'] - 1 - d['beta']) // 2
    out.update(o=o, v=v, hp=hp, win=win, q=q, form=(1 if q % 2 else 2))
    # R23 without the window: below (q or q+1 elements -> dominoes), above
    if win:
        if q % 2:       # x0 + 1 at even offset: quad {w, w+4 | w+1, w+3}; dominoes (q+1, q+2) used
            low = (d['beta'], (q + 1) // 2)
            up_off = q + 3
        else:           # quad {w, w+4 | w-1, w+5}; dominoes (q, q+1), (q+2, q+3) -> (q+1, q+2)
            low = (d['beta'], q // 2)
            pieces.append((d['x0'] + 1, 1))
            up_off = q + 4
    else:
        low = (d['beta'], 0)
        up_off = 0
    # sixes: H blocks (4 elements each) from the top of R23, V-dominoes from the bottom of W
    mid = L23 - 4 * H - up_off            # elements of R23 between the window and the six blocks
    pieces.append(low)
    pieces.append((d['beta'] + 2 * up_off, mid // 2))
    pieces.append((d['D'][0], 1))
    pieces.append((d['R4'][0], L4 // 2))
    v1 = v - win                          # V-dominoes after the window
    d4 = v1 - H + hp                      # pairs of difference 4 left for the fives
    recut = max(0, (F - d4 + 1) // 2)
    if (F - d4) % 2:
        raise Bad("F + H - v' - hp is odd")
    blocks = sum(k // 2 for _, k in pieces if k > 0)
    # Agent N's bank: re-cut blocks from the top of each piece downwards, then pair the sorted
    # dominoes two by two; a pair is a coin iff the two dominoes are consecutive in one piece
    ps = sorted((b, k) for b, k in pieces if k > 0)
    rest = recut
    for i in range(len(ps) - 1, -1, -1):
        take = min(rest, ps[i][1] // 2)
        ps[i] = (ps[i][0], ps[i][1] - 2 * take)
        rest -= take
    idx = coins = 0
    for _, k in ps:
        coins += (k - 1) // 2 if idx % 2 and k else k // 2
        idx += k
    out.update(v1=v1, d4=d4, recut=recut, blocks=blocks, bank=blocks - recut, bank_seq=coins,
               mid=mid, short=rest)
    margins = [
        ("c - 1", d['c'] - 1),
        ("a - F - 1", d['a'] - F - 1),
        ("|R4|", L4),
        ("q (O-elements of R23 below the window)", q),
        ("mid (R23 between window and six blocks)", mid),
        ("v - 1 - H (V-dominoes beyond sixes and window)", v - 1 - H),
        ("blocks - recut - 2 (bank K - 2)", blocks - recut - 2),
    ]
    if eps:
        margins.append(("hole offset in R1", hole_off))
        margins.append(("|R1| - 1 - hole offset", L1 - 1 - hole_off))
    return out, margins


def old_margins(d):
    """the corresponding margins of the selected design (six block, slide (t)), for comparison"""
    H = d['H']
    x0, b_low = d['x0'], d['b_low']
    t6 = 0 if (x0 - 1 - b_low) % 4 == 0 else 1
    y0 = x0 - 1 - 2 * t6
    r2 = (y0 - d['beta']) // 2
    r3 = (b_low - y0 - 8 * H) // 2
    w = d['c'] + d['h'] + d['iota'] - 2 * H - d['zv']
    return [("old |R2|", r2), ("old |R3| - 4", r3 - 4), ("old (|W| - zv)/2 - 1", w // 2 - 1)]


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:] if x.isdigit()]
    if '--show' in sys.argv:
        d = layout(args[0])
        out, margins = closure(d)
        for k in ('n', 'N', 'r8', 'sigma', 'tau', 'S', 'm', 'F', 'H', 'h', 'c', 'a', 'x0', 'b_low',
                  'beta', 'R1', 'R23', 'D', 'R4', 'W'):
            print(f"{k} = {d[k]}")
        print(out)
        for name, val in margins + old_margins(d):
            print(f"   margin {name}: {val}")
        sys.exit()
    lo, hi = args[0], args[1]
    if '--cross' in sys.argv:
        path = sys.argv[sys.argv.index('--cross') + 1]
        spec = importlib.util.spec_from_file_location("n_build", path)
        nb = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(nb)
        agree = skipped = 0
        for n in range(lo, hi + 1):
            try:
                lhs, rhs, info = nb.build(n, free6=True)
            except nb.Fail:
                skipped += 1
                continue
            d = layout(n)
            out, _ = closure(d)
            for key in ('m', 'F', 'H', 'h', 'c', 'a'):
                assert d[key] == info[key], (n, key)
            # N's free runs are listed after z and the hole pair are removed
            fo = {lo_: ln for lo_, hi_, ln in info['free_O']}
            fv = {lo_: ln for lo_, hi_, ln in info['free_V']}
            assert fv == {d['W'][0]: d['W'][1]}, (n, fv, d['W'])
            assert fo[d['R23'][0]] == d['R23'][1], (n, 'R23')
            assert fo[d['R4'][0]] == d['R4'][1] or d['R4'][1] == 0, (n, 'R4')
            assert fo[d['D'][0]] == 2, (n, 'D')
            assert len(info['hole_pair']) == out['hp'], (n, 'hole pair')
            assert (info['window'] is not None) == bool(out['win']), (n, 'window')
            if info['window']:
                first = info['window'][0]
                form = 1 if first == (d['x0'], d['x0'] + 1) else 2
                assert form == out['form'], (n, 'window form')
            assert info['recut'] == out['recut'], (n, 'recut', info['recut'], out['recut'])
            assert info['bank'] == out['bank_seq'], (n, 'bank', info['bank'], out['bank_seq'])
            agree += 1
        print(f"cross-check with Agent N's build(n, free6=True): {agree} values of n in [{lo}, {hi}] agree "
              f"(m, F, H, h, c, a, free runs R23, D, R4, W, hole pair, window quad and its form, "
              f"re-cuts, bank); {skipped} skipped (N's builder fails there)")
        sys.exit()
    worst = {}
    bad = 0
    forms = {}
    for n in range(lo, hi + 1):
        d = layout(n)
        try:
            out, margins = closure(d)
        except Bad as ex:
            bad += 1
            print(n, n % 8, "BAD", ex)
            continue
        key = (n % 16, out['win'], out['form'] if out['win'] else 0)
        forms[key] = forms.get(key, 0) + 1
        for name, val in margins + old_margins(d):
            if name not in worst or val < worst[name][0]:
                worst[name] = (val, n)
    print(f"# free6.py {lo} {hi}: every n in the range; closed formulas only, nothing is built")
    print(f"parity / count violations: {bad}")
    print("least margin of each obligation (value, at n):")
    for name in worst:
        print(f"   {name}: {worst[name][0]} at n = {worst[name][1]}")
    print("window quad by n mod 16 (n mod 16, used, form): count")
    for key in sorted(forms):
        print("  ", key, forms[key])
    print(f"COMPLETED: {hi - lo + 1} values of n, {bad} violations")
