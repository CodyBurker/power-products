#!/usr/bin/env python3
"""check_paper.py -- the construction of the paper `power_products.tex`, implemented
literally from the paper's statements (Sections 3-6), with an exact check.

Every rule used here is stated in the paper; the section numbers are given in comments.
The Lean definitions (exp/fc-lean @ 87324ff, CoinsN/Layout.lean, Coins/Layout.lean,
FC/Shed.lean, CoinsN/Change.lean, LN/Inventory.lean) are the authority; this script is a
discovery/consistency tool only (status TESTED), not a proof.

Usage:
  check_paper.py                 # the standard self-check (examples + [181, 1200])
  check_paper.py 11 48 ...       # individual n, verbose
"""
import sys
from collections import Counter

# ---------------------------------------------------------------- notation (Sec. 2-3)

def height(N, k):            # number of cells k, 2k, 4k, ... <= N
    h = 0
    while k * 2 ** h <= N:
        h += 1
    return h


def sgn(side):               # side True = left (+), False = right (-)
    return 1 if side else -1


def torque(block):           # block = [(exponent, side)] from the bottom level 0 upward
    return sum(j * sgn(s) * e for j, (e, s) in enumerate(block))


def ssum(block):
    return sum(sgn(s) * e for e, s in block)


def flip(block):
    return [(e, not s) for e, s in block]


def turn(side, block):       # the block on its side (+) or turned over (-)
    return block if side else flip(block)

# ---------------------------------------------------------------- tiles in their orders (Sec. 5, Table 2)

def triple(x, y):            # x+, (x+y)-, y+   torque y - x
    return [(x, True), (x + y, False), (y, True)]


def triple_odd(x, y):        # (x+y)-, x+, y+   torque x + 2y
    return [(x + y, False), (x, True), (y, True)]


def five(a, b, c, d, w):     # a+, d-, b+, w-, c+
    return [(a, True), (d, False), (b, True), (w, False), (c, True)]


def six(v, u, u2):           # v-, (v+4)+, (u+2)-, u+, (u2+2)-, u2+   torque v + u + u2 - 8
    return [(v, False), (v + 4, True), (u + 2, False), (u, True), (u2 + 2, False), (u2, True)]


def dquad(dd, x, y):         # dominoes {x, x+dd}, {y, y+dd}: (x+dd)-, x+, (y+dd)+, y-  torque x + 2dd - y
    return [(x + dd, False), (x, True), (y + dd, True), (y, False)]


def coin(x, z):              # the O-coin {x, x+2, x+4, x+6} in the order of torque z
    q = {0: [(x + 2, False), (x, True), (x + 6, True), (x + 4, False)],
         6: [(x + 4, False), (x, True), (x + 6, True), (x + 2, False)],
         8: [(x, True), (x + 2, False), (x + 4, False), (x + 6, True)],
         10: [(x, True), (x + 4, False), (x + 2, False), (x + 6, True)]}
    return q[z] if z >= 0 else flip(q[-z])


def change(a):               # coin torques paying the even amount a >= 0 (Sec. 6.4)
    return [10] * (a // 10) + {0: [], 2: [8, -6], 4: [10, -6], 6: [6], 8: [8]}[a % 10]

# ---------------------------------------------------------------- the construction

class Fail(Exception):
    pass


def build(n):
    N = 2 * n
    t = N.bit_length() - 1
    # Sec. 3: bases = numbers with odd part <= N/4; exponents = ladders O and V
    sigma = 2 * ((N // 4 + 1) // 2) + 1            # least odd number > N/4
    tau = 2 * ((N // 2 + 1) // 2) - 1              # greatest odd number <= N/2
    O = list(range(sigma, N + 1, 2))
    V = list(range(2 * sigma, 2 * tau + 1, 4))
    d = {0: 0, 1: -1, 2: 1, 3: 0}[n % 4]
    p = None
    if d == -1:                                     # Sec. 3.3: the square pair
        s = int((N - 1) ** 0.5)
        while s * s > N - 1: s -= 1
        while (s + 1) ** 2 <= N - 1: s += 1
        p = s if s % 2 else s - 1                   # largest odd p with p^2 < N
    a0 = sigma + (2 if d == -1 else 0)
    b0 = 2 * a0
    # Sec. 4.1: usable heights and the demand
    cols = list(range(1, N // 4 + 1, 2))

    def use3(k):
        return height(N, k) - (1 if (d == -1 and k == p) else 0)
    T = sum(1 for k in cols if k >= 3 and use3(k) % 4 == 3)
    F = sum(1 for k in cols if k >= 3 and use3(k) % 4 == 1)
    H = sum(1 for k in cols if k >= 3 and use3(k) % 4 == 2)
    Delta = 4 * ((T + 1) // 2)
    # Sec. 4.2: the three strips
    E = a0 + Delta + 2 * T
    om = b0 + Delta + 4 * T
    de = E + 6 * F + Delta
    X = de - 4
    tri = [(a0 + 2 * i, a0 + Delta + 2 * i) for i in range(T)]
    fives = [five(E + 2 * i, E + 2 * F + 2 * i, E + 4 * F + 2 * i, de + 2 * i, om + 4 * i) for i in range(F)]
    sixes = [six(b0 + 8 * j, X - 4 * j, X - 4 * H - 4 * j) for j in range(H)]
    # Sec. 4.3: free runs (bottom, number of members)
    Os = [(a0 + 2 * T, Delta // 2 - T), (E + 6 * F, Delta // 2 - 4 * H), (de + 2 * F, (N + 1 - de - 2 * F) // 2)]
    if d == -1:
        q = p * p
        cut = []
        for (a, L) in Os:
            if a <= q < a + 2 * L and (q - a) % 2 == 0:
                cut += [(a, (q - a) // 2), (q + 2, L - (q - a) // 2 - 1)]
            else:
                cut.append((a, L))
        Os = cut
    Vs = [(b0 + 8 * H, (Delta - 8 * H) // 4), (om + 4 * F, (2 * tau + 4 - om - 4 * F) // 4)]

    def merge(runs, step):
        out = []
        for a, L in runs:
            if L <= 0:
                continue
            if out and out[-1][0] + step * out[-1][1] == a:
                out[-1] = (out[-1][0], out[-1][1] + L)
            else:
                out.append((a, L))
        return out
    if any(L < 0 for _, L in Os + Vs):
        raise Fail("negative run (room)")
    Os, Vs = merge(Os, 2), merge(Vs, 4)
    # Sec. 4.4: coins, left-over dominoes, crumbs
    bank, vbank, oleft, vleft, tops = [], [], [], [], []
    for runs, step, coins, left in ((Os, 2, bank, oleft), (Vs, 4, vbank, vleft)):
        for a, L in runs:
            k = L // 2                                   # dominoes
            coins += [a + 4 * step * j for j in range(k // 2)]
            if k % 2:
                left.append(a + 2 * step * (k - 1))
            if L % 2:
                tops.append(a + step * (L - 1))
    crumbs = list(tops)
    if len(oleft) % 2: crumbs += [oleft[-1], oleft[-1] + 2]
    if len(vleft) % 2: crumbs += [vleft[-1], vleft[-1] + 4]
    if d == 1: crumbs.append(2 ** t)
    cr = sorted(crumbs, reverse=True)
    opairs = [(oleft[2 * i], oleft[2 * i + 1]) for i in range(len(oleft) // 2)]
    vpairs = [(vleft[2 * i], vleft[2 * i + 1]) for i in range(len(vleft) // 2)]
    # Sec. 6: sides
    fivesR = [turn(i % 4 in (0, 3), b) for i, b in enumerate(fives)]
    sixesR = [turn(i % 2 == 0, b) for i, b in enumerate(sixes)]
    dqs = [dquad(2, x, y) for x, y in opairs] + [dquad(4, x, y) for x, y in vpairs]
    dquadsR = [turn(i % 2 == 0, b) for i, b in enumerate(dqs)]
    vcoinsR = [dquad(4, v, v + 8) for v in vbank]
    storque = sum((1 if j % 2 == 0 else -1) * j * e for j, e in enumerate(cr))
    rest = sum(map(torque, fivesR + sixesR + dquadsR)) + storque
    R0 = Delta * (T % 2) + rest
    sw = R0 % 2 != 0
    if sw and T < 1:
        raise Fail("switch without a triple")
    swSide = R0 <= 0
    m = T - 1 if sw else T
    C = rest + (sgn(swSide) * torque(triple_odd(*tri[T - 1])) if sw else 0)
    R1 = Delta * (m % 2) + C
    assert R1 % 2 == 0
    kn = (abs(R1) + Delta) // (2 * Delta) if Delta else 0
    want = R1 > 0
    if not (kn == 0 or 2 * (kn - 1) + (0 if want else 1) < m):
        raise Fail("NotesFit")
    triplesR = []
    for i in range(m):
        s = (i % 2 == 0)
        if s == want and i // 2 < kn:
            s = not want
        triplesR.append(turn(s, triple(*tri[i])))
    if sw:
        triplesR.append(turn(swSide, triple_odd(*tri[T - 1])))
    r = R1 - sgn(want) * 2 * Delta * kn
    assert abs(r) <= Delta and r % 2 == 0
    pay = [z * (-1 if r > 0 else 1) for z in change(abs(r))]
    if len(pay) > len(bank):
        raise Fail("change exceeds coins")
    coinsR = [coin(x, pay[i] if i < len(pay) else 0) for i, x in enumerate(bank)]
    total = sum(map(torque, triplesR + fivesR + sixesR + dquadsR + vcoinsR + coinsR)) + storque
    assert total == 0, total
    # Sec. 2.5 / 5: stacking (columns 1, 3, 5, ... in turn; head tile then quads)
    starts = {k: (len(cr) if k == 1 else (1 if (d == -1 and k == p) else 0)) for k in cols}
    if len(cr) + (1 if d == 1 else 0) > height(N, 1):
        raise Fail("tray")
    if d == -1 and not (p % 2 == 1 and p >= 3 and 8 * p <= N):
        raise Fail("tray (square)")
    use = {k: height(N, k) - starts[k] - (1 if (k == 1 and d == 1) else 0) for k in cols}
    Q = dquadsR + vcoinsR + coinsR
    heads = {3: list(triplesR), 1: list(fivesR), 2: list(sixesR)}
    powers = []                                      # (base, exponent, side)
    for k in cols:
        if use[k] == 0:
            continue
        if use[k] < 3:
            raise Fail("column too short")
        lev = starts[k]
        h = use[k] % 4
        blocks = []
        if h:
            if not heads[h]:
                raise Fail("demand")
            blocks.append(heads[h].pop(0))
        nq = (use[k] - [0, 5, 6, 3][h]) // 4
        if len(Q) < nq:
            raise Fail("quads")
        blocks += Q[:nq]; Q = Q[nq:]
        for b in blocks:
            for e, s in b:
                powers.append((k * 2 ** lev, e, s)); lev += 1
    if Q or any(heads.values()):
        raise Fail("inventory not used up")
    for j, e in enumerate(cr):
        powers.append((2 ** j, e, j % 2 == 0))
    if d == -1:
        powers += [(p * p, sigma, True), (p, 2 * sigma, False)]
    info = dict(n=n, d=d, sigma=sigma, p=p, T=T, F=F, H=H, Delta=Delta, a0=a0, b0=b0, E=E, om=om, de=de,
                bank=len(bank), storque=storque, cr=cr, R0=R0, sw=int(sw), R1=R1, notes=kn, r=r,
                paying=len(pay), Os=Os, Vs=Vs, LR=triplesR + fivesR + sixesR + dquadsR + vcoinsR + coinsR)
    return powers, info

# ---------------------------------------------------------------- the exact check (Sec. 1)

def factor(m):
    f, q = Counter(), 2
    while q * q <= m:
        while m % q == 0:
            f[q] += 1; m //= q
        q += 1
    if m > 1: f[m] += 1
    return f


def check(n, powers):
    N = 2 * n
    if len(powers) != n:
        return False
    if sorted([b for b, _, _ in powers] + [e for _, e, _ in powers]) != list(range(1, N + 1)):
        return False
    bal = Counter()
    for b, e, s in powers:
        for q, k in factor(b).items():
            bal[q] += sgn(s) * k * e
    return all(v == 0 for v in bal.values())


def side_str(powers, side):
    return " * ".join(f"{b}^{e}" for b, e, s in sorted(powers) if s == side)

# ---------------------------------------------------------------- the verified literals (Example/CoinsRule.lean @ a12a6ee)

LIT = {
    11: dict(lay=[0, 7, 3, 2, 0, 0, 4, 1, 0], rule=[0, 0, 0, 0, 0, 0], cr=[14],
             lhs=[(4, 15), (8, 21), (3, 7), (12, 11), (10, 22), (1, 14)],
             rhs=[(2, 17), (16, 19), (6, 18), (5, 9), (20, 13)]),
    14: dict(lay=[1, 9, 5, 2, 0, 0, 4, 1, -37], rule=[-37, 1, 8, 1, 0, 0], cr=[27, 25, 18, 16],
             lhs=[(6, 17), (12, 23), (10, 22), (14, 11), (28, 15), (1, 27), (4, 18)],
             rhs=[(3, 19), (24, 21), (5, 9), (20, 13), (7, 26), (2, 25), (8, 16)]),
    22: dict(lay=[1, 13, 5, 3, 0, 0, 8, 2, 26], rule=[34, 0, 34, 2, 2, 2], cr=[43, 32, 30, 26, 19],
             lhs=[(6, 29), (12, 31), (10, 35), (20, 41), (14, 34), (18, 38), (22, 42), (1, 43), (4, 30), (16, 19)],
             rhs=[(3, 27), (24, 33), (5, 39), (40, 37), (7, 13), (28, 21), (9, 15), (36, 23), (11, 17), (44, 25), (2, 32), (8, 26)]),
    37: dict(lay=[-1, 19, 7, 5, 1, 0, 12, 2, 57], rule=[64, 0, 64, 3, -8, 1], cr=[73, 71, 59, 50, 46, 42, 31],
             lhs=[(3, 43), (12, 45), (48, 47), (5, 51), (40, 57), (28, 54), (18, 63), (36, 69), (22, 58), (26, 62), (30, 66), (34, 70), (1, 73), (4, 59), (16, 46), (64, 31), (49, 19)],
             rhs=[(6, 61), (24, 74), (10, 53), (20, 55), (14, 21), (56, 33), (9, 65), (72, 67), (11, 23), (44, 35), (13, 25), (52, 37), (15, 27), (60, 39), (17, 29), (68, 41), (2, 71), (8, 50), (32, 42), (7, 38)]),
    48: dict(lay=[0, 25, 9, 6, 1, 1, 12, 3, 26], rule=[145, 1, 28, 1, 4, 2], cr=[94, 90, 58],
             lhs=[(16, 55), (32, 95), (6, 54), (24, 63), (96, 59), (5, 49), (20, 51), (80, 53), (14, 73), (28, 71), (18, 77), (36, 83), (22, 85), (44, 91), (26, 62), (30, 66), (17, 29), (68, 41), (38, 74), (21, 33), (84, 45), (23, 82), (1, 94), (4, 58)],
             rhs=[(8, 57), (64, 93), (3, 50), (12, 65), (48, 61), (10, 67), (40, 86), (7, 69), (56, 75), (9, 81), (72, 79), (11, 87), (88, 89), (13, 25), (52, 37), (15, 27), (60, 39), (34, 70), (19, 31), (76, 43), (42, 78), (46, 35), (92, 47), (2, 90)]),
}


def compare_literals(n, powers, info):
    L = LIT[n]
    lay = [info['d'], info['sigma'], info['p'] or 0, info['T'], info['F'], info['H'], info['Delta'],
           info['bank'], info['storque']]
    if n % 4 != 1:  # layNums reports p = root N for every n
        lay[2] = L['lay'][2]
    rule = [info['R0'], info['sw'], info['R1'], info['notes'], info['r'], info['paying']]
    ok = (lay == L['lay'] and rule == L['rule'] and info['cr'] == L['cr']
          and sorted((b, e) for b, e, s in powers if s) == sorted(L['lhs'])
          and sorted((b, e) for b, e, s in powers if not s) == sorted(L['rhs']))
    return ok, lay, rule


def main(argv):
    if argv:
        for n in map(int, argv):
            try:
                P, info = build(n)
                ok = check(n, P)
                print(f"n={n}: {'VERIFIED' if ok else 'CHECK FAILED'}")
                for key in ('d', 'sigma', 'p', 'T', 'F', 'H', 'Delta', 'a0', 'b0', 'E', 'om', 'de', 'Os', 'Vs',
                            'bank', 'cr', 'storque', 'R0', 'sw', 'R1', 'notes', 'r', 'paying'):
                    print(f"   {key} = {info[key]}")
                print("   blocks with sides:", info['LR'], " torques:", [torque(b) for b in info['LR']])
                print("   L:", side_str(P, True)); print("   R:", side_str(P, False))
            except Fail as ex:
                print(f"n={n}: rule fails ({ex})")
        return 0
    bad = []
    for n in (11, 14, 22, 37, 39, 48):
        P, info = build(n)
        ok = check(n, P)
        extra = ""
        if n in LIT:
            same, lay, rule = compare_literals(n, P, info)
            extra = f"; literals of Example/CoinsRule.lean reproduced: {same}"
            ok = ok and same
        print(f"n={n}: exact check {check(n, P)}{extra}")
        if not ok: bad.append(n)
    P, _ = build(11)
    print("n=11:", side_str(P, True), "=", side_str(P, False))
    rng = range(181, 1201)
    fails = [n for n in rng if not (lambda r: check(n, r[0]))(build(n))]
    print(f"[181, 1200]: {len(rng) - len(fails)}/{len(rng)} exactly verified")
    small = []
    for n in range(3, 181):
        try:
            P, _ = build(n)
            if not check(n, P): small.append(n)
        except Fail:
            small.append(n)
    print(f"[3, 180]: rule fails for {len(small)} values: {small}")
    sample = [4096, 4097, 4098, 4099, 5001, 8191, 8192, 12345, 30001]
    sfail = [n for n in sample if not check(n, build(n)[0])]
    print(f"sample >= 4096 {sample}: failures {sfail}")
    ok = not bad and not fails and not sfail
    print("ALL PAPER CHECKS PASSED" if ok else f"FAILURES: {bad}")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
