#!/usr/bin/env python3
"""Fast numeric mirror of Slide/Layout.lean + the arithmetic specs of Slide/Spec.lean
(PositionSpec, ParitySpec, BankSpec, CountSpec).  Untrusted discovery aid: O(log n) per n, no lists.

Usage: scripts/slide_specs.py LO HI [STEP]
Prints the n in [LO, HI] (step STEP) at which a spec fails, with the failing fields, and for
each field the last failing n.  The Lean harness (`lake env lean --run Slide/Test.lean check …`)
evaluates the Lean definitions themselves; this script is only a far-range scout
(tested equal to the Lean `decide`s on the ranges listed in Slide/README.md).
"""
import sys
from math import isqrt


def monus(a, b):
    return a - b if a >= b else 0


def counts(n):
    """m, F, H of the usable heights (column 1: t or t-1; column p: height - 1 when n = 1 mod 4)."""
    N = 2 * n
    t = N.bit_length() - 1
    cls = [0, 0, 0, 0]
    L = 3
    while (N >> (L - 1)) >= 1:
        cnt = ((N >> (L - 1)) + 1) // 2 - ((N >> L) + 1) // 2
        cls[L % 4] += cnt
        L += 1
    p = isqrt(n)
    if p % 2 == 0:
        p -= 1
    # column 1
    cls[(t + 1) % 4] -= 1
    cls[(t - (1 if n % 8 == 6 else 0)) % 4] += 1
    if n % 4 == 1 and p != 1:
        Lp = (N // p).bit_length()
        cls[Lp % 4] -= 1
        cls[(Lp - 1) % 4] += 1
    return cls[1] + cls[3], cls[1], cls[2], p, t


def specs(n):
    N = 2 * n
    m, F, H, p, t = counts(n)
    sigma = 2 * ((N // 4 + 1) // 2) + 1
    tau = 2 * ((N // 2 + 1) // 2) - 1
    S = monus(tau, sigma) // 2 + 1
    eps = 1 if n % 4 == 1 else 0
    iota = 1 if n % 8 == 2 else 0
    theta = 1 if n % 8 in (1, 2, 4, 7) else 0
    zv = 1 if n % 8 in (0, 3, 5) else 0
    h = (S + m + iota) % 2
    c = monus(S, m + eps + h + iota)
    a = monus(monus(m, iota), c)
    x0 = 2 * sigma + 4 * a + 4 * eps
    bLow = monus(3 * sigma + 2 * a, 2)
    t6 = 0 if (2 * a + 1 + 3 * sigma) % 4 == 0 else 1
    y0 = monus(monus(x0, 1), 2 * t6)
    cS0 = sigma + 2 * a + 2 * eps
    cB0 = tau + 2 + 2 * h
    r1Start, r1Len = cS0 + 2 * c, c + 2 * h + 2 * iota
    r2Start = cB0 + 2 * c
    r2Len = monus(y0, r2Start) // 2
    r3Start = y0 + 8 * H
    r3Len = monus(bLow, r3Start) // 2
    r4Start = 3 * sigma + 4 * a + 2
    r4Len = monus(monus(2 * n + 1, 2 * theta), r4Start) // 2
    wLen = monus(monus(c + h + iota, 2 * H), zv)
    sq = p * p
    holeOff = monus(sq, r1Start) // 2
    if eps:
        r1P = [holeOff // 2, monus(monus(r1Len, 1), holeOff) // 2]
    else:
        r1P = [r1Len // 2]
    hp = 1 if (eps and holeOff % 2 == 1) else 0
    oDom0 = sum(r1P) + r2Len // 2 + r3Len // 2 + 1 + r4Len // 2
    win = oDom0 % 2
    r3P = [1, monus(r3Len // 2, 2)] if win else [r3Len // 2]
    wP = [monus(wLen // 2, 1)] if win else [wLen // 2]
    Os = r1P + [r2Len // 2] + r3P + [1] + [r4Len // 2]
    A = sum(k // 2 for k in Os)
    p4 = sum(wP) + hp
    recuts = monus(F, p4) // 2
    K = monus(A, recuts)
    kappa = cB0 - cS0
    L = t
    bad = []

    def chk(name, ok):
        if not ok:
            bad.append(name)
    chk("Position.c_pos", 1 <= c)
    chk("Position.F_lt_a", F + 1 <= a)
    chk("Position.r2", r2Start <= y0)
    chk("Position.r3", r3Start + 8 <= bLow)
    chk("Position.r4", r4Start <= monus(2 * n + 1, 2 * theta))
    chk("Position.w", 2 * H + zv + 2 <= c + h + iota)
    chk("Position.sq", (not eps) or r1Start <= sq)
    chk("Position.pairs", F <= p4 + 2 * A)
    chk("Parity.r1", r1Len % 2 == eps)
    chk("Parity.r2", r2Len % 2 == 0)
    chk("Parity.r3", r3Len % 2 == 0)
    chk("Parity.r4", r4Len % 2 == 0)
    chk("Parity.w", wLen % 2 == 0)
    chk("Parity.quads", (oDom0 + wLen // 2 + hp + F) % 2 == 0)
    chk("Bank.K", 2 <= K)
    chk("Bank.kappa", abs(kappa) <= 10 * K)
    chk("Bank.ckappa", 6 * n <= 10 * K + c * abs(kappa))
    chk("Count", 60 * F <= N + 60 * (L // 4) + 120 and N <= 60 * F + 60 * (L // 4) + 183
        and 120 * H <= N + 120 * (monus(L + 5, 6) // 4) + 240
        and N <= 120 * H + 120 * (monus(L + 5, 6) // 4) + 367
        and 15 * m <= 15 * F + N + 15 * ((L + 2) // 4) + 30
        and N + 15 * F <= 15 * m + 15 * ((L + 2) // 4) + 45)
    return bad


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    last, cnt, nbad = {}, {}, 0
    for n in range(lo, hi + 1, step):
        bad = specs(n)
        if bad:
            nbad += 1
            if nbad <= 20:
                print(n, n % 8, bad)
            for b in bad:
                last[b] = n
                cnt[b] = cnt.get(b, 0) + 1
    print(f"n in [{lo}, {hi}] step {step}: {nbad} values of n with a failing spec field")
    for b in sorted(last):
        print(f"   {b}: {cnt[b]} times, last at n = {last[b]}")
