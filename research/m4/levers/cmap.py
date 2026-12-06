"""Binding-constraint map of the M3 proof below A0 = 16122 (research/m4/levers/report.md §1).

For every A in [lo, hi] (step 1) it evaluates the worst-case conditions of research/m3_proof.md §4
in the form the Lean proof states them, plus variants:
  T_lean : supply - (sum_g K_g(span) + 19) - nsqBar(NEED_L3) - 3       (TwinSpec, L3 upper hi)
  T_exhi : same, NEED from the exact upper hi = 8 gc - 8 and the exact ladder nsq
  R_lean : (8 gc - 16) - (A + 100) - Dbar(8 gc - 8 - ceil(A/6))       (RoomOK, Atop <= A + 100)
  R_exD  : same with the exact ladder length D instead of Dbar
  Tg     : min(Phi6 - 2 - 221, Phi10 - 2 - 105, Phi18 - 2 - 93)
  O      : nsq(NEED_lo) - 1 - 33 (exact ladder, NEED_lo = 8 gc - 16 - ceil(A/6))
  N      : NEED_lo - 12180 (Lean LadderSpec is stated for NEED > 12179 only; XSpec needs 42 <= |Lad|)
n0(A) = least n with A(n) >= A for every larger n (exact, as n_of_A.py).
Usage: cmap.py lo hi        -> failure intervals per condition, largest failing A, n0 of each
"""
import sys
from common import (Phi, cdiv, gc, hi_L3, span, supply, Kex, Dbar, nsqbar, ladder)

CORE = {0: (4, 2), 1: (13, 4), 2: (6, 3), 3: (11, 4)}


def n0_of_A(A0):
    g = gc(A0 - 1)
    return 1 + max(c + 4 * (g - t) for c, t in CORE.values())


def btw(A):
    s = span(A)
    return sum(Kex(g, s) for g in range(1, 11)) + 19


def conds(A):
    g = gc(A)
    a6 = cdiv(A, 6)
    hlo, hhi = 8 * g - 16, 8 * g - 8
    NL3 = hi_L3(A) - a6
    Nhi, Nlo = hhi - a6, hlo - a6
    B = btw(A)
    sup = supply(A)
    Dh, nsqh, _, _ = ladder(Nhi, 4)
    Dl, nsql, _, _ = ladder(Nlo, 4)
    return dict(
        A=A, supply=sup, Btw=B, NEED=Nhi,
        T_lean=sup - B - nsqbar(NL3) - 3,
        T_exhi=sup - B - nsqh - 3,
        R_lean=hlo - (A + 100) - Dbar(Nhi),
        R_exD=hlo - (A + 100) - Dh,
        Tg=min(Phi(A // 6) - 2 - 221, Phi(A // 10) - 2 - 105, Phi(A // 18) - 2 - 93),
        O=nsql - 1 - 33,
        N=Nlo - 12180,
    )


KEYS = ['T_lean', 'T_exhi', 'R_lean', 'R_exD', 'Tg', 'O', 'N']


def intervals(xs):
    out = []
    for x in sorted(xs):
        if out and x == out[-1][1] + 1:
            out[-1][1] = x
        else:
            out.append([x, x])
    return out


if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    fails = {k: [] for k in KEYS}
    rows = {}
    for A in range(lo, hi + 1):
        c = conds(A)
        rows[A] = c
        for k in KEYS:
            if c[k] < 0:
                fails[k].append(A)
    for k in KEYS:
        f = fails[k]
        if f:
            last = max(f)
            print(f"{k:7s} largest failing A = {last:6d}  -> holds from A = {last + 1} (n0 = {n0_of_A(last + 1)});"
                  f" #failures {len(f)}; last intervals {intervals(f)[-3:]}")
        else:
            print(f"{k:7s} no failure in [{lo}, {hi}]")
    for A in (hi, 16122, 15000, 14000, 13000, 12810, 12761, 12000, 11400, 11000, 10000, 9000):
        if A in rows:
            print(rows[A], 'n0', n0_of_A(A))
