"""Worst-case arithmetic of the floating ladder FL (notes.md §2).  Untrusted aid.

One stage of FL with parameters (delta, Xlo, c, h, Tcap, R, S0):
  density: every window (X - delta, X] with Xlo <= X <= c holds a lower pair start;
  uppers: R pair starts u_1 > ... > u_R in [c + 2, c + h];
  rule: T = min(S + 2 - delta, Tcap), X = min(u - T, y_prev - 2), y = a pair in (X - delta, X].
Guarantees (PAPER, Lean scratch): Q >= T and Q <= S + 1 (needs S0 + 2 >= h + delta, S0 >= delta),
feasible iff c + 1 - Tcap - (R - 1)(delta + 1) >= Xlo.  S_R >= g^R(S0), g(S) = S + min(S+2-delta, Tcap).
"""
import sys


def stage(S0, delta, room, R):
    """room = c + 1 - Xlo.  Returns (best final S over Tcap, Tcap) for R rungs, worst case."""
    best = (S0, None)
    for Tcap in range(delta, room + 1, max(1, room // 400)):
        if room - Tcap - (R - 1) * (delta + 1) < 0:
            break
        S = S0
        for _ in range(R):
            T = min(S + 2 - delta, Tcap)
            if T < 1:
                return best
            S += T
        best = max(best, (S, Tcap))
    return best


def need_weak(A):
    hi = 2 * A + 26
    return hi - (A + 5) // 6 - 1


def need_l3(A):
    hi = (107346 * A + 34200000) // 100000
    return hi - (A + 5) // 6 - 1


def plan(A, delta, h, nfun, Rmax=40):
    """minimal (seed blocks b, rungs R) with S0 = 2b + 1 >= h + delta - 2, S_R >= NEED."""
    Xlo = (A + 1) // 2 + 2 * delta      # windows above A/2 + delta (Del) and leftover margin
    room = A + 1 - Xlo
    NEED = nfun(A)
    b = max((h + delta - 2) // 2 + 1, delta // 2 + 1)
    S0 = 2 * b + 1
    for R in range(1, Rmax):
        S, Tcap = stage(S0, delta, room, R)
        if S >= NEED:
            return dict(A=A, NEED=NEED, seed_blocks=b, S0=S0, R=R, S=S, Tcap=Tcap)
    return dict(A=A, NEED=NEED, fail=True)


def two_stage(A, delta=127, dfine=5, Htop=102, nfun=need_weak, R2max=20, seed_top=False):
    """Stage 1 inside the top run (A, B] (density dfine), stage 2 lower region (A/2, A].
    Top run budget Htop = B - A.  Returns the plan with the fewest ladder squares."""
    Xlo = (A + 1) // 2 + 2 * delta
    room2 = A + 1 - Xlo
    NEED = nfun(A)
    best = None
    for R2 in range(1, R2max):
        h2 = 2 * R2 + 4
        need1 = max(h2 + delta - 2, delta)
        S2, T2 = stage(need1, delta, room2, R2)
        if S2 < NEED:
            continue
        for R1 in range(0, 15):
            h1 = 2 * R1 + 4
            for b in range(1, 100):
                room1 = Htop - h1 - h2 - 6 - ((4 * b + 4) if seed_top else 0)
                if room1 < 0:
                    break
                S0 = 2 * b + 1
                if R1 == 0:
                    S1 = S0
                else:
                    if S0 < max(h1 + dfine - 2, dfine):
                        continue
                    S1, T1 = stage(S0, dfine, room1, R1)
                if S1 >= need1:
                    cand = (b + R1 + R2, b, R1, R2, S1, need1, (T1 if R1 else None), T2)
                    if best is None or cand < best:
                        best = cand
                    break
        break  # smallest feasible R2 only
    if best is None:
        return dict(A=A, NEED=NEED, fail=True)
    tot, b, R1, R2, S1, need1, T1, T2 = best
    return dict(A=A, NEED=NEED, Lad=tot, seed_blocks=b, R1=R1, R2=R2, S1=S1, need1=need1, Tcap1=T1, Tcap2=T2)


if __name__ == '__main__':
    delta = int(sys.argv[1]) if len(sys.argv) > 1 else 127
    h = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    mode = sys.argv[3] if len(sys.argv) > 3 else 'one'
    for A in (1900, 3800, 5000, 6000, 6500, 7000, 7500, 8000, 10000, 12000, 14000, 16122):
        if mode == 'one':
            print('weak', plan(A, delta, h, need_weak), '| L3', plan(A, delta, h, need_l3))
        else:
            print('weak', two_stage(A, delta), '| L3', two_stage(A, delta, nfun=need_l3), flush=True)
