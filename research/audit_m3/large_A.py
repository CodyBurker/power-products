"""Auditor: closed-form conditions (T), (R) on a geometric grid A in [4e5, 1e30]: Lean-level inputs
(Phi linear bounds, gcount_linear hi_lo, L3 hi_hi), lag-quadratic K, exact ladder rule (binary-search j)."""
import sys, os
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import indep
from math import isqrt
from fractions import Fraction as F
cdiv = indep.cdiv
B = {g: (len(indep.DG[g]), 105 + indep.lag(g) - len(indep.DG[g])*(2*g+2)) for g in range(1, 11)}
def Kq(g, s):
    d, b = B[g]; k = (b + isqrt(b*b + 420*d*s))//210 + 1
    while 105*k*k - b*k > d*s: k -= 1
    return k
def ladder(NEED):
    c, S, nsq = 364, 419, 14
    while S < NEED:
        jmax = (S + 1 - c)//2
        if S + jmax*(c + 2*jmax) >= NEED:
            lo, hi = 1, jmax
            while lo < hi:
                m = (lo+hi)//2
                if S + m*(c+2*m) >= NEED: hi = m
                else: lo = m+1
            j = lo
        else: j = jmax
        S += j*(c+2*j); c += 4*j; nsq += j
    return c, nsq
worst = {}
A = 400000
while A < 10**30:
    a6 = cdiv(A, 6); span = A + 101 - a6
    hh = int(F(107346, 100000)*A) + 342; hl = cdiv(104*A - 81200, 100) + 8
    D, nsq = ladder(hh - a6)
    sup = sum(cdiv(8*(A//v) - 53, 35) - 2 for v in (6, 10, 18))
    v = dict(T=sup - sum(Kq(g, span) for g in range(1, 11)) - 19 - nsq - 3, R=hl - A - 100 - D)
    for k in v:
        if k not in worst or v[k] < worst[k][0]: worst[k] = (v[k], A)
    A = A*1003//1000 + 1
print('worst margins on [4e5, 1e30] (geometric grid, ratio 1.003):', worst)
