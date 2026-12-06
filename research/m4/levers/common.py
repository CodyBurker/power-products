"""Shared helpers for the M4 lever study (research/m4/levers/report.md).

Re-exports the M3 worst-case machinery of research/scratch/m3/proof (threshold_final.py, ladder.py,
layout_exact.py, facts.py) and adds exact per-A layout quantities:
  gc(A)  = gadgetCount(A) (all tops), hi in [8 gc - 16, 8 gc - 8] (hi = 8 gc - 4 coreT, coreT in 2..4)
  Atop <= A + 100 (worst case used in Lean), span = A + 101 - ceil(A/6)
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
PROOF = os.path.join(ROOT, 'research', 'scratch', 'm3', 'proof')
sys.path[:0] = [PROOF, os.path.join(ROOT, 'research', 'scratch', 'm3')]
import threshold_final as TF  # noqa: E402
from layout_exact import Phi, tops_upto  # noqa: E402
from ladder import ladder, core  # noqa: E402

TOPS = tops_upto(60000)


def cdiv(a, b):
    return -(-a // b)


def gc(A):
    return sum(Phi(A // v) for v in TOPS if v <= A)


def hi_range(A):
    g = gc(A)
    return 8 * g - 16, 8 * g - 8


def hi_L3(A):
    """Lean hi_upper: 100000 hi <= 107346 A + 34200000."""
    return (107346 * A + 34200000) // 100000


def span(A):
    return A + 101 - cdiv(A, 6)


def supply(A):
    return sum(Phi(A // v) - 2 for v in (6, 10, 18))


def Kex(g, s):
    return TF.K_exact(g, s)


def Dbar(NEED):
    return 476 + 4 * cdiv(max(NEED - 12179, 0), 476)


def nsqbar(NEED):
    return 42 + cdiv(max(NEED - 12179, 0), 476)
