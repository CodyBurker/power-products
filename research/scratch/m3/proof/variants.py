"""Room-threshold variants for the layout-fact options of research/m3_proof.md §3.6 (closed forms)."""
import threshold_final as tf
from fractions import Fraction

orig = tf.hi_bounds


def lean_lo(A):
    return tf.cdiv(104 * A - 81200, 100) + 8


def tiles_lo(A, extra=0):
    return orig(A, 'tiles')[0] - extra


VARIANTS = {
    'V1 existing Lean (gcount_linear, N <= 2A+26)': lambda A: (lean_lo(A), 2 * A + 26),
    'V2 existing gcount_linear + new upper bound L3': lambda A: (lean_lo(A), orig(A, 'tiles')[1]),
    'V3 exact tile slope, -16 core lemma (existing) + L3': lambda A: (tiles_lo(A, 104), orig(A, 'tiles')[1]),
    'V4 exact tile slope, -coreT core lemma + L3': lambda A: orig(A, 'tiles'),
}
for name, f in VARIANTS.items():
    tf.hi_bounds = lambda A, opt, f=f: f(A)
    last = {}
    for A in range(16000, 80000):
        c = tf.conditions_form(A, 'x')
        for k in ('T', 'R', 'Tg', 'O'):
            if c[k] < 0:
                last[k] = A
    print(name, '-> largest failing A per condition:', last)
