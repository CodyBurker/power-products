"""R1: the actual (perturbed) configuration of the proof variant: E below M from the real
construction (parity swap, bypassed cells), its singleton set (class_scheme steps 1-2, before the
parity elements), and the number of rough cells that differ from the ideal configuration."""
import sys
from collections import defaultdict
sys.path.insert(0, 'scripts')
sys.path.insert(0, 'research/scratch')
import explicit_construct as ec   # noqa: E402
import class_scheme as cs         # noqa: E402
ec.PAIRING[0] = 'class'
ec.ASSIGN[0] = 'proof'
cs.PROOF[0] = True
_orig = cs.class_scheme
CAP = {}


class Stop(Exception):
    pass


def _hook(E, greedy=None, single=None, A=None):
    CAP['E'], CAP['A'] = sorted(E), A
    raise Stop


def actual_E(n):
    cs.class_scheme = _hook
    try:
        ec.construct(n)
    except Stop:
        pass
    finally:
        cs.class_scheme = _orig
    return CAP['E'], CAP['A']


def code_M(Es, A):
    M = A + 1
    while any(x not in Es for x in range(M, M + 8)):
        M = max(x for x in range(M, M + 8) if x not in Es) + 1
    return M


def singles_of(E, M):
    classes = defaultdict(list)
    for x in E:
        if x < M:
            classes[cs.smooth_part(x)].append(x)
    rough = classes.pop(1, [])
    singles, pairs = [], []
    for s, xs in classes.items():
        xs.sort()
        if len(xs) % 2:
            singles.append(xs.pop())
        for a, b in zip(xs[0::2], xs[1::2]):
            pairs.append((a, b - a))
    byd = defaultdict(list)
    for lo, d in pairs:
        byd[d].append(lo)
    for d, xs in byd.items():
        if len(xs) % 2:
            lo = max(xs)
            singles += [lo, lo + d]
    return singles, rough


def actual_singletons(n):
    E, A = actual_E(n)
    Es = set(E)
    M = code_M(Es, A)
    sing, rough = singles_of(E, M)
    lo = A // 6 + 1
    ideal_rough = {x for x in range(lo | 1, M, 2) if x % 3 and x % 5 and x % 7}
    npr = len(ideal_rough ^ set(x for x in rough if x >= lo))
    return A, M, sing, npr
