"""Structure of the exponent set E under the tiling base rule (research/scratch/tiling_construct.py).

E = {x <= N : x > A * s(x) / M(s(x))}, s(x) = 7-smooth part of x, M(s) = max of the tile of s.
Lemma used: two disjoint translates F, F + r of an additive square F = {x, x+p, x+q, x+p+q} form an
additive 3-cube.  In particular any two disjoint 4-term APs with the same difference form a cube.
So it suffices to cut E into 4-APs and pair them by difference (plus a small leftover).
This script measures the leftover of simple 4-AP decompositions.
Usage: python3 research/scratch/exponent_structure.py N [A/N]
"""
import sys
from collections import Counter, defaultdict

sys.path.insert(0, 'scripts')
sys.path.insert(0, 'research/scratch')
import cube_construct as cc  # noqa: E402
from tiling_construct import tiles_upto  # noqa: E402


def smooth_part(x):
    s = 1
    for p in (2, 3, 5, 7):
        while x % p == 0:
            x //= p
            s *= p
    return s


def exponent_set(N, A):
    M = {}
    for t in tiles_upto(N):
        for v in t:
            M[v] = t[3]
    E = set()
    for x in range(1, N + 1):
        s = smooth_part(x)
        k = x // s
        m = M.get(s, 10 ** 18)
        if m * k > A:
            E.add(x)
    return E


def greedy_4ap(E, dmax):
    """Smallest element first, smallest difference first."""
    S = set(E)
    aps = []
    for x in sorted(E):
        if x not in S:
            continue
        for d in range(1, dmax + 1):
            if all(x + i * d in S for i in (1, 2, 3)):
                for i in range(4):
                    S.discard(x + i * d)
                aps.append((x, d))
                break
    return aps, S


if __name__ == '__main__':
    N = int(sys.argv[1])
    ratio = float(sys.argv[2]) if len(sys.argv) > 2 else 0.951
    A = int(ratio * N)
    E = exponent_set(N, A)
    print(f"N={N} A={A} |E|={len(E)} (N/2={N // 2}), |E cap [1,A]|={sum(1 for x in E if x <= A)}")
    for dmax in (8, 32, 128, 512):
        aps, left = greedy_4ap(E, dmax)
        cnt = Counter(d for _, d in aps)
        odd = sum(c % 2 for c in cnt.values())
        print(f"dmax={dmax}: 4-APs {len(aps)}, singles left {len(left)}, "
              f"differences used {len(cnt)}, unpaired APs {odd}, "
              f"total leftover {len(left) + 4 * odd}")


def greedy_4ap_parity(E, dmax):
    """As greedy_4ap, but among the feasible differences prefer one whose AP count is odd
    (so the new AP completes a pair)."""
    S = set(E)
    aps = []
    cnt = Counter()
    for x in sorted(E):
        if x not in S:
            continue
        feas = [d for d in range(1, dmax + 1) if all(x + i * d in S for i in (1, 2, 3))]
        if not feas:
            continue
        odd = [d for d in feas if cnt[d] % 2]
        d = odd[0] if odd else feas[0]
        for i in range(4):
            S.discard(x + i * d)
        aps.append((x, d))
        cnt[d] += 1
    return aps, S


def report_parity(N, ratio=0.951):
    A = int(ratio * N)
    E = exponent_set(N, A)
    for dmax in (128, 512):
        aps, left = greedy_4ap_parity(E, dmax)
        cnt = Counter(d for _, d in aps)
        odd = sum(c % 2 for c in cnt.values())
        print(f"N={N} parity greedy dmax={dmax}: 4-APs {len(aps)}, singles {len(left)}, "
              f"unpaired APs {odd}, total leftover {len(left) + 4 * odd}", flush=True)
