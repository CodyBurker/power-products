"""Agent D: tileability of 'concentrated' configurations near the run ends (untrusted aid).

E(N) = O u C, O = odd (N/4, N] (one run of consecutive odd numbers), C = 2*odd (N/4, N/2]
(one run, step 4).  Four ends: Olo (~N/4), Ohi (~N), Clo (~N/2), Chi (~N).  A segment
(e, off, r) = the elements at positions off+1 .. off+r counted from end e.

tileable(N, segs, sizes): can the union of the segments be partitioned into zero-sum signed
groups ('tiles') with sizes in `sizes`?  (CP-SAT, single worker, time limit.)
"""
import sys
from ortools.sat.python import cp_model


def end_elems(N, e, off, r):
    if e == 'Olo':
        a = N // 4 + 1
        if a % 2 == 0:
            a += 1
        return [a + 2 * (off + j) for j in range(r)]
    if e == 'Ohi':
        a = N - 1 if N % 2 == 0 else N
        return [a - 2 * (off + j) for j in range(r)]
    if e == 'Clo':
        k = N // 4 + 1
        if k % 2 == 0:
            k += 1
        return [2 * (k + 2 * (off + j)) for j in range(r)]
    if e == 'Chi':
        k = N // 2
        if k % 2 == 0:
            k -= 1
        return [2 * (k - 2 * (off + j)) for j in range(r)]
    raise ValueError(e)


def tileable(elems, sizes=(3, 4, 5, 6), timeout=20.0, want=None):
    """want: optional dict size -> exact count.  Returns list of tiles or None (or 'unknown')."""
    elems = sorted(set(elems))
    n = len(elems)
    if n == 0:
        return []
    maxt = n // min(sizes)
    m = cp_model.CpModel()
    P = {(x, t): m.NewBoolVar('') for x in elems for t in range(maxt)}
    Q = {(x, t): m.NewBoolVar('') for x in elems for t in range(maxt)}
    used = [m.NewBoolVar('') for t in range(maxt)]
    sz = {}
    for x in elems:
        m.AddExactlyOne([P[x, t] for t in range(maxt)] + [Q[x, t] for t in range(maxt)])
    for t in range(maxt):
        cnt = sum(P[x, t] + Q[x, t] for x in elems)
        m.Add(sum(x * (P[x, t] - Q[x, t]) for x in elems) == 0)
        for s in sizes:
            sz[t, s] = m.NewBoolVar('')
        m.Add(sum(sz[t, s] for s in sizes) == used[t])
        m.Add(cnt == sum(s * sz[t, s] for s in sizes))
        m.Add(sum(P[x, t] for x in elems) >= used[t])
        if t > 0:
            m.Add(used[t] <= used[t - 1])
    if want:
        for s, c in want.items():
            m.Add(sum(sz[t, s] for t in range(maxt)) == c)
    sol = cp_model.CpSolver()
    sol.parameters.max_time_in_seconds = timeout
    sol.parameters.num_workers = 1
    st = sol.Solve(m)
    if st == cp_model.INFEASIBLE:
        return None
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return 'unknown'
    tiles = []
    for t in range(maxt):
        if sol.Value(used[t]):
            tiles.append([x for x in elems if sol.Value(P[x, t])] + [-x for x in elems if sol.Value(Q[x, t])])
    return tiles


if __name__ == '__main__':
    # survey: which length vectors (r_Olo, r_Ohi, r_Clo, r_Chi) are tileable, at a large N per class
    import itertools
    N0 = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
    R = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    off = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    for N in [N0 + 2 * j for j in range(8)]:
        res = {}
        for r in itertools.product(range(R + 1), repeat=4):
            if sum(r) < 3:
                continue
            el = []
            for e, rr in zip(('Olo', 'Ohi', 'Clo', 'Chi'), r):
                el += end_elems(N, e, off, rr)
            t = tileable(el, timeout=5.0)
            res[r] = 'Y' if isinstance(t, list) else ('?' if t == 'unknown' else 'N')
        yes = [r for r in res if res[r] == 'Y']
        unk = [r for r in res if res[r] == '?']
        print('N=%d (N mod 16=%d): tileable %d of %d, unknown %d' % (N, N % 16, len(yes), len(res), len(unk)))
        # test the parity conjecture: tileable => r_Olo, r_Ohi even
        viol = [r for r in yes if r[0] % 2 or r[1] % 2]
        print('   tileable with odd r_Olo or r_Ohi:', viol[:10])
        bad = [r for r in res if res[r] == 'N' and r[0] % 2 == 0 and r[1] % 2 == 0]
        print('   NOT tileable although O-counts even (first 30):', sorted(bad, key=sum)[:30])
        sys.stdout.flush()
