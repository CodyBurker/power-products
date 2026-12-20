"""Agent N, proposal P2: is 'the leftover = the top element of the only odd free run' the same rule
as the table by n mod 8?  For every n in the range: rebuild the free set BEFORE z (and before the
1-triple's two top elements) are removed, list the free runs of odd length (the run with the
square's hole is treated after the hole / hole pair is removed), and compare.
Usage: leftover_rule.py LO HI [--free6]"""
import sys
import build

def odd_runs_before_z(n, free6):
    lhs, rhs, info = build.build(n, free6=free6)
    used = set()
    for it in info['items']:
        for e, s in it['tile']:
            used.add(e)
    N = 2 * n
    free = set()
    # free set after the closure = everything in quads/coins, plus pairs given to fives (and sixes if free6)
    for it in info['items']:
        if it['kind'] in ('quad', 'coin'):
            free |= {e for e, s in it['tile']}
        if it['kind'] == 'five':
            free |= {it['tile'][0][0], it['tile'][1][0]}
        if it['kind'] == 'six' and free6:
            free |= {e for e, s in it['tile']}
    for q in info['hole_pair']:
        free -= set(q)
    z = info['z']
    extra = []
    if z is not None:
        extra = [z]
    if n % 8 == 2:
        extra = [N - 1, N - 2]
    free |= set(extra)
    odd = []
    for step, par in ((2, 1), (4, 0)):
        for lo, hi in build.runs_of([x for x in free if x % 2 == par], step):
            if ((hi - lo) // step + 1) % 2:
                odd.append((lo, hi))
    return odd, extra

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    free6 = '--free6' in sys.argv
    bad = 0
    stats = {}
    for n in range(lo, hi + 1):
        try:
            odd, extra = odd_runs_before_z(n, free6)
        except build.Fail:
            continue
        tops = sorted(r[1] for r in odd)
        key = (n % 8, len(odd))
        stats[key] = stats.get(key, 0) + 1
        if tops != sorted(extra):
            bad += 1
            if bad < 10:
                print("MISMATCH", n, n % 8, odd, extra)
    print("classes (n mod 8, number of odd free runs before the leftover is removed): count")
    for k in sorted(stats):
        print("  ", k, stats[k])
    print("mismatches (tops of the odd runs != the removed elements):", bad)
