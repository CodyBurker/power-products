"""The M3 designed region (ladder) with a FIXED core, as specified in research/m3_proof.md §2.

Core (constant, parameter J = j4, even, 4 <= J <= 42), from the bottom of the core:
  rung 0: one block (x, 1, 2), coefficient 1 to e1                      length 4,  S = 1
  rungs (2,1), (4,2), (12,6), (84,J): 2j integers | Q-2j filler | 2j    lengths Q + 2j
  extra filler: FILL_EXTRA(J) = 116 + 2J integers (so filler blocks >= (84-2J+116+2J)/4 = 50)
  patch region: PATCH = 108 integers
  c0 = 348 + 4J, S0 = 83 + 84J, nsq0 = 10 + J (ladder squares incl. rung 0)
Nest: rungs (Q, j) around everything built so far (inner length c): Q = c + 2j <= S + 1;
  while S < NEED: if the max rung j = floor((S + 1 - c)/2) reaches NEED, take the least j that
  does, else take the max rung.
"""
FILL_BLOCKS = 50          # |X| + 3 <= 47 + 3
PATCH = 108


def core(J):
    assert J % 2 == 0 and 4 <= J <= 42
    c = 4 + 4 + 8 + 24 + (84 + 2 * J) + (116 + 2 * J) + PATCH
    S = 1 + 2 * 1 + 4 * 2 + 12 * 6 + 84 * J
    fill = (84 - 2 * J + 116 + 2 * J) // 4
    assert fill >= FILL_BLOCKS and c == 348 + 4 * J and S == 83 + 84 * J
    return c, S, 10 + J


def ladder(NEED, J):
    """(length D, number of ladder squares nsq, sum S, rungs) for the given NEED."""
    c, S, nsq = core(J)
    rungs = []
    while S < NEED:
        jmax = (S + 1 - c) // 2
        assert jmax >= 1
        if S + jmax * (c + 2 * jmax) >= NEED:
            j = 1
            while S + j * (c + 2 * j) < NEED:
                j += 1
        else:
            j = jmax
        Q = c + 2 * j
        assert Q <= S + 1
        rungs.append((Q, j))
        S += Q * j
        c += 4 * j
        nsq += j
    return c, nsq, S, rungs


def regimes(J, kmax=5):
    """Constants of the max-rung states (c_k, S_k, nsq_k) and the largest NEED served with k max
    rungs plus one least rung."""
    c, S, nsq = core(J)
    out = []
    for k in range(kmax):
        jmax = (S + 1 - c) // 2
        out.append(dict(k=k, c=c, S=S, nsq=nsq, jmax=jmax, NEEDmax=S + jmax * (c + 2 * jmax)))
        S, c, nsq = S + jmax * (c + 2 * jmax), c + 4 * jmax, nsq + jmax
    return out


if __name__ == '__main__':
    for J in (4, 6, 8, 10, 42):
        print('J', J, core(J))
        for r in regimes(J, 4):
            print('   ', r)
    for NEED in (10000, 15000, 20000, 40000, 100000):
        print(NEED, [ladder(NEED, J)[:2] for J in (4, 6, 8, 10, 12)])
