"""Level-2 (classes coprime to 6, rows 3-smooth) capacity if every class may only use a multiple
of 4 of its cells as bases (quads-only design), resp. any number >= 3 (zero-sum groups).
Class m=1 (3-smooth numbers) is free.  (Agent E, framework Q, level 2.)"""
import math
def smooth3(X):
    c = 0; a = 1
    while a <= X:
        b = a
        while b <= X: c += 1; b *= 3
        a *= 2
    return c
for N in (10**3, 10**4, 10**5, 10**6):
    q4 = ge3 = 0
    for m in range(5, N + 1):
        if m % 2 == 0 or m % 3 == 0: continue
        C = smooth3(N // m)
        q4 += 4 * (C // 4)
        if C >= 3: ge3 += C
    free = smooth3(N)
    print(N, 'quads-only capacity', round((q4 + free) / N, 4), ' groups>=3 capacity', round((ge3 + free) / N, 4))
