"""Agent F: the odd transition N -> 2N+2 (n -> 2n+1) and N -> N+2."""
from foundations import E, B, odd
for N in range(4, 4001, 2):
    assert set(E(2*N+2)) == set(E(2*N)) | {2*N+1, 2*N+2}
    assert set(B(2*N+2)) == set(B(2*N))
print("E(2N+2) = E(2N) + {2N+1, 2N+2}, bases equal, even N in [4,4000]")
# general step M -> M+2 (M even)
for M in range(4, 4001, 2):
    dE = (set(E(M+2)) - set(E(M)), set(E(M)) - set(E(M+2)))
    if M % 4 == 0: assert dE == ({M+1, M+2}, set())
    elif (M+2) % 8 == 4: k = (M+2)//4; assert dE == ({M+1}, {k, 2*k}), (M, dE)
    else: assert dE == ({M+1}, set()) and 4*odd(M+2) <= M+2
print("M -> M+2 rules ok")
