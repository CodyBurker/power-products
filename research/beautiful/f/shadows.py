"""Agent F: adversarial check of Agent C's self-cancelling shadows (C2) and the even-exponent
budget for designs whose tiles are all self-cancelling.
Shadow = sequence d_p in {1,2} (vertical order). Self-cancelling iff exists t in {+-1}^m with
sum t d = 0 and sum p t d = 0."""
import itertools
from foundations import E
def selfcanc(d):
    m = len(d)
    return any(sum(t[i]*d[i] for i in range(m)) == 0 and sum(i*t[i]*d[i] for i in range(m)) == 0
               for t in itertools.product((1, -1), repeat=m))
def realizable(d):  # zero-sum signing of the multiset exists: #1 even, and if no 1s then #2 even
    a = d.count(1); b = d.count(2)
    return a % 2 == 0 and (a > 0 or b % 2 == 0)
if __name__ == "__main__":
    for m in range(3, 9):
        sc = [d for d in itertools.product((1, 2), repeat=m) if realizable(d) and selfcanc(d)]
        bad = [d for d in sc if sum(d) % 4]
        print(f"size {m}: self-cancelling shadows {len(sc)}; with sum(d) != 0 mod 4: {len(bad)}",
              "; #evens mod 4 values:", sorted(set(d.count(2) % 4 for d in sc)))
        if m <= 5: print("   ", sc)
    # budget: min evens per column (alphabet 3,4,5, all self-cancelling) = (-L) mod 4
    def budget(N):
        cols = {k: (N // k).bit_length() for k in range(3, N // 4 + 1, 2)}
        need = sum((-L) % 4 for L in cols.values())
        V = sum(1 for x in E(N) if x % 4 == 2)
        return need, V
    for N in (64, 128, 256, 512, 1024, 2048, 4096, 8192):
        need, V = budget(N); print(N, "even exponents needed >=", need, "available", V, "deficit" if need > V else "")
    first = [N for N in range(16, 3000, 2) if budget(N)[0] > budget(N)[1]]
    print("first N with deficit:", first[:10], "; all N >= ? :", min(N for N in range(16,3000,2) if all(budget(M)[0] > budget(M)[1] for M in range(N, 3000, 2))))
