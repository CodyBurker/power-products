"""Agent H: right-hand sides of B's five inequalities for the frame's heights
(columns k >= 3 with height L_k, plus column 1 counted as height t = floor(log2 N)), divided by N;
and the maximum number of disjoint zero-sum triples of each 'shape' is NOT computed here."""
for e in range(10, 21, 2):
    N = 1 << e
    H = [(N // k).bit_length() for k in range(3, N // 4 + 1, 2)] + [N.bit_length() - 1]
    n = [0]*4
    for L in H: n[L % 4] += 1
    f3 = sum(1 for L in H if L in (3, 7, 11)) + 2*sum(1 for L in H if L == 6)
    f5 = sum(1 for L in H if L == 5); n6 = sum(1 for L in H if L == 6)
    r = [f3, f5, n[1]+2*n[2]+n[3], n[1]+2*n[2]+3*n[3]+4*n6, 3*n[1]+2*n[2]+n[3]]
    print(f"N=2^{e}: p>={r[0]/N:.4f}N  q>={r[1]/N:.4f}N  p+q>={r[2]/N:.4f}N  3p+q>={r[3]/N:.4f}N  p+3q>={r[4]/N:.4f}N")
