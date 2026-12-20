# Cold review record
M1 (puzzle) try: restate. Grade D.
M2 (one prime at a time) try: equality of products <=> for each prime p, sum over powers of sign*v_p(base)*exp = 0; handle each prime separately.
M2 grade C: column balancing is sufficient-only, but reason (odd primes cancel per column) holds. Remember: column k = {k·2^j}, column 1 free.
M3 (who is a base?) try: odd k > n are alone in their column -> must be exponents; bases = numbers in columns with ≥2 members; count them vs n.
M3 grade F: a 2-member column {k,2k} would need equal exponents -> impossible, so columns with 4k>N are all exponents; "take tall columns in full" is the obvious complement. Look up: bases = odd part ≤ N/4; O = odd in (N/4,N], V = 2·odd in (N/4,N/2].
M4 (count) try: count numbers with odd part ≤ N/4 directly, compare with n.
M4 grade D: pure counting. Look up: d = 0,-1,+1,0 for n≡0,1,2,3 mod 4 (and sign convention d=#bases−n).
M5 (prime 2 a torque) try: v2 balance = Σ sign·j·exp over all cells; within a balanced column it's a moment ("torque") about any level; need the column torques to sum to zero, column 1 absorbs.
M5 grade D: matches my attempt; tile = zero-sum block, torque translation-invariant, flip negates.
M6 (free column) try: put the leftovers / unbalanced torque into column 1 since only v2 matters there.
M6 grade C: leftovers to column 1 is natural. But "largest on cell 1" and "even levels left, odd right" have no stated reason (guess: waste the largest at torque 0, alternate to keep torque small), and "the rest of column 1 takes quads" uses an undefined word. Look up: crumb order (largest→cell 1, descending up), side = parity of level.
M7 (give or take one) try: d=±1 handled by one extra/missing crumb in column 1 or one number switching role.
M7 grade C: d=+1 (2^t becomes a crumb) is derivable; d=−1 square pair p²^σ = p^(2σ) is a neat known identity, accepted, but the "cut out of the free run" points forward to undefined things. Look up: p² = largest odd square < N, exponent σ = bottom of O, then a0=σ+2, b0=2a0; column p loses its bottom cell.
M8 (which shapes) try: quads from coins (x−(x+2)−(x+4)+(x+6)=0) plus remainder tile by L mod 4.
M8 grade F: once quads are the unit, L mod 4 → {none, five, six, triple}. Undefined: "usable height" (presumably after removals). Look up: T,F,H, map 1→five,2→six,3→triple.
M9 (free tiles) try: coins on ladder give quads for free; dominoes might pair to triples? x + y = z needs sums.
M9 grade D: equal-difference dominoes form quads; torque-0 coin order found by enumeration (n=11 example: levels 0..3 = x+d(−), x(+), x+3d(+), x+2d(−)). But "domino quad written in the order of torque x+2d−y" does not say which order; orders of torque ±6,±8,±10 not listed. Look up: domino quad torque formula, coin torque menu.
M10 (triples, one slide) try: x from O, y from O, w = x+y on V; arithmetic progressions so all sums step by 4.
M10 grade C (near D): the slide x_i+y_i=w_i works by 2+2=4, Δ least multiple of 4 ≥2T is the obvious minimal choice; torque Δ each. Look up: Δ rule, sign/order x,w,y (+,−,+), a0 default = σ.
M11 (fives) try: five-cell zero-sum tile = triple + domino pair? e.g. combine a triple with a "domino" difference; or a coin plus a crumb… expect an ad hoc gadget.
M11 grade C: the five a+b+c=d+w is chosen so that the progressions match (3·2 = 2 + 4); placement "directly above" is bookkeeping. Had to derive d_i = a0+2Δ+2T+6F+2i myself; "a distance Δ above the c's" is off by one step (it is Δ+2). Torque of a five varies with i (−5 at n=39 only). Look up: order a,d,b,w,c.
M12 (sixes) try: V-domino difference 4 = two O-domino differences of 2.
M12 grade C for the shape (stated reason holds) but the ORDER of the six on its column is never given; "torque w+x+y−8" uses w,x,y that are undefined in this move. Look up: X = de−4, the 4H O-members below d's, V-dominoes b0+8j.
M13 (free runs) try: list what remains on O and V.
M13 grade D: bookkeeping, example checks (n=39 runs 31 | 49–59 | 63–77; V 42,46,50 | 78).
M14 (pair up; odd one out to column 1) try: cut each run into dominoes from the bottom; coins from consecutive dominoes; a lone member and a lone domino become crumbs.
M14 grade D: exactly my attempt. Text does not say WHICH of three leftover members is the crumb (example: the top one) nor the order of a domino quad (derived: levels x+d, x, y+d, y with signs −,+,+,− gives torque x+2d−y; the torque-0 coin order is its special case y=x+2d — nice, but unsaid).
M15 (crumbs fit) try: count cells vs exponents: column 1 remainder ≡ 0 mod 4 because everything else is quads-or-exact.
M15 grade F: pure count. Look up: ≤10 crumbs, t+1 ≥ 13 (so N ≥ 4096 for the general rule!).
M16 (exactly once) try: bookkeeping.
M16 grade D.
M17 (room) try: check the families T,F,H fit inside the ladders below the top; ladder length ≈ 3N/8 (O) vs used ≈ 2T+3F+... 
M17 grade F: the check is forced; asymptotics T≈N/15 etc. not derived in text. Look up: 4 inequalities, threshold n ≥ 4096, slack ≈N/127.
M18 (stack) try: any assignment, torque is position-free.
M18 grade D.
M19 (fixed sides) try: alternate signs along each family so equal/linear torques cancel; residual small.
M19 grade D: alternating along families is the obvious move; +−−+ for a linear family is the standard second difference. I had to reconstruct the six's order from "w+x+y−8" (levels 0..5: v−, v+4+, u+2−, u+, u'+2−, u'+). Look up: sign patterns, R0 bound Δ+39N+14.
M20 (parity, notes, change) try: R0 must be killed by re-ordering coins (torque ±6/±8/±10 = "change") and flipping some tiles; parity of R0 must be fixed first.
M20 grade C: parity fix, then "notes" (flip triples, 2Δ each), then "change" (coin orders) — a natural greedy, money metaphor helps. But the switched order w,x,y and the change table (10s; b=2 → 8−6, 4 → 10−6, 6, 8) must be memorised; "which side lowers |R0|" and whether the switched triple can also be a note are not stated. Look up: change table, coin torques 6/8/10, k = ⌊(|R1|+Δ)/2Δ⌋.
M21 (small n) try: brute force / certificates for small n.
M21 grade C as a statement, but it is not a move of the proof: 3 ≤ n ≤ 4095 rest on 4093 certificates "not produced by this construction" — the beautiful proof covers only n ≥ 4096.
M22 grade D.

## Final questions
(a) Closed book. Split 1..2n: numbers with odd part ≤ N/4 are bases, arranged in columns k,2k,4k,…; the rest are exponents and form two ladders, O (odd in (N/4,N]) and V (doubles of odd in (N/4,N/2]). Balance each column's exponent sum (kills odd primes); the prime 2 is then a torque Σ ±level·exponent, invariant under sliding a zero-sum tile up a column. Fix the count (d=+1: 2^t becomes an exponent; d=−1: (p²)^σ = p^(2σ)). Each column needs quads plus one head tile (L mod 4 → –, five, six, triple). Triples slide x+y=w up the bottoms of O and V; fives a+b+c=d+w and sixes (V-domino vs two O-dominoes) sit above/below them. The free remainder is cut into coins (four consecutive ladder members), leftover dominoes pair into domino quads, odd leftovers ("crumbs") go one per cell into column 1 (largest at the bottom, sides alternating). Alternate the sides along each family so torques cancel; the residue R0 is paid by a parity switch of the last triple, by flipping ⌊(|R1|+Δ)/2Δ⌋ triples ("notes", 2Δ each), and by re-ordering O-coins to torque ±6/8/10 ("change").
Memorise: d by n mod 4 (0,−1,+1,0); Δ = least multiple of 4 ≥ 2T; triple order x,w,y; five a,d,b,w,c; six order (not given); domino-quad order; coin torques 0,±6,±8,±10; sign patterns +− and +−−+; switch order w,x,y; change table 10s + {2:(8,−6),4:(10,−6),6:6,8:8}; threshold n ≥ 4096; 4093 certificates below.
(b) Least motivated: M12 (six: order missing, torque formula with undefined letters), M11 (five's shape and the d's position), M20's change table / parity switch (and M6's "largest crumb on cell 1, sides by level parity", no reason given).
(c) Most satisfying: M5 (torque is translation-invariant, so cut/stack/balance separate) and M10 (one slide makes all triples, each of torque Δ).
(d) It becomes a list at M11–M14: fives, sixes, then the run/coins/crumbs bookkeeping, and again at M20 (parity, notes, change table).
(e) Yes for M2–M10, M14, M18–M19; not without notes: the five/six formulas and positions, the change table, the d=−1 window.
(f) "Odd primes are column sums, the prime 2 is a torque; build everything from zero-sum tiles on two arithmetic ladders and pay the residual torque in notes (triples) and change (coins)."
(g) Move 11 says the d's are "a distance Δ above the c's"; it is Δ+2 (one free gap of Δ/2 members). Move 12's torque "w+x+y−8" uses undefined letters and no order. Move 9's n=11 coin torque is written with the sides swapped relative to "left +" (harmless). The proof proper only covers n ≥ 4096; 3..4095 are opaque certificates, and the rule demonstrably fails for 49 n ≤ 180. Asymptotic counts T≈N/15 etc. and all room bounds are asserted, not shown (claimed in Lean).
