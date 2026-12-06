# Ideas and hypotheses (exploratory; nothing here is PROVEN unless labelled)

Labels: CONJ / TESTED (range) / PAPER (argued here) / LEAN (file).

## 1. The binary design (main line, 2026-12-06)

**Reformulation.** Write every x ≤ N = 2n as x = k·2^i with k odd ("column k", position i).
Give each base x a signed exponent f(x) (sign = side). Then

    ∏_{column k} (k 2^i)^{f} = k^{Σ f} · 2^{Σ i f},

so the two products are equal as soon as
  (Z) every column k ≥ 3 has Σ f = 0 (k cancels; no primality, no factorisation used), and
  (D) Σ_x v₂(x) f(x) = 0 over all bases (one global 2-adic balance).
Column k = 1 (powers of 2) is free: it only enters (D). (PAPER; trivial algebra.)

**The base set is forced.** A column with L ≤ 2 cells cannot carry bases under (Z) (one base:
f ≠ 0; two bases: f₁ = −f₂ means equal exponents). Columns with L ≥ 3 can (a + b = c). The
cells of the columns with L ≥ 3 are B₀ = {x ≤ N : odd(x) ≤ N/4}, and

    |B₀| = n, n − 1, n + 1, n   for n ≡ 0, 1, 2, 3 (mod 4)

(PAPER, `results.md` R1; TESTED n ≤ 3999). So within this scheme the bases are *exactly*
B₀ (n ≡ 0, 3), B₀ minus one free cell, e.g. the base 1 (n ≡ 2), and for n ≡ 1 the scheme
needs one extra base from outside it (the "3j trick": y = 3j with j odd, 3 ∤ j, N/12 < j ≤ N/4;
conditions Σ col j + f(y) = 0 and Σ col 3 + f(y) = 0 replace (Z) for j and 3, and (D) is
unchanged since y is odd). This is the prime-2 analogue of the class model, and it is
**exactly critical**: the potential base set has density exactly 1/2 to leading order.

**Consequence.** The conjecture (for every n where it works) becomes a purely additive design
problem on the exponent set

    E = {odd y ∈ (N/4, N]} ∪ {2y : y odd, y ∈ (N/4, N/2]}   (the cells of the short columns)

— split E into one signed zero-sum group per long column (sizes L(k) = ⌊log₂(N/k)⌋ + 1 ≥ 3),
plus the free column 1, then place the groups on positions so that (D) holds. No smooth-number
tiling, no Φ, no 4-dimensional defect balance, no 7-smooth rows.

**A beautiful local rule for 3/4 of the work (PAPER).** Let S = odd ∩ (N/4, N/2],
O = odd ∩ (N/2, N], V = 2S = (≡ 2 mod 4) ∩ (N/2, N].
* Columns with L = 3 are k ∈ (N/8, N/4]; their cells k, 2k, 4k. Give them
      k ≡ 1 (mod 4):  (2k − 1) + (2k + 3) = 4k + 2,
      k ≡ 3 (mod 4):  (2k − 3) + (2k + 1) = 4k − 2.
  These triples partition S ∪ {v ∈ V : v ≡ 6, 10 mod 16} (up to O(1) boundary terms): every
  column takes the two odd neighbours of its middle cell and the even neighbour of its top cell.
  Placed as (b, −(a+b), a) the 2-adic defect is a − b = ±4; alternate the two orientations.
* The tops (largest cells) of the columns with L ≥ 4 are exactly the multiples of 8 in
  (N/2, N]; the top t of column k is ≡ 8 (mod 16) iff L(k) = 4. A column with L = 4 can take
  the 4-term AP {t − 3, t − 1, t + 1, t + 3} (twisted GP gadget, 2-defect 0). A column with
  L ≥ 5 has t ≡ 0 mod 16 and the six free neighbours t ± 1, t ± 2, t ± 3.
  So every exponent sits next to "its" column's cell. Asymptotically supply = demand in each
  class (the identity Σ_{L≥5} L/2^{L+1} = 6·Σ_{L≥5} 1/2^{L+1} = 3/16).

**The only real obstacle: odd column lengths L ≥ 5.** A zero-sum group whose elements all lie
within a ratio < 2 window needs |P| < 2|M| and |M| < 2|P|; a group of 5 near one value t is
impossible (it would need 2t ≈ 3t). So odd columns need two scales (a (2|3) split such as
u₁ + u₂ = w₁ + w₂ + w₃ with u ≈ 1.5 w, or an S-pair a + b ≈ t). S is used up exactly by the
L = 3 rule (|S| = 2·#{L = 3 columns} + O(1)), so odd columns force "ratio 3/2 exchanges".
CP-SAT shows the residual is always solvable in the tested range (results R5); an explicit
family for the residual is the open step (proof_draft.md §4).

## 2. Universal identities (PAPER, see results.md R6)

* **GP–AP gadget.** For all x, r, t, d: x^{t+2d}(r³x)^{t+d} = (rx)^{t+3d}(r²x)^{t}. More
  generally a 1-dimensional multiplicative parallelogram x·r^{0,p,q,p+q} balances against the
  additive parallelogram a + δ·{p, 0, p+q, q} (same shape, partners swapped), and these are all
  universal 4-element gadgets with sign pattern (+,−,−,+).
* Further universal 4-gadgets on consecutive positions (+ means left side):
  (−,+,−,−) with exponents (c+2d, 2c+3d, c, d); (−,−,+,−) with (2d−c, 2c−3d, c, d).
* Universal 3-gadgets: bases x, x r^α, x r^{α+β}, exponents (β, α+β, α)·e, signs (+,−,+):
  e.g. x^{2e} (r³x)^{e} = (rx)^{3e}. In the binary design: exponents (e, 2e, 3e), e ∈ S ∩
  (N/4, N/3], at positions (p, p+1, p+3) — zero 2-defect.
* Decoupling: universal gadgets are homogeneous (equal exponent sums on both sides), so bases
  may be rescaled freely; the conjecture follows from any cover of [1, 2n] by (4-GP bases,
  4-AP exponents) pairs or (multiplicative 3-cube, additive 3-cube) pairs. This is the
  repository's covering conjecture with a 4-element gadget added.

## 3. Induction / extension (negative, PAPER heuristics; see results.md N1–N3)

* Solution(n) → Solution(n + k) by local surgery: impossible in general (new numbers are
  multiplicatively unrelated; every step must create 2 new bases from old structured numbers).
* Interval induction [1, 2m] ∪ (2m, 2n]: (M, 2M] cannot be self-solved with column gadgets
  (≈ 23% of its numbers have a 7-smooth part ≥ 24).
* Doubling induction H(N/2) ∧ O(N) ⇒ H(N) (scale a homogeneous solution by 2, solve the odd
  numbers separately): the odd-only problem has at most ≈ 33.5% potential bases with 7-smooth
  odd rows; it is harder than the original.
* These failures and the exact criticality of §1 suggest a structural reason: the conjecture is
  true because the 2-adic structure gives bases of density *exactly* 1/2, with no room to spare,
  and additive flexibility of the exponents does the rest. An induction must preserve the whole
  2-adic column structure, which no extension step does.

## 4. Minimal imbalance (not pursued far)

Within the binary design the imbalance has only one global coordinate (D) once (Z) holds, and
(D) is trivially adjustable (many ±4 defects). So the real content is (Z), a pure zero-sum
partition problem — an exchange/potential argument would have to be on (Z), i.e. a
Hall/Rado-type statement about zero-sum partitions of E with prescribed group sizes.
