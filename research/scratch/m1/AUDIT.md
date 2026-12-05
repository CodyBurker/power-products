# Audit of `research/asymptotic_proof.md` (construction M1)

Date: 2026-12-05. Scope: every claim of §0–§6, the Lean statements cited, `threshold.py`,
`gadget_types.py`, `holes_lemma.py`, and the Lean hypotheses of `holes_lemma` / `complete_of_blocks`.
Severities: **BUG** = wrong as written; **GAP** = missing argument, likely fixable; **NIT** = wording or
harmless constant.

Summary: 4 BUG, 4 GAP, 6 NIT. All are fixable, and none breaks the architecture. Only one changes a
stated number: with the literal fix of BUG 1, A₀ moves from 3.1·10¹¹ to about 3.27·10¹¹. The
alternative fix below keeps 3.1·10¹¹.

## Findings

### BUG 1 — §3.4 (i), the bound on c and condition (I2)
`c − A* = (b − a) + (a − A*) + (a − y)`, and `a − y = (a − A*) + (A* − y)`. So `a − A*` counts **twice**:
c − A* ≤ 2(7 + 13h₀) + (7 + 53h₀) + 100 + 210(|O|+2) = 121 + **79**h₀ + 210(|O|+2).
The text has (7 + 13h₀) + (14 + 53h₀) + … = 121 + 66h₀ + …, which drops one (a − A*) term.
(I2) with 66h₀ (doc §3.4, §5, `threshold.py` line 41) is therefore not justified.
*Effect:* with 79h₀, `threshold.py`'s own search gives A₀ ≈ 3.27·10¹¹ (simple) and 5.2·10⁹ (with
(R)), above the claimed 3.1·10¹¹ and 4.9·10⁹.
*Fix (keeps A₀):* the b range is far larger than needed. Each earlier hole forbids ≤ 13 values of b
and ≤ 13 of c. Spacing from a is automatic: b ≥ a + 7, and c − b = a − y ≥ 7. So
b ∈ [a + 7, a + 7 + 26h₀] has 26h₀ + 1 > 26(h₀ − 1) candidates. Then
c − A* ≤ 121 + 52h₀ + 210(|O|+2), and (I2) with 66h₀ (indeed 52h₀) is valid.

### BUG 2 — §3.4, "Lemma H gives ≤ h₀ squares that are not blocks"
False. In `holes_lemma.py`, a hole with c = 3 gives a local square **and** a straddle pair. Holes
spaced exactly 7 apart starting at lo + 3 (which the greedy placement typically produces) all have
c = 3. The correct bound is ⌊3h/2⌋ for h holes. Check: 40 holes at lo + 3 + 7i give 60 non-block
squares.
*Effect downstream:* none in the simple version. Partner squares + triples + Lemma H non-blocks
≤ (|S|+|O|+1) + |T| + 1.5h₀ ≤ 2h₀ ≤ 3h₀ + 50, since h₀ = 3|T| + 2(|S|+|O|+1). So "≤ 3h₀ + 50"
(Lemma E) remains true.
*Fix:* state ≤ ⌊3h₀/2⌋ and the 2h₀ computation above.

### BUG 3 — §3.2, existence of o(e) for e ∈ (A, A*)
The text says "cut at A (e may exceed A by ≤ 99)", but the count still uses the full window length.
For e ∈ (A, A*) the cut window is [e − D̄, A], with ≥ D̄ − 98 integers, not D̄ − 6. So (S1) should read
(8/35)(D̄ − 106) − 4 > s₀ (or similar).
*Effect:* (S1) is not binding. The threshold is unchanged after the fix (checked).

### BUG 4 — §5, lower bounds for c_{(d5,e1)} and c_{(d7,e1)}
- Tile {4,5,8,10}: k = 1 is always a core gadget (coreT ≥ 2), and the swap may remove g_G = ({4,5,8,10}, A/10).
- Tile {7,9,14,18}: k = 1 is core for r ≠ 0, and g_G may be ({7,9,14,18}, A/18).

These are the only tiles of those types (`gadget_types.py`). So the correct bounds are
c ≥ Φ(A/10) − 2 and c ≥ Φ(A/18) − 2, not − 1. c_{(e1,e2)} ≥ Φ(A/6) − 1 holds, but only because of the
T0 gadgets (e.g. 6144·k), which the text does not mention.
*Effect:* none numerically (checked).

### GAP 1 — No upper bound on N in terms of A (§3.2, §5, §6, `threshold.py`)
Three places need N ≤ c·A + o(A), but the document only proves N ≥ 1.0474A − 1844:
- (Z2) and (210-count) compare against K = ⌈N/210⌉ + 2, which needs an *upper* bound on N.
  `threshold.py` (line 33) computes K from the **lower** bound on N. This is optimistic.
- "D̄ ≤ 5A/12" (§3.2) needs an upper bound on |I|.
- The conversion n ↔ A in §6 (n ≳ 1.7·10¹¹) needs one too.

*Fix:* 4G = |B₀| ≤ A gives N ≤ 2A + 26. That suffices for D̄ and even for (Z2)/(210-count), since
K ≲ 0.0095A against 0.0127A, but it is crude. A sharper bound:
G ≤ gadgetCount(A) ≤ (8A/35)·0.57334 + (53/35)·#tiles(≤A), so N ≤ 1.0484A + O(Ψ(A)). I re-ran the
threshold with K computed from N ≤ 1.0484A + 13Ψ + 26, and also with N ≤ 2A + 26. A₀ is unchanged.
Add the bound to §5 and to the Lean to-do list of §6.

### GAP 2 — §6, "for every A in [3.1·10¹¹, 3.1·10¹¹·1.01⁴⁰⁰⁰]"
`threshold.py` checks only the grid points A₀·1.01ᵏ, with Ψ evaluated at the grid point. It does not
check every A in the range.
*Fix:* check each interval [A_k, 1.01A_k], with supply (pointwise monotone lower bounds:
|I| ≥ 0.0474A − 3798, and the linear parts of (Z2), (Z3) and (210)) at A_k, and demand (Ψ, K) at
1.01A_k. I ran this. With the BUG 1/3/4 fixes and GAP 1's K, all 4000 intervals pass from 3.1·10¹¹
(simple) and 4.9·10⁹ (with (R)) using 66h₀ or 52h₀. With 79h₀ the first 6 intervals fail. The
range above 3.1·10¹¹·1.01⁴⁰⁰⁰ still needs the explicit inequality of §6(b).

### GAP 3 — Formalization of Lemma H (§3.4, §7 row "Lemma H … PROVEN")
Lean `holes_lemma` only asserts *some* square partition (`∃ L, ∀ q ∈ L, IsSq q ∧ …`). The proof
needs that all but ⌊3h/2⌋ of those squares are blocks (x, x+1, x+2, x+3). Without that, all
≈ 3|I|/16 Lemma H squares would have to go into 𝒬_W, or be paired by shape. Strengthen the Lean
statement, e.g. `L = blocks ++ M` with `M.length ≤ 3 * hs.length / 2`. Its hypotheses do match §3.4:
- hs is sorted with gaps ≥ 7;
- lo + 3 ≤ h, with lo = A* + 1;
- h + 3 ≤ hi, with hi = h*;
- the count is ≡ 0 (mod 4) and the number of odd elements is even.

### GAP 4 — Refinement (R) bookkeeping (§3.1 (R), Lemma E, `threshold.py` line 37)
There are up to ≈ 47(Ψ+3)/2 (R) squares, all placed in 𝒬_W. They are covered neither by
"≤ 3h₀ + 50" (slack ≈ h₀ ≈ 12Ψ) nor by the "+ s₀" (≈ 3Ψ) in `threshold.py`. The |S| ≤ 3Ψ + O(1)
claim itself is fine: leftover differences are even smooth numbers < A, so there are ≤ Ψ(A/2) of
them, and |S| ≤ 2Ψ(A/2) + Ψ(A) + 102.
*Effect:* none, since (Z3) has margin 0.026A (checked with 24(Ψ+3) added).

### NIT 1 — (B4)
G = gadgetCount(A) − #core gadgets (≤ 4). So 8G ≥ 1.04746A − 1840.5 − 32 = 1.04746A − 1872.5, not
"− 1844". The bound |I| ≥ 0.0474A − 2000 still holds. `threshold.py` uses −3688, which is
conservative.

### NIT 2 — Lemma Z, abstract hypotheses (§4)
- Distributing W with per-type minima 220+K, 220+K, 220+2K and parity needs |𝒬_W| ≥ 660 + 4K + 2.
  This follows from the 660 blocks and 4K 210-squares only up to +2. It holds in the application,
  because all row squares are in 𝒬_W. Add the hypothesis.
- (Z4) should be ≥ |X| + 1 blocks, to cover the parity block moved to 𝒬_W. Fine, since |X| ≤ 46.

### NIT 3 — §4 step 1/5
There are 48 distinct tile types (two fixed tiles share one), so 45 are non-AB and |X| ≤ 46. The
"≤ 48" is correct but loose. In step 5, "the block of an X gadget of type τ*" should read "of an X
gadget of odd-weight type": X need not contain τ* when another odd-weight type has odd count.

### NIT 4 — `threshold.py`
- `phi_lo` uses (8x − 53)/35 at non-integer x = A/6, A/10, A/18. The correct value is
  Φ(⌊x⌋) ≥ (8x − 61)/35 (`roughCount_div_ge`). The difference is < 1.
- (Z1) (Φ(A/32) − 1 ≥ 2) is not checked. It is trivial.

### NIT 5 — Gadget identity with negative orientation (§0)
`SqGadget` has p, q ∈ ℕ and e at cell t1. Orientations with P < 0 or Q < 0 must be encoded by
permuting the tile, e.g. (t2, t1, t4, t3), plus `flip`. `TileOK` allows this, but the assembly must
do it explicitly.

### NIT 6 — wording
- §3.3: "−|O| − 2" in the 210-square count is unnecessary. ⌈(#210-pairs − 1)/2⌉ suffices.
- (B2): the g′ deletions are always at the **bottom** of their class intervals (k′ is the least
  rough > A/6 or > A/10), so they never split runs, and k_del never lies between row cells. The
  stated bounds remain true, just loose.

## Checked and found correct
- **§0, solutions.** The defect formula P·v + Q·u: left − right =
  P(t4 − t2) + Q(t4 − t3) = P·v + Q·u, and the k-parts cancel. It matches `square_defect` and
  `SqGadget.validA` (dr − dl = p·v + q·u).
- **§0, core.** The core numbers (bases and non-top exponents) equal the cells of the first t_r
  fixed tiles, for all r. The tops are {N − d : d < j_r}, and 4 | n − c_r with c_r = 4, 13, 6, 11
  (checked from `Core.lean`).
- **§0, AB types.** The AB types and the basis are right. The basis is ≡ the identity mod 2, and the
  three AB types span the even-weight subspace of F₂⁴. Tile {21,24,28,32} has u + v ≡ (1,1,0,1), odd
  weight. Its count is Φ(A/32) − [g_G] (k = 1 is not core).
- **Lemma B, parity swap.** π({1,2,3,6}) = 0 and π({4,5,8,10}) = 1. A′ ≤ A + 100. The other cells of
  g′ are ≤ max(A′/2, 0.8A′) < A, so (B1) holds. |B| = 4G. The parity of #odd(E) flips. (B2) follows
  from `nonbase_iff_index`: the g_G cells sit at index Φ(A/m_s) − 1, and the singleton class {A}.
  (B3): x ≥ A/6, with equality possible for the rough cell of g_G. (B4) is fine up to NIT 1.
- **§2–3.1.** Runs ≤ Ψ(A) + 3. The chunk squares are squares (ρ_{i+48} = ρ_i + 210) and partition
  each chunk, with p = s·g < q = 210s. Shapes are distinct across classes, so ≤ 5Ψ(A) class shapes.
  The bound on |S| is right.
- **§3.2.** For e ≤ A, the window [e + 7, e + D̄] or [e − D̄, e − 7] lies in (A/6, A], where every
  rough number is in R except k_del. The count via |35Φ − 8x| ≤ 53 is right. o(e) ≠ e.
- **§3.3.** Rows of R are full APs of step 210, including the added cell A/6. "Differences 210m,
  m − 1 = #O between" holds, with ≤ |O| + 1 distinct differences and ≤ |O| + 1 leftover pairs.
  T ⊂ (A − 210(|O|+1), A]. #210-pairs ≥ (|R| − 48 − 3|O|)/2. Same-difference disjoint pairs give
  non-degenerate squares (b ≠ a + d).
- **§3.4.**
  - (ii): 26 forbidden t per hole; the t-range has |I_low| − 6 − D values, so (I1) is right.
  - (i): a-range 13h₀ + 1 values; a − y ≥ 7; the triple and partner squares are non-degenerate.
  - The holes satisfy Lean `holes_lemma`'s hypotheses.
  - The mod-4 / even-odd invariant argument is right: E, every square, and I_top each have it.
  - |I_low| ≥ 3|I|/4.
- **§4, Lemma Z.**
  - The pair cancellation (p, q)/(−p, −q) is right.
  - W parity: |𝒬| = |𝒢| forces Σ_AB(c_τ − w_τ) to be even, after the +1 block.
  - The `complete_of_blocks` hypotheses are met exactly: a 1 is present; there are ≥ 210 values in
    {1, 2} (220 per AB type, 110 ones per direction, ≥ 109 after ≤ 1 flip per type); and every value
    is < N ≤ 210K − 420 ≤ Σ_{c ≤ 210} c.
  - |coord_b R| ≤ 15 per X gadget (≤ 720 in all).
  - At most 4 flips suffice.
- **§5 main terms.**
  - c_AB ≈ 0.07365A, #row squares ≈ 0.04762A, 4K ≈ 0.01995A, |I| ≥ 0.04746A − O(1).
  - Margins: (Z3) 0.026A; (Z2, d7) 0.005A of 0.0127A; (210) 0.0476A against 0.020A.
  - The density 0.572832 over the 132 tile tops ≤ 10⁵ is confirmed.
- **Silent assumptions, all OK.**
  - All numbers lie in [1, N], and every coefficient is < N.
  - Core numbers are ≤ 20 < A/6, or > N − j_r ≥ A*.
  - o(e), partner and triple cells are in disjoint parts of E: R, and I_low holes.
  - (A, A*) elements are singletons and never in R.
  - Pairs within classes are disjoint, so (R) squares are non-degenerate.

Reproduction: Python snippets run from the repository root with `.venv/bin/python`.
- Tile types: parse `fixedTiles` as `gadget_types.py` does.
- BUG 2: `interval_with_holes(100, hi, [103 + 7i])`.
- Threshold variants: `threshold.py`'s `ok` with the corrected constants and the interval scheme of
  GAP 2.
