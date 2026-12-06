# Plan: full Lean certification (adopted 2026-12-05)

The owner's requirement (2026-12-05): **the deliverable is a complete Lean proof of
`PowerProductConjecture`**, with no `sorry`, no new axioms, no `native_decide`, and no change to
`PowerProducts.lean`. The Python-checked proof (`research/proof_draft.md`) is an intermediate
milestone. Python may generate evidence and certificates; Lean must certify them. This plan
replaces the "Plan in force" of `research/plan_review.md`. Integrity, git and documentation rules
are those of `CHARTER.md` and `AGENTS.md`.

## 1. Target

`PowerProducts/Main.lean`: `theorem power_products : PowerProductConjecture`, with
`#print axioms` showing only `propext`, `Classical.choice`, `Quot.sound`, checked by
`scripts/check.sh`. It is assembled from three ranges:

| Range | Means | Status |
|---|---|---|
| 3 ≤ n ≤ 1000 | stored certificates, kernel `decide` | **PROVEN** (`solution_of_le_1000`) |
| 1000 < n < N₀ | finite certificates (F) | open |
| n ≥ 2⁵⁶ + 42000 | general theorem (M1): `power_products_ge`, all in Lean | **PROVEN** (2026-12-05) |

## 2. Measured kernel budget (2026-12-05; decides the architecture)

* Kernel evaluation (`decide +kernel`) runs at about 2.5·10⁴ simple `Nat` recursion steps/s,
  1·10⁴ list-fold steps/s and 7·10³ `gcd` evaluations/s (`research/scratch/bench/`). GMP makes
  single operations on huge literals cheap; the cost is the number of reduction steps.
* A stored cube-gadget certificate costs about 1.6 s + 0.6 s per 1000 n to check and about 7 bytes
  per n to store (`research/lean_big_certificates.md`).

Consequences:
1. The Python per-n scans (n up to 7.9·10⁵) **cannot** be replayed in Lean. The ranges of
   (G) that rely on them must be replaced by interval checks (few thousand intervals) and the
   analytic tail.
2. Stored certificates for 1000 < n < 77170 would take about 20 CPU-days and about 20 GB.
   That is infeasible. At N₀ ≈ 3000–5000 the cost is a few CPU-hours and tens of MB, which is
   feasible.
3. **Critical path:** a general Lean argument with a small threshold N₀, or a much cheaper
   finite-range certificate. The Python-checked lemmas hold from 77170, but the construction
   itself works from about 6000 (class sweep) and the greedy variant from 1000.

### Measurements for the finite range (2026-12-05)

* The proof variant of the square construction (`ASSIGN = proof`, class scheme) succeeds from
  about n = 6000. It fails at 1500–4000 at the top-absorption step. Python needs about 0.1 s per n.
* A square-design certificate (`scripts/square_lean.py`, checked by `solution_of_sqCert`) at
  n = 3000: 749 gadgets, **6.5 s** kernel check, 67 KB (≈ 22 bytes per n).
* Hence for 1000 < n < 6000 (N₀ ≈ 6000): about 10 CPU-hours, and ≈ 400 MB as written. Planned
  compaction: Lean recomputes the bases from A, and only (e, p, q, flip) per gadget is stored,
  for about 50 MB.
* The per-n hypotheses of the general theorem must be cheap: computed from the period tables in
  O(#classes) kernel steps, not by running the construction. Target **N₀ ≈ 6000**.

## 3. Work packages

Lean code that is verified goes in `PowerProducts/`, and experiments in `research/scratch/`. Every
lemma is stated **parametrically**: an explicit inequality in A or n with explicit error terms.
That way it survives a change of thresholds or constants.

* **WP0 — skeleton.** `Main.lean`, assembling the final theorem from `solution_of_le_1000`,
  a finite-range theorem and a general theorem. Until those exist, it holds conditional
  theorems: hypotheses are explicit arguments, never `sorry`.
* **WP1 — design ⇒ solution.** A `Design n`: square gadgets (tile, rough k, exponent square,
  orientation), the core and the special pairs. Theorem: if the cells are a permutation of
  1..2n and the defect vector in ℤ⁴ is 0, then `Solution n`. This builds on `Square.lean`.
* **WP2 — bases (B).**
  * The hybrid tiling in Lean, with exact cover of the 7-smooth numbers: the finite JSON part by
    `decide`, the T0 part symbolically.
  * Φ(x) = 48⌊x/210⌋ + table, with |Φ(x) − 8x/35| ≤ 53/35 (`decide` over 210 residues).
  * The T0 ratio bounds: a finite check and the ×4/×9 induction (`t0_ratio_check.py`).
  * The capacity inequality (B3) as an explicit bound.
* **WP3 — exponent partition (E).**
  * Classes, the per-class pairing, the period tables RES/GAP/NXT/LAST/CNT (by `decide` over
    one period).
  * Lemma D, Lemma P (perturbations), the E1 partner lemma and its counting inequality.
  * Lemma H is done (`Holes.lean`).
* **WP4 — balance (Z).**
  * Lemmas C, R and Z* are done (`Complete.lean`).
  * Still to do: the D'Hondt window lemma, Lemma N (big squares), Lemma W (row loss), the
    (Zb) parity rank (by `decide`), and the (Z) counting inequality.
* **WP5 — intervals and tail.**
  * A Lean interval checker: exact rational arithmetic, kernel-evaluated over a few thousand
    A-intervals. It must be sound by proof, not by testing.
  * The analytic tail for large A, with explicit error terms, written down (see
    `research/scratch/AUDIT_proof.md` GAP 4) and then formalized.
* **WP6 — finite range.** Certificates for 1000 < n < N₀. They are stored, or better generated
  by a Lean-side deterministic construction with cheap checks, using bit-parallel GMP masks for
  the permutation (as `fastPermCheck` does).
* **R1 — threshold reduction (research, critical path).** Bring N₀ down to where WP6 is
  feasible. Options:
  * (a) exact instead of worst-case accounting in the square architecture;
  * (b) a formalization-friendly variant with larger margins, for example the cube
    architecture, which needs no (Z) step;
  * (c) a cheaper certificate format that raises the feasible N₀.
  A decision gate follows after the first measurements.

## 4. Order

1. Plan (this file), PROGRESS, log. Fold the proof review (`AUDIT_proof.md`) into
   `proof_draft.md`.
2. WP1 and WP2 tables (Φ, the T0 ratios, the tiling), because every route needs them. Start R1
   in parallel by measuring how low the per-n inequalities go with exact accounting, and what a
   Lean-generated certificate costs.
3. WP3 and WP4 lemmas in parametric form; WP5 checker; then the tail.
4. Fix N₀ (gate R1), then WP6. Then `Main.lean`.

Status values follow the charter: nothing counts as PROVEN until it compiles in `PowerProducts/`
and passes `scripts/check.sh`.

## 5. Milestone M1 (owner, 2026-12-05): Lean theorem for all sufficiently large n

**DONE 2026-12-05:** `PowerProducts/Large.lean`, `power_products_ge : ∀ n ≥ 2⁵⁶ + 42000`, and
`power_products_large`. Next phase: the finite range 1000 < n < 2⁵⁶ + 42000. Per-n certificates are
infeasible there (§2), so the gap must be closed by lowering the general theorem's threshold
(R1) — first by sharpening M1's polylog constants (`power_products_of_polylog A₀` takes any A₀),
then by exact accounting or a lower-threshold construction — down to N₀ ≈ 6000, where WP6
certificates are feasible.

Target: `theorem power_products_large : ∃ N₀, ∀ n ≥ N₀, Nonempty (Solution n)` with an explicit,
possibly huge, N₀. Finite-range work (WP6, R1) is deferred unless it is a dependency.

Since N₀ may be huge, every counting condition only has to hold asymptotically, with explicit
polylog error terms against linear main terms. The number of classes is
Ψ(A) ≤ (log₂ A + 1)⁴. That allows a **simplified construction designed for formalization**
(design M1; to be validated in Python before formalizing each step):

**(B) bases**: unchanged (tiling, gadgets by max cell, core, parity swap). Already largely in Lean.

**(E) exponent squares**, aiming for few square *shapes* (p, q):
1. Each class s ≥ 2, an interval of rough indices [i0, i1), is cut into chunks of 96 indices.
   In a chunk, pair i ↔ i + 48 (difference 210s), and join pairs (i, i+48), (i+1, i+49) into a
   square of shape (210s, s·g_i), g_i ∈ {2, …, 10}. Leftover ≤ 95 per class, so
   |S| = O(Ψ(A)) = polylog.
2. Parity padding from I, then pair S consecutively by parity. D ≤ 0.401A by Lemma D (T0 ratios,
   PROVEN).
3. E1 partners (o, o + D) from isolated rough cells (the rough class = rough numbers in (A/6, A]).
   Capacity 15⌊(M − α − D)/210⌋ ≈ 0.03A against 12·polylog.
4. Rough class minus partners: rows mod 210 → pairs of difference 210 (420 across a hole) →
   squares of shape (210, Δ), Δ ≤ 210 mostly. Row tops (T cells) near M.
5. Top interval I = (M, N − j] minus ≤ 3 holes: T partner pairs plus Lemma H (PROVEN); blocks of
   shape (1, 2).

**(Z) balance by exact cancellation plus an absorber** (replaces D'Hondt, Lemma N and Lemma W
bookkeeping):
* Two gadgets of the same type (u, v), given squares of the same shape with opposite
  orientation, cancel exactly: their defects are ±(p·u + q·v).
* All gadgets except an *absorber* W are grouped into such cancelling pairs. A non-absorber type
  with an odd count leaves one gadget, which gets a block (defect ≤ 2 per direction). Shape
  families with an odd count leave one square each (polylog many); these go to W.
* W ⊂ all-basis (AB) types (e1,e2), (d5,e1), (d7,e1). It receives ≥ 210 blocks per basis
  direction, about N/210 squares of shape (210, ·) for each of e1, e2, d5 (d7 receives only
  small coefficients), and all irregular squares (E1 partners, T, Lemma H extras, odd-family
  leftovers).
* Signs on W: Lemma C (completeness: Σ small coefficients ≥ N > max) and Lemma Z* (PROVEN) cancel
  the small leftover target. Parity: the three AB types have even-weight parity vectors (rank 3)
  plus one type with an odd-weight vector (e.g. tile 21, 24, 28, 32), so ≤ 4 block orientations
  fix parity.
* Counting (constant-factor margins against polylog errors):
  * #rough-row 210-squares ≈ 0.048A ≥ 3N/210 ≈ 0.03A;
  * #AB gadgets ≈ 0.074A + T0 gadgets ≥ |W|;
  * (d7, e1) gadgets are needed only for blocks.

**Superseded detail (2026-12-05, later):** the M1 construction and its complete proof are now in
`research/asymptotic_proof.md` (singletons get a near rough cell plus a partner pair on top, so no
Lemma D / E1 counting; the absorber takes all row squares; Lemma Z is abstract). Threshold with
crude bounds: A₀ ≈ 3·10¹¹ (4.9·10⁹ with refinement (R)). Its §7 table is the Lean to-do list.

**Lean order for M1:**
1. Z-large abstract lemma (cancelling pairs + absorber), on top of Lemmas C and Z*.
2. E pieces: chunk scheme on index intervals; rows with isolated holes; E1 partner existence;
   Lemma D; top interval (Lemma H + T partners).
3. Explicit asymptotic counting (Ψ bound, Φ bounds, capacity), giving a concrete N₀.
4. Assembly: `power_products_large`.
