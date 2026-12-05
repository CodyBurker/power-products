# Audit: period tables and Lemma P (Pd) (2026-12-05)

Scope:
- the period tables and helpers in `singleton_count.py`: RES, GAP, GAPS, CNT/`count_idx`,
  LAST/`top_pair_index`, `rho`, `classes`, `singletons`, `singleton_positions`;
- the tables and bound in `z_check.py`: L, NXT, `_count_big`, `nbig_bound`;
- Lemma P item (Pd) of `research/proof_draft.md`.

Files were read at HEAD 8c8e70b. Items already fixed after `AUDIT_checkers.md` are not repeated.

Method:
- Everything was re-derived from first principles:
  - a sieve of 7-rough numbers up to 2.52·10⁶;
  - my own tile map, built from `hybrid_S1000.json` plus the T0 rule;
  - my own enumeration of gadgets with max cell ≤ A, from which the ideal E ∩ [1, A] follows;
  - my own consecutive pairing and merged grouping.
- These were compared with the scripts' values.
- For (Pd), the real construction was instrumented. A hook in `class_scheme.class_scheme`
  captured E with PAIRING='class', ASSIGN='proof' and PROOF=True. Synthetic worst-case
  perturbations of single classes were also run.
- The scripts are in the session scratchpad and are not committed: `t1_tables.py`, `ideal.py`,
  `t2_ideal.py`, `real.py`, `batch.py`, `synth.py`, `synth2.py`, `zdelta.py`, `zscan.py`.

Severity: **BUG** means a checked inequality does not imply the code succeeds. **GAP** means
the stated argument is incomplete, even if the number happens to be right. **NIT** means
harmless as it stands.

---

1. **GAP: the (Pd) argument "≤ 5 per cell, ≤ 80 in all" misses four kinds of uncovered lower
   pairs. The constant 80 is still a valid bound once the cells are counted by type.**

   Locations:
   - `research/proof_draft.md:52-56` (P1/P2) and `:71-78` (Pd);
   - `z_check.py:32` and `:124-127`;
   - `grid_check.py:72`.

   What the text claims: above a perturbed cell the class may switch phase. Both phases are
   counted for the perturbed classes. At each switch, ≤ 1 pair per gap g ∈ GAPS is unbounded,
   so ≤ 5 per cell.

   The Lemma-N quantity is a lower pair a whose span is not certified ≤ X by
   - the both-phase table count, or
   - the ideal-phase `last` test.

   Four kinds of such pairs are not in that argument:
   - **(a) Crossing pair of a deletion.**
     - Deleting the cell at index j ≡ 1 − par creates the pair (ρ_{j−1}, ρ_{j+1}). Its gap is
       g′ = GAP[j−1] + GAP[j], which can be 12, 14, 16 and so on, outside GAPS.
     - It has no next g′-pair in its class, so its span is bounded only by M − 1 − d − a.
     - It is not "one of the 5 gaps".
     - Concrete case: n = 100000 (A = 190740, X = 4000), class s = 8 (i0 = 4360, even phase).
       Delete the cell 153848 (index 4395). This produces 3 potential-big pairs, while the
       checker's allowance for the class is one = both = last = 0:
       - the crossing pair 153784 (gap 14);
       - the last 8-pair 153592 and the last 10-pair 152888 below the switch. The odd phase has
         no 8- or 10-pairs at all (NXT[1][8] = NXT[1][10] = []), so neither has a next pair.
   - **(b) Bottom insertion (P1) is never "the lowest k of K_s".**
     - k₀ = A / max τ(s) is exactly ρ_{i0−1} (since i0 = Φ(A // max τ)). So every (P1) class
       switches phase as a whole.
     - The new pair (ρ_{i0−1}, ρ_{i0}) starts outside [i0, i1). Neither phase count of
       `nbig_bound` covers it.
   - **(c) Top insertion (P3).** If the class was odd, the new top pair starts at i1 − 1. Its
     span is bounded only by M − 1 − d − a (it is the last pair for its gap). The proof does
     not mention this case.
   - **(d) Last pairs after a switch.**
     - After a switch, the top segment of the class is in phase 1 − par.
     - `last` is evaluated only for the ideal phase (`z_check.py:118-120`).
     - In the other phase, a last g-pair can be big and uncovered only if its table-next
       index is the class's top index (or the index just above it, when a hole lies there).
       So this adds ≤ 1 (≤ 2) per class.

   Correct accounting:
   - Kinds of cells:
     - ≤ 3 bottom insertions. The removed gadget's max cell forms the new 1-element class {A}
       (s = max τ, K_s = ∅), and its rough cell, if any, is not in a class.
     - ≤ 3 deletions. Lemma P says "≤ 4 cells", but the new gadget's max cell is > A, so ≤ 3
       of its cells are ≤ A.
     - ≤ 7 top insertions. No two cells of one gadget lie within A/225 of each other
       (max over the finite tiles of t_j/(t_j − t_i) = 225), so M ≤ A + 9.
   - Uncovered pairs per cell:
     - a deletion gives ≤ 5 (last pair below the switch, per gap) + 1 (crossing pair) + 2
       (case d) = 8;
     - a bottom insertion gives ≤ 1 (case b) + 2 (case d) = 3;
     - a top insertion gives ≤ 1 (case c) + 1 (case d) = 2.

     Classes 2 and 3 can receive two top insertions each. Those pairs start within 30 of A,
     so their span is ≤ 38 < X.
   - Total ≤ 3·8 + 3·3 + 7·2 = **47 ≤ 80**.
   - The "16 largest both − one" covers the ≤ 13 perturbed classes in `sc.classes`; only ≤ 6
     of them can switch phase.

   So `nbig_bound` is a valid bound. `grid_check` is also valid: it counts both phases and
   `last` for every class, plus 80.

   Empirical checks:
   - Real construction at 60 random n in [66000, 400000], 35 of them with a parity swap and
     7 to 14 perturbed cells:
     - no perturbed class exceeds one + last + (both − one);
     - no unperturbed class exceeds one + last;
     - the total positive excess over one + last is ≤ 27, against a perturbation allowance of
       589 to 890.
   - Synthetic single deletions at every position of every class with ≤ 4000 elements, at
     n ∈ {70030, 80000, 100000, 140000, 240428}, together with bottom, bottom + deletion and
     top insertions: the residual beyond both + last is ≤ 3 per cell. These are the
     mechanisms (a) and (d) shown in the concrete case above.

   **Fix (text only):**
   - Replace the last two sentences of (Pd) with the per-type tally above.
   - Correct (P1): k₀ = ρ_{i0−1}, always just below K_s.
   - Correct (P2): ≤ 3 cells ≤ A.
   - Line 248 (Lemma N) still says "A − a > X". The code uses the correct A + 8 − s·ρ(it) > X
     (b + d ≤ M − 1 ≤ A + 8), and the text should say the same.

2. **NIT (fragility): (Z) at the threshold n = 70030 has a margin of 2 squares.**
   - Location: `z_check.py:190-229`.
   - `check(70030)` passes with s210(e1)/N = 1.00007.
   - Adding 2 to `nbig_bound` makes it fail at n = 70030 and 70031. With +25 it fails with
     `s210 (1,0,0,0) 139440 < 140060`. With +90 it fails at 70100, and with +200 at 72000.
   - Consequences:
     - Any later correction to any term of the big-square bound moves the "Z from 70030"
       threshold.
     - The overall threshold is set by (E1) at 77170. There, (Z) is robust: an exhaustive
       scan of n ∈ [77170, 130000] with the nbig bound +90 finds 0 failures, worst margin
       1.0353 at n = 79209.
     - Baseline [70030, 77169] with +0: 0 failures, worst margin 1.0000286 at n = 70033.
   - Fix: state the combined threshold as max(Z, E1) = 77170 in `proof_draft.md` §5. Do not
     rely on (Z) below about 72000 without noting the margin.

3. **NIT: `top_pair_index` returns a spurious index for empty patterns.**
   - Location: `singleton_count.py:141-149`.
   - For par = 1 and d ∈ {8, 10}, no index in the period has that parity and gap. LAST is then
     −1 everywhere, and the fallback returns 96(q − 1) − 1, which is not a d-pair.
     - Example: `top_pair_index(1, 8, 1000, 1200)` = 1055, where GAP = 2. The right answer is
       None.
   - It is harmless in every current caller:
     - `singleton_positions` calls it only when `count_idx > 0`;
     - in `z_check.nbig_bound:118` and `grid_check.py:65` the true contribution of an empty
       pattern is 0, and the spurious index can only add to `last`.
   - On non-empty patterns it agrees with brute force on 100000 random ranges.
   - Fix: return None when `LAST[par][d][95] == -1`.

4. **NIT: the table `z_check.L` is computed but never used.**
   - Location: `z_check.py:52-61`.
   - Its values are correct: the maximal cyclic next-distance per (parity, gap), checked
     against brute force.
   - Delete it, or use it where the text refers to "L".

## Checked and sound

All of the following were checked against independent brute force.

**Tables and helpers**
- RES, GAP and GAPS = {2, 4, 6, 8, 10}.
- `rho(i)` for every i < 575998.
- `cc.phi` at 25000 points.
- `count_idx`: 200000 random (par, d, lo, hi), including empty, tiny, cross-period and long
  ranges; 0 mismatches.
- `top_pair_index` on non-empty patterns: 0 mismatches.
- NXT: for each of the 10 (parity, gap) patterns, the multiset equals the brute-force multiset
  of next same-parity same-gap k-distances per period. Index parity is preserved, since 48 is
  even. Phase 1 has no 8- or 10-pairs.
- `_count_big` is never below the brute-force count of g-pairs (parity, range) whose next
  same-pattern g-pair is farther than t. Tested on 100000 random cases with t ∈ [0, 250] and
  ranges up to 25000; the maximum overcount is 10. The "(full periods + 1) × per-period"
  argument is correct: each over-distance pair is one residue mod 48.
- The X // s threshold: s·dist > X ⇔ dist > ⌊X/s⌋.

**Tiling and classes**
- The tile map (JSON tiles plus T0 {b, 2b, 3b, 6b} for b = 4^a 9^b 5^c 7^d > 1000) is an exact
  cover of the 7-smooth numbers ≤ 3·10⁶. `sc.tile_max` agrees on all of them.
- `sc.classes(A)` equals the classes of the brute-force ideal E ∩ [1, A] (gadgets with max
  cell ≤ A removed) for 8 values of A:
  - A(n) for n = 70030, 80000 and 100000;
  - A = 10007, 23456, 54321, 77777 and 99991.
- On the same 8 values, `singletons(A)` (|S|, odd classes, leftover differences) and
  `singleton_positions(A)` equal the brute-force pairing and grouping.

**Lemma N on the ideal configuration**
- At all 8 A: actual big class squares ≤ Lemma-N potential ≤ `cls + last`.
  - Example at A = 190740: 425 ≤ 1334 ≤ 2093.
- Per class, potential ≤ one + last for every unperturbed class, also in the 60 real
  constructions.

**Real construction**
- Without a swap, E ∩ [1, M) is exactly the ideal set (0 perturbed cells). This confirms the
  core exclusion and A.
- With a swap:
  - the perturbed cells are exactly those (P1)-(P3) describe;
  - M − A ∈ {1, 3, 5, 7, 9}, consistent with M ≤ A + 9 and the `A + 8` in `last`.
