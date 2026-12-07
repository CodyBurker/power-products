# L2 log: residue classes of the binary design

Branch `exp/binary-residues`, directory `research/binary_residues/`.
Labels: CONJ, TESTED (range), PAPER, LEAN (file, theorem, axioms).
Check: `cd /home/user/power-products && lake env lean <ABS>/research/binary_residues/Residues.lean`.

## 2026-12-06 20:35 UTC — analysis of the four classes (PAPER)

N = 2n, column k (odd) = {k·2^i ≤ N}, B₀ = cells of the columns with ≥ 3 cells = {x : 4·odd(x) ≤ N},
|B₀| = n + δ, δ = 0, −1, +1, 0 for n ≡ 0, 1, 2, 3 (mod 4) (E1's R1; LEAN on `exp/paper`,
`BaseCount.lean`, `card_B0_mod4`).

* **What is forced.** Under (Z) a column with ≤ 2 cells carries no base, so the bases lie in B₀.
  Lowering the base count is free (column 1 is exempt from (Z): any of its cells may become an
  exponent). Raising it needs a base y outside B₀: odd(y) = k > N/4, column k has ≤ 2 cells and
  cannot satisfy (Z) alone, so k must be multiplicatively dependent on the odd parts of other
  bases. Hence no base set makes the four classes uniform inside the scheme:
  n ≡ 0, 3: B₀; n ≡ 2: B₀ \ {1}; n ≡ 1: B₀ ∪ {one outside base}.
* **Alternatives examined for n ≡ 1** (PAPER):
  - two cells {k, 2k} of a short column: f(k) = −f(2k) means the same exponent twice. Dead.
  - {k, 2k, 3k}, k odd in (N/4, N/3]: +3 bases, a 3-adic ghost into column 3 remains. Worse.
  - E1's 3j: +1 base, two ghost columns (3 and j), 7 special exponents e, e+2, …, e+18, a
    defect to absorb.
  - 3^m (m = ⌊log₃N⌋): one ghost column, but the multiplier m depends on N. Ugly.
  - exact triples up to powers of 2, e.g. (8k)^{2e}(27k)^{e} = (12k)^{3e}: +1 base, two columns
    lose a cell.
  - **square pair (a²)^e = a^{2e}**: a odd, N/4 < a² ≤ N; +1 base a², partner = cell 0 of column
    a; exponents e (odd, N/4 < e ≤ N/2) and 2e. Exact identity: defect 0, no flip, no ghost
    sums, one column one cell shorter. 2 bases + 2 exponents is the minimum possible (a single
    pair cannot balance). **Chosen.**
* **Best instance**: a = 3b, e = 3b², b odd, 3N/4 < 9b² ≤ N. Then {9b² | 3b², 6b²} is E1's T1
  triple {3a' | a', 2a'} at a' = 3b². Its top becomes the extra base and its other two members
  are the gadget's exponents: T1 stays homogeneous, no hole in the exponent set; the only change
  of demand is that column 3b has one cell fewer. b exists for N ≥ 2003.

Reported to main; adopted (interface v2 of `research/binary_final/Obligations.lean`:
`isBase … || (n % 4 == 1 && x == j * j)`, `colStart = 1` on column j, exponents `[e, 2e]`,
`ghost : j ∈ colKeys n ∧ 2n < 4(j·j) ∧ j·j ≤ 2n`).

## 2026-12-06 21:10 UTC — Lean: gadget and choice function (LEAN)

`Residues.lean` (axioms of every theorem below: propext, Classical.choice, Quot.sound; `sqItem_valid`
propext only):
* `oddPart_of_odd`, `oddPart_even`, `oddPart_two_mul`, `oddPart_mul_two_pow`, `exists_oddPart_mul`,
  `oddPart_le`.
* `mul_pow_le_iff`: 0 < k ≤ 2n → (k·2^i ≤ 2n ↔ i < colLen n k).
* `isExp n x` (x odd ∧ n < 2x, or x ≡ 2 mod 4 ∧ n < x) and `base_iff_not_isExp`:
  1 ≤ x ≤ 2n → (4·oddPart x ≤ 2n ↔ isExp n x = false).
* `sq_gadget`: prodPow [(j*j, e)] = prodPow [(j, 2*e)]; `sqItem j e := ⟨[(j*j, e)], [(j, 2*e)], 0, 0⟩`,
  `sqItem_valid`, `sqItem_size` (= 0), `sqItem_valid'` (cell written `j * 2^0`).
* `bOf n` = largest odd b with 9b² ≤ 2n (via `Nat.sqrt (2n/9)`), `jOf n = 3·bOf n`,
  `eOf n = 3·(bOf n)²`. `#eval`: bOf 4096 = 29, jOf = 87, eOf = 2523.
* `bOf_spec` (n ≥ 4096): b odd, b ≥ 29, 9b² ≤ 2n, 3·(2n) < 4·9b².
* `gadget_spec` (n ≥ 4096): jOf n ∈ colKeys n, odd; j² ≤ 2n < 4j²; e odd, 2n < 4e, 3e ≤ 2n;
  j² = 3e; 2n < 4·oddPart(j²).
* `ghost_field`: the v2 `LayoutOK.ghost` conjunction for `L.j = jOf n`.
* `gadget_exps`: isExp n e, isExp n (2e), isExp n (j²), all three distinct, 1 ≤ e, 2e ≤ 2n.
* `colLen_jOf`: 7 ≤ colLen n (jOf n).

Dropped by instruction of main (owned elsewhere): O1_baseEnum and `length_expList` (X,
`exp/binary-cover`), base count (P, `exp/paper` `card_B0_mod4`).

## 2026-12-06 ~21:45 UTC — second root; Demand.lean started; QUOTA PAUSE

* LEAN `Residues.lean` (checked clean): `pOf n` (Design L's root, largest odd p with p² ≤ 5N/8),
  `pOf_spec`, `ghost_field_pOf`; general `ghost_field_of` (any odd j ≥ 3 with 4j ≤ N,
  N/4 < j² ≤ N) and `isExp_pair` (odd e in (N/4, N/2] ⇒ e, 2e are exponents). Standard axioms.
* `Demand.lean` (new; task from main: demand side of `PartitionOK`, exp/binary-final 1fa1262):
  - §2 LEAN (checked, standard axioms): `ruleE1` (uniform.py: 3→[3], 4→[4], 5→[5]; L ≥ 6 by
    L mod 4: 0 quads; 1 → 3, 6, quads; 2 → 6, quads; 3 → 3, quads), `ruleL` (Design L: head
    4, 5, 6, 3 by L mod 4, then quads), `ruleE1_sum`, `ruleL_sum`, `ruleE1_mem`, `ruleL_mem`,
    `cStart n j k` (= `colStart n P.frame k`), `freeLen`, `demandOf`, `demandE1`, `demandL`,
    `len_of_rule`, `len_demandE1`, `len_demandL` (hypothesis: n % 4 = 1 → 4 ≤ colLen n j).
  - §1 census **NOT YET LEAN**: `census`, `census_ge`, `census_three` elaborated except for one
    error in the helper `div_pow_le_half` (wrong named argument of `Nat.div_le_div_left`). A fix
    (`(a := 2 * n)` plus rewriting `2 ^ 2`) was committed WITHOUT a re-check because of the pause.

## RESUME (after 01:10 UTC)

1. Re-check `Demand.lean`:
   `cd /home/user/power-products && lake env lean <ABS>/research/binary_residues/Demand.lean`;
   repair `div_pow_le_half` if needed (goal: 3 ≤ L → 2n / 2^(L−1) ≤ n / 2). The three census
   theorems must then print standard axioms (no `sorryAx`).
2. §3 demand multiset (not started), for `dem := demandE1 n j`:
   `(colKeys n).flatMap dem ~ replicate c3 3 ++ replicate c4 4 ++ replicate c5 5 ++ replicate c6 6`
   with `c_a := ((colKeys n).flatMap dem).count a` (generic lemma: a list with entries in
   {3,4,5,6} is a permutation of its replicate form; entries by `ruleE1_mem`); then the fibre
   formula `c_a = Σ_{L ≤ log₂(2n)+1} #{k : freeLen n j k = L} · count a (rule L)` via `census`
   (class n ≡ 1: one column moves from fibre colLen n j to colLen n j − 1); linear bounds from
   the exact tail count `census_ge` (#{L ≥ L0} = (N/2^(L0−1) + 1)/2 − 1), e.g. for ruleE1:
   census(3) ≤ c3 ≤ census(3) + #{L ≥ 7}.
3. If the design freeze changed the column rule, only the rule definition changes (§1 is
   rule-independent). If E1L (exp/binary-e1layout) defined its own demand function, adopt it.
4. Report to main when §1 and §2 are LEAN.

## 2026-12-07 01:30 UTC — resumed: census verified, Design L root and counts (LEAN)

Design L (exp/binary-design, DESIGN.md) is the target. All of the following checked with
`lake env lean`; every `#print axioms` shows propext, Classical.choice, Quot.sound only
(`cntM_eq`: propext, Quot.sound). No `sorryAx` anywhere in `Residues.lean` or `Demand.lean`.

* `Demand.lean` §1 census is LEAN (the unverified fix of `div_pow_le_half` was correct):
  `census`, `census_ge`, `census_three`.
* `Residues.lean`: `pL n` (Design L v4 root: s = Nat.sqrt (87·(2n)/128), p = s if odd else s−1),
  `pL_spec'` (odd, ≥ 73, 81N + 16·128 ≤ 128p² ≤ 87N), `pL_spec` (with `Odd`), `ghost_field_pL`
  (v2 ghost field, 2n < 4·oddPart p², isExp n p²), `colLen_pL` (≥ 7). Note: `pOf` (√(5N/8)) was
  the root of the first verify.py; v4 uses `pL` because (N/2, 5N/8] is occupied.
* `Demand.lean` §3 (Design L counts, by free length `freeLen n j k`; hypothesis for n ≡ 1:
  `7 ≤ colLen n j`, which `colLen_pL` supplies):
  - defs `cntT`, `cntF`, `cntH`, `cntM` (filter lengths for free length ≡ 3, ≡ 1, ≡ 2 mod 4, odd),
    `quadsL`, `cntQ`;
  - `cntM_eq : cntM = cntT + cntF`;
  - `cntT_ge : 2n ≤ 16 (T + 2)` (T ≥ N/16 − 2);
  - `cntM_bounds : 5·2n ≤ 64 (m + 2) ∧ 128 m ≤ 11·2n + 4·128` (5N/64 − 2 ≤ m ≤ 11N/128 + 4);
  - `cntF_le : 512 F ≤ 9·2n + 3·512`; `cntH_le : 1024 H ≤ 9·2n + 3·1024`;
    all for n ≥ 4096 — exactly DESIGN.md §3's constants;
  - `demandL_perm : (colKeys n).flatMap (demandL n j) ~ replicate T 3 ++ replicate F 5 ++
    replicate H 6 ++ replicate Q 4` (no hypotheses);
  - helpers `census_vals`, `countP_le_of_imp3`, `countP_add_le`, `count_ruleL`, `freeLen_cases`,
    `nodup_colKeys`;
  - `demandL_cells` (hyp. n%4=1 → 4 ≤ colLen n j): 3T + 5F + 6H + 4Q = Σ_{k ∈ colKeys} freeLen;
  - `sum_freeLen` (hyp. n%4=1 → j ∈ colKeys n): Σ freeLen + [n ≡ 1 mod 4] = Σ colLen.

  - `cntF_pos` (F ≥ 1); `designL_counts`: C1–C5 of exp/binary-design PROOF.md §2 over ℤ in the
    exact shape of the hypotheses of `DesignL.ineqs` (B's `Ineq.lean`), with c = 2n/32 (C1's lower
    bound with −2, stronger than B's −3); `designL_ineqs`: I1–I6 with no count hypotheses
    (N = 2n, m = cntM, F = cntF, H = cntH, c = 2n/32, a = m − c). This discharges the count
    hypotheses that `Ineq.lean` left as PAPER.

* `Residues.lean` §5 (for Design L's Count, PROOF.md §6; all LEAN, standard axioms):
  - `countP_isExp`, `count_B0`: #{x ∈ [1, 2n] : 4·oddPart x ≤ 2n} + (n+1)/2 = n + 2((n+2)/4)
    (base count in the Obligations vocabulary, list form; = n, n−1, n+1, n by class);
  - `O1_baseEnum` (def, verbatim) and `total_cells (h1 : O1_baseEnum) (hn : 2 ≤ n) :
    Σ_{k ∈ colKeys} colLen n k + colLen n 1 + (n+1)/2 = n + 2((n+2)/4)`; `total_cells_mod4`.
    O1 is a hypothesis (X's `O1_baseEnum_proof` discharges it at integration).
  Together with `sum_freeLen` and `demandL_cells`:
  3T + 5F + 6H + 4Q + colLen n 1 = n + δ − [n ≡ 1 mod 4] (statement not yet combined in Lean;
  it is `omega` from the three once they sit in one file).

* `Demand.lean`, added 01:35 UTC (LEAN, standard axioms):
  - `designL_cell_count (htot) (hj : n%4=1 → j ∈ colKeys n ∧ 4 ≤ colLen n j)`:
    3T + 5F + 6H + 4Q + colLen n 1 + [n ≡ 1] + (n+1)/2 = n + 2((n+2)/4), where `htot` is the
    conclusion of `Residues.total_cells` (passed as a hypothesis: files cannot import each other);
  - `colLen_one`: n ≥ 4096 → 14 ≤ colLen n 1 ∧ 512·colLen n 1 ≤ 2n (PROOF.md §5 (T), (J)).

## 2026-12-07 ≈01:28 UTC (time approximate) — B's Ineq.lean discharged: chains, (T), Lemma 5 (LEAN)

`Demand.lean` §4, vocabulary of `binary_final/DesignL.lean` (defs `sig`, `tau`, `pD`, `gad`,
`leff`, `mD`, `FD`, `HD`, `cD`, `aD`, `x0` copied verbatim). Only hypothesis: `4096 ≤ n`.
Natural-number statements written with additions. File checks clean, standard axioms.
* `pD_spec` (copy of `pL_spec'`), `pD_col` (64p ≤ N, p ∈ colKeys n, 7 ≤ colLen n p);
  bridges `leff_eq`, `mD_eq`, `FD_eq`, `HD_eq` (to `freeLen`, `cntM`, `cntF`, `cntH` at j = pD n).
* `designL_counts_D`: ∃ T, m = T + F ∧ C1–C4 for `mD`, `FD`, `HD`.
* `designL_ineqs_D`: cD ≤ mD and I1–I6 for `aD`, `cD`, `FD`, `HD`.
* `sig_tau_bounds`: N < 4σ ≤ N + 8, N − 2 ≤ 2τ ≤ N, σ and τ odd.
* `designL_chains`: the five conclusions of B's `DesignL.chains` with ε = `gad n`.
* `tierT_core` (verbatim copy of B's `DesignL.tierT`), `designL_tierT` (ℤ),
  `designL_tierT_nat`: (colLen n 1 − 1)·2n ≤ 4·cD·(cD − 1).
* `designL_psq`: p odd, p ≥ 73, 4p ≤ N, 81N + 2048 ≤ 128p² ≤ 87N,
  τ + 2c + 4F + 2 < p² and p² + 3 < x0 (p² strictly inside M′).

* Added ≈01:34 UTC (LEAN, standard axioms), still `Demand.lean` §4:
  - `demandOfD`, `qNeed` (verbatim copies of `DesignL.demandOf`, `DesignL.qNeed`),
    `demandOfD_eq : demandOfD L = ruleL L`, `qNeed_eq : qNeed n = cntQ n (pD n)`;
  - `designL_demand_perm (n)`: (colKeys n).flatMap (fun k => demandOfD (leff n k)) ~
    replicate F 5 ++ replicate H 6 ++ replicate (m − F) 3 ++ replicate qNeed 4 — the right-hand
    side of `PartitionOK.sizesMatch` in the order of `DesignL.atoms`; no hypotheses;
  - `designL_len (hn)`: the columns half of `PartitionOK.len` for `designL`;
  - `designL_cell_count_D (hn) (htot)`: 3(m−F) + 5F + 6H + 4·qNeed + colLen n 1 + gad n + (n+1)/2
    = n + 2((n+2)/4).

## 2026-12-07 01:40 UTC — Design L: ghost, junk bound (J), eights count (K), (K′) (LEAN)

`Demand.lean` §4 end and §5, vocabulary of `binary_final/DesignL.lean` (run-cutting definitions
`SignedGroup`, `loose`, `xi`, `x1`, `hole`, `runs`, `runCount`, `runRest`, `runSpare`, `runJunk`,
`pairUp`, `spares`, `junkRaw` copied verbatim from exp/binary-final d61bb27). The file checks
clean; every theorem below has axioms within `propext`, `Classical.choice`, `Quot.sound`.

* `designL_ghost (hn : 4096 ≤ n)`: pD n ∈ colKeys n ∧ 2n < 4·(pD n)² ∧ (pD n)² ≤ 2n
  (the `ghost` field for j = pD n: p is a column key and p² is an exponent of B₀'s complement).
* (J) `designL_junk_le (n)`: (junkRaw n).length ≤ 12, no hypothesis. Count: [n ≡ 2] + gad n ≤ 1,
  hole 1, one single per run (6 + gad n runs), 2 + 2 cells from odd spare pairs of step 2 and 4;
  total ≤ 1 + 1 + 6 + 4 = 12 (uses [n ≡ 2] and ε exclusive).
  `designL_J (hn)`: (junkRaw n).length + 2 ≤ colLen n 1 (with `colLen_one`: 14 ≤ colLen n 1).
* (K) `K8 n` := Σ over the step-2 runs of `runCount r / 4` (number of block quads of odd numbers,
  each of size 8 by A's `quads_defect`); `K8_ge`: the quads of R2, U, M″ alone are ≤ K8;
  `designL_K (hn)`: 4·cD n + 2·colLen n 1 ≤ 8·K8 n + 8. Proof: `omega` on the three run counts
  with `designL_counts_D`, `sig_tau_bounds`, `colLen_one` (512·L₁ ≤ N). This is PROOF.md §5 (K)
  with the room that (K′) needs.
* (K′) `designL_K' (hn) (hs : 4·s ≤ colLen n 1)`: 4·cD n ≤ 8·(K8 n − s) + 8 ∧
  16 ≤ 8 + 8·(K8 n − s) ∧ 8 ≤ 4·1 + 4: the three `chain` inequalities of `LayoutOK` for m = 1 and
  levels [(K₈′, 8), (K₁₆′, 16), (c′, 4c)] when s block quads are dissolved into column 1.
* `K8_eq (f) (n)`: the list obtained by `flatMap`ping `(List.range (runCount r / 4)).map (f r)`
  over the step-2 runs has length K8 n; with f r t = quad (r.1 + 4·r.2.2·t) r.2.2 this is the
  number of step-2 groups in A's `quads n` (`quad` is not copied here).

* Run cutting conserves elements (step towards the supply count), LEAN, standard axioms:
  `run_conservation`: 4·(runCount r / 4) + 2·|runSpare r| + |runJunk r| = runCount r;
  `pairUp_conservation`: 4·|(pairUp d l).1| + |(pairUp d l).2| = 2·|l|; `runs_step` (every run
  has step 2 or 4); `designL_cut (n)` and `designL_cut_junk (n)`:
  4·Σ_runs (runCount r / 4) + 4·(|pairUp 2 …|.1 + |pairUp 4 …|.1) + |junkRaw n|
  = Σ_runs runCount r + 1 + [n ≡ 2], i.e. 4·(|quads| + |looses|) + |junkRaw| = free elements
  + hole + ζ. No hypothesis on n.

## RESUME / next steps (written 2026-12-07 01:43 UTC)

State: `Residues.lean` and `Demand.lean` check clean one file at a time
(`lake env lean research/binary_residues/<File>.lean` from the repository root); no `sorry`;
nothing half-done in either file. Branch `exp/binary-residues`, directory
`research/binary_residues/`. All Design L results need only `4096 ≤ n`.

What a successor should do, in order:
1. Integration (agent A, `research/binary_final/`): research files cannot import each other, so
   either move `Demand.lean` §4–§5 next to `DesignL.lean` or copy the theorems. The copied
   definitions agree verbatim with `DesignL.lean` at d61bb27; re-diff if A changes them
   (in particular `runs`: K8_ge and runs_length depend on its exact shape).
2. `PartitionOK.len`, junk half (`start1 n + (junk1 n).length = colLen n 1`): NOT done. With
   `designL_cut_junk` what remains is Σ_runs runCount r in closed form (the six or seven run
   lengths plus the atoms and coins cover the exponents: PROOF.md §6 Count, Lemma 3). It needs
   the supply count: 3·|triples| + 3·|ctrs| + 5·|fives| + 6·|sixes| + 4·|allq| + |junkRaw|
   = number of exponents − gad n, i.e. PROOF.md §6 "Count" plus Lemma 3 (coverage
   cardinalities). With that, `designL_cell_count_D` gives
   (junkRaw n).length + 4·((allq n).length − qNeed n) + start1 n = colLen n 1, and hence
   s := (allq n).length − qNeed n satisfies 4·s ≤ colLen n 1, the hypothesis of `designL_K'`.
   It also needs qNeed n ≤ (allq n).length (enough quads): PAPER in PROOF.md, not in Lean.
3. Bridging (K′) to `bankLv`: A's `designL0` gives the columns `(allq n).take (qNeed n)` and
   dissolves `(allq n).drop (qNeed n)`; the dropped groups are a suffix of `quads n` (first M′,
   then M″, W′, …), so the eights kept number ≥ K8 n − s. To be shown in Lean: the number of
   groups of size 8 in `designL n` is K₈′ with K8 n − s ≤ K₈′ (use `K8_eq`, `quads_defect`, and
   note that a loose quad or coin may also have size 8: coins have sizes 1, 2, 4; loose quads
   have defect A − B + 2d and must be counted wherever they land).
4. `sizesMatch`, supply half: (atoms ++ taken quads).map length ~ the right-hand side of
   `designL_demand_perm`; needs |fives| = FD, |sixes| = HD, |ctrs| + |triples| = mD − FD
   (definitional via `List.length_map`, `List.length_range` if `triples` has aD entries:
   aD + cD = mD by `designL_ineqs_D`'s cD ≤ mD) and item 2's qNeed ≤ |allq|.
5. `total_cells` (Residues.lean) is conditional on `O1_baseEnum`: instantiate with X's
   `O1_baseEnum_proof` (exp/binary-cover) and pass the result as `htot` to
   `designL_cell_count_D`.
6. Not needed by Design L v4 (kept as alternatives): `ruleE1`, `demandE1`, `bOf`/`jOf`/`eOf`
   (E1's design, a = 3b), `pOf` (first verifier's root √(5N/8)).

Dead ends: `decide` cannot evaluate `Nat.sqrt` in the kernel (`bOf 4096 = 29` by `decide` fails);
use `#eval`, or `Nat.eq_sqrt` if a kernel proof of a specific value is ever needed.
`unfold a b at h ⊢` fails if `a` does not occur in every location: unfold per location.

### Final state at wrap-up (2026-12-07 01:45 UTC, coordinator's early stop)

Exact Lean statements of (J) and (K) (`Demand.lean` §5, LEAN, axioms propext / Classical.choice /
Quot.sound):
* (J) `theorem designL_junk_le (n : ℕ) : (junkRaw n).length ≤ 12`
  `theorem designL_J {n : ℕ} (hn : 4096 ≤ n) : (junkRaw n).length + 2 ≤ colLen n 1`
* (K) `def K8 (n : ℕ) : ℕ := (((runs n).filter (fun r => r.2.2 == 2)).map (fun r => runCount r / 4)).sum`
  `theorem designL_K {n : ℕ} (hn : 4096 ≤ n) : 4 * cD n + 2 * colLen n 1 ≤ 8 * K8 n + 8`
  `theorem designL_K' {n : ℕ} (hn : 4096 ≤ n) {s : ℕ} (hs : 4 * s ≤ colLen n 1) :`
  `    4 * cD n ≤ 8 * (K8 n - s) + 8 ∧ 16 ≤ 8 + 8 * (K8 n - s) ∧ 8 ≤ 4 * 1 + 4`

Next step that was started but NOT written into the file (PAPER: checked by hand for
n ≡ 0 mod 4 only; not TESTED, not LEAN):
  `designL_run_count {n} (hn : 4096 ≤ n) : ((runs n).map runCount).sum + 13`
  `  + 2 * (if n % 4 = 2 then 1 else 0) + 3 * mD n + 2 * FD n + 6 * HD n + gad n + (n + 1) / 2`
  `  = n + 2 * ((n + 2) / 4)`.
Intended proof: unfold `runs`, `runCount`, `x1`, `x0`, `xi`, `aD`, `sig`, `tau`, `gad`; case split on
n % 4 = 1 and n % 4 = 2; `omega` with `designL_ineqs_D` (cD ≤ mD), `designL_chains` (lo ≤ hi for
every run), `designL_psq` and `pD n * pD n % 2 = 1` (`Nat.mul_mod`). Together with
`designL_cut_junk` and `designL_cell_count_D` it gives the junk half of `PartitionOK.len`:
start1 n + |junkRaw n| + 4·(|allq n| − qNeed n) = colLen n 1, provided qNeed n ≤ |allq n|
(|allq| = 3 coins + |looses| + |quads|), which is still PAPER.
