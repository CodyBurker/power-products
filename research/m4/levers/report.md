# M4 levers: how far can the M3 threshold drop inside the M3 design family?

Status: 2026-12-06, research (Python + paper), no Lean changes. Branch `m4/research`.
Labels: **EXPERIMENTAL** = construction run + exact verifier (`scripts/verify.py` `check`) for every
n of the stated range; **ARGUED** = paper argument whose worst-case numeric conditions are CHECKED
step 1 over every A of the range; **LEAN** = certified. The Lean-certified threshold is still
n ≥ 8462 (A ≥ 16122).

Scripts (this directory; run from it with `.venv/bin/python`, `construct_v3.py`/`sweep_v3.py`
from the repository root): `common.py` (shared, re-uses `research/scratch/m3/proof/*`),
`cmap.py` (constraint map), `room.py` (room variants + interval certificates), `ladopt.py`
(optimal designed region for a given free length), `tlevers.py` (twin-supply levers),
`construct_v3.py` + `sweep_v3.py` (modified construction, exact verification), logs `sweep_v3_*.log`.

## 0. Summary

| package | A0 | n0 | label |
|---|---|---|---|
| M3 as in Lean | 16122 | 8462 | LEAN |
| **Stage 1**: quads (lever b1) + existing certificates extended down (room as in Lean: Atop ≤ A + 100, patch 108) | 12810 | **6698** | ARGUED |
| **Stage 2a**: + room certificate with the exact swap top A′ = m·k′ (no design change) | 11410 | **5970** | ARGUED |
| **Stage 2b**: + patch 68 when no gap > 10 (only the τA swap can create the gap ≤ 20) | 10810 | **5654** | ARGUED |
| Stage 2c: + per-A refinements (big gap possible for only 198 of 7200 A; per-A bound on \|X\|) | 10512 | 5494 | ARGUED (per-A data) |
| modified construction v3 (quads + patch split, exact Atop) | — | every n in [5534, 12000] | EXPERIMENTAL |
| floor of the family (room: X filler 200 + patch + ladder must fit into (Atop, hi]) | ≈ 10500 | ≈ 5500 | ARGUED |

Main findings:
1. **(T) stops binding below 16122 once one new cancellation rule is added.** Twinless squares of
   one gap family with q_a + q_b = q_c + q_d can be given to two same-type non-AB pairs with
   orientations (g, q_a), (g, q_b), (−g, −q_c), (−g, −q_d): total defect 0 (the same two
   orientations as twin pairs). After extracting such quads the remainder of each family has no 4
   distinct elements with a + b = c + d, so each difference occurs ≤ 2 times and
   q_i − q_1 ≥ ⌈i(i−1)/4⌉: the remainder is O(s^{1/3}) instead of O(s^{1/2}). With the quad capacity
   H = Σ_types ⌊NP_type/2⌋ from the gadget counts, (T) holds for **every A ≥ 6624** (n ≥ 3446); at
   A = 12810 its margin is 441 (M3 rule: −108).
2. Then **(R) room is the only real constraint** of the family. Its Lean form (Atop ≤ A + 100,
   patch 108) holds from A = 12810 (n = 6698): stage 1 reaches the owner's first target (≤ 6700)
   with no change of the designed region.
3. Two cheap room levers: the exact swap top (A′ = 6k′ ≤ A + 60 or 10k′ ≤ A + 100, k′ the least
   rough above A/m, non-decreasing in A, so ≈ 50 interval certificates suffice) gives n0 = 5970 —
   exactly the experimental floor of the unchanged v2 construction — and the patch split (worst
   case 68 instead of 108 when E has no gap > 10, which can only fail in the τA swap case where
   A′ ≤ A + 60) gives n0 = 5654.
4. The family floor is ≈ n 5500: the designed region (ladder + 50 filler blocks for X and flips +
   patch) must fit into (Atop, hi], whose length is only ≈ 0.046A. Without the 200 filler integers
   it would be ≈ n 4030, but then the targets (Tg) bind at A = 7362 (n 3830) and the ones (O) at
   A = 9186 unless C1 is lowered.

## 1. Binding-constraint map (A descending from 16122)

`cmap.py 7000 16200` (step 1, worst case over n with the given A, exact gadget count
gc(A) = gadgetCount(A), hi ∈ [8gc − 16, 8gc − 8], exact greedy K_g):

| order | condition (Lean node) | fails for A ≤ | holds from n0 | margin at A = 12810 | notes |
|---|---|---|---|---|---|
| 1 | **(T)** twin supply, `TwinSpec` (exact K_g, L3 upper hi) | 16121 | 8462 | −109 | −38 at 15000, −157 at 11400; with the exact upper hi 8gc − 8: fails ≤ 16069 |
| 2 | **(N)** `LadderSpec` domain NEED > 12179 (and `42 ≤ \|Lad\|` in `XSpec`) | 13809 | 7246 | NEED = 11265 | Lean artefact: below, the ladder is in regime 0 (one least rung around the core, D = 364 + 4j, j ≤ 28); needs a regime-0 clause, no new idea |
| 3 | **(R)** room, `RoomOK` (D̄, Atop ≤ A + 100, patch 108) | 12809 | 6698 | 6 | exact ladder length instead of D̄: 12761 (n 6670); not monotone (holes, e.g. margin 0 at 12000) |
| 4 | **(O)** ones, nsq − 1 ≥ 33 (C1 = 11) | 9185 | 4798 | 7 | regime-0 rung j ≥ 20 needed; can be forced (costs room) or C1 = 9 suffices (ordinary coefficients ≤ 10) |
| 5 | **(Tg)** targets (221, 105, 93) ≤ Φ(A/v) − 2 | 7361 | 3830 | 68 | d7 binds (Φ(A/18) ≥ 95) |
| – | (F) family sizes, star ≥ 3 | never in range | – | – | implied by (Tg) |
| – | `layout_low` / `A_ge_of_count` / `room_all` grid start 16122 | by construction | – | – | extension = one exact count gcF(A0 − 1) + more room intervals (45 for stage 1, §2.2) |
| – | `TwinLowSpec` intervals [16122, 16817] | by construction | – | – | replaced by the quad (T) certificate on [A0, 16121] (few intervals, margin ≥ 400) |
| – | `NumSpec` (stated for A ≥ 16122) | never in range | – | – | its constants hold from A ≈ 7400 |
| – | F6 A + 200 < hi | implied by (R) | – | – | |

Extending `layout_low` down costs, per stage: the exact count `gcF (A0 − 1)` for `A_ge_of_count`
(one kernel evaluation over the 99 tops) and room intervals from A0 to 16122 (greedy,
`room.py grid`: **45 intervals** for stage 1 (Lean `RoomOK` form), **52** for stage 2b (exact A′,
split patch)), the same scale as the existing 44 intervals.

## 2. Levers

### 2.1 Twin supply (T)

M3: #AB ≥ nsq + 3 + T, T ≤ Σ_g K_g(span) + 19, #AB ≥ Σ_{v=6,10,18} (Φ(A/v) − 2). At A0 = 16122
the margin is 0; the measured twinless count is 113–146 (v2/v3 runs) against the bound 1130.

**b1 — zero-sum quads (RECOMMENDED).**
*Rule.* In each gap family g ≤ 10 take the q's of the odd-multiplicity shapes (g, q) (distinct
q). While four distinct of them satisfy q_a + q_b = q_c + q_d, give the four squares to two
same-type pairs of non-AB gadgets (type (u, v)) with orientations (P, Q) = (g, q_a), (g, q_b),
(−g, −q_c), (−g, −q_d); the defects P·v + Q·u sum to (2g − 2g)v + (q_a + q_b − q_c − q_d)u = 0.
*Remainder bound.* If a set R of distinct naturals has no a + b = c + d with a, b, c, d distinct,
a difference value q_j − q_i is taken by at most two pairs (two disjoint pairs would give four
distinct elements; two pairs sharing an element form a 3-term progression; among three pairs two
are disjoint). So the C(i,2) differences of the i smallest elements take ≥ ⌈C(i,2)/2⌉ distinct
values in [1, q_i − q_1]: **q_i ≥ q_1 + ⌈i(i−1)/4⌉**. With the rank lemma (q_i ≥ a_i,
`exact_sum_bound`) and the hull fit Σ(q + g + 1) ≤ s (already in `HullFit`):
r_g ≤ Sid_g(s) := max{k : Σ_{i≤k} (max(a_i, a_1 + ⌈i(i−1)/4⌉) + g + 1) ≤ s} (≈ (12s)^{1/3};
Σ_g = 434 at A = 12810, against Σ_g K_g = 983).
*Capacity.* A quad needs two pairs of one type: NP_type ≥ ⌊(Φ(A/top) − 2)/2⌋ (`gads_tile_count`,
any top of that type; star type one pair less); H := Σ over the 45 non-AB types of ⌊NP_type/2⌋
(147 at A = 12810).
*New (T).* nsq + 3 + max(Σ_g K_g − 4H, Σ_g min(K_g, Sid_g)) + 19 ≤ #AB.
Twin pairs freed by the quads go to the absorber (any square is fine there: e1 coefficient ≤ NEED,
other coefficient ≤ 10; the one min side > 10 is a patch square of unique shape, never in a twin
pair), so Lemmas 10–12 are unchanged; quads have defect 0, so targets and parity are unchanged.
*Numbers* (`tlevers.py 5000 16200`): holds for every A ≥ 6624 (n0 = 3446); the binding term is
Sid for A ≳ 12000 and the capacity term below; margins 441 (A = 12810), 335 (11000), 245 (10000).
**(T) never binds again in this family.**
*Experimental.* `construct_v3.py` implements the rule (all quads it finds, as many as same-type
pair-pairs allow); e.g. n = 6700: 113 twinless → 14 quads → 57; n = 9668: 146 → 23 quads → 54;
every run verified (§3).
*Lean.* (i) `weak_sidon_bound` (prefix pigeonhole: fibres of the difference map have ≤ 2
elements, `Finset.card_le_mul_card_image`), ≈ 150 lines; (ii) extraction by strong induction (a
quad exists or the set is weak-Sidon), ≈ 120; (iii) `cancel_quads` next to `cancel_pairs`, ≈ 80;
(iv) `XSpec` must export the per-family odd q-lists (today only their counts k_g with `HullFit`),
≈ 100 in `ExpPartitionM3`; (v) `LemmaZM3`: group the key pairs of a type into pair-pairs, place
quads, new (T) hypothesis, ≈ 250; (vi) numeric (T) on [A0, 16121] by intervals (K_g at the right
end, H at the left end; margin ≥ 400, so 5–10 intervals), ≈ 100. **Total ≈ 800 lines.**
Risk: low–moderate (Z bookkeeping; the mathematics is elementary).
Simpler variant with the same order of bound: quads only from equal *consecutive* differences
(q_{i+1} − q_i = q_{j+1} − q_j, j ≥ i + 2); the remainder then has each consecutive difference
≤ 2 times, so q_k − q_1 ≥ ≈ (k−1)²/4.

**a — D2, half-AB pairs (owner's direction 1): dominated, not recommended.** The 8 half-AB types
(one direction ±d5 or ±d7: tops 20, 70, 150 → d5; 108, 144 → d7; 1728, 2100/5880, 4374
negligible), h2 ≈ 0.02A gadgets, take two same-family squares with g on the non-basis direction
(+g, −g) and q, q′ as free-signed d5/d7 coefficients. Completeness of d5/d7 needs q ≤ base sum
(≈ Φ(A/10) resp. Φ(A/18)); larger q stay in the absorber:
demand ≤ max(Σ K_g + 10 − h2, Σ_g min(K_g, L_g) + 10) + 19 (L_g = # admissible q > Qcap with
Σ ≤ s). Alone: (T) from A = 10326 (n 5390) — enough for every room-limited stage, but about the
same Lean cost as b1 (new gadget class in Z, a completeness chain for big d5/d7 coefficients, a
new numeric bound) for a much weaker result; combined with b1 it adds nothing (the half types are
better used as quad capacity).

**Other (T) ideas, evaluated and rejected.**
* Joint bound over gap families from the shared sorted list (Σ_g m_g(g + 1) ≤ s): at A0 it only
  gives Σ_{g≥2} m_g(g − 1) ≤ 5774 pairs, far above what the K_g need; no gain.
* Exact per-A twinless count as a kernel certificate: the count depends on n (the pairing parity
  shifts with Del/Add), so it is a per-n computation of the whole gap pairing — the per-n
  certificates of the finite-range agent in disguise; heavy for the kernel; no reusable lemma.
* Twins across gap families ((g, q), (g′, q)) or near-twins with absorbed defects: no worst-case
  guarantee of coincidences; defects (g − g′)·v summed over 45 types would double the target
  table, beyond the d7 supply.
* General even zero-sum groups (pigeonhole on subset sums: remainder ≤ log₂ s + 2 per family):
  needs groups of unbounded size inside one type; not needed.

### 2.2 Room (R)

Room: D(NEED) ≤ hi − Atop, D the designed-region length (ladder nest around the core of length
56 + F + P: F = 200 filler integers = 50 blocks for |X| ≤ 47 and 3 flips, P patch).
`room.py`, `ladopt.py`; threshold = largest failing A + 1 (all A checked):

| variant | Atop | P | A0 | n0 |
|---|---|---|---|---|
| Lean `RoomOK` (D̄) | A + 100 | 108 | 12810 | 6698 |
| exact ladder length | A + 100 | 108 | 12762 | 6670 |
| c1 swap case split, constants | τA: A + 60; τB: A + 100; none: A | τA 108, else 68 | 11736 | 6138 |
| c1′ exact swap top only | A′ = m·k′ (both τ′ allowed) | 108 | 11410 | 5970 |
| c1′ + c2 patch split | A′ exact | τA 108, else 68 | 10810 | 5654 |
| + per-A "big gap possible" (needs a ratio-6 cell s·k ∈ (A/6, k′): 198 of 7200 A) | A′ exact | 68 unless possible | 10584 | 5534 |
| + per-A \|X\| bound (#odd types + 6 instead of 47) | A′ exact | as above | 10512 | 5494 |
| hypothetical F = 0 (no X filler at all) | A′ exact | as above | 7734 | 4030 |

* **c1′ exact swap top.** Lean already has Atop = m·swapK τ′ A (`SWBlock`, R1). k′ = least rough
  > A/m is non-decreasing in A, so on [a, b] Atop ≤ m·k′(b); with gc monotone the greedy
  certificate needs ≈ 50 intervals on [A0, 16122] (52 for stage 2b). Change: `RoomOK` takes Atop
  (`D + Atop ≤ hi` instead of `D + A + 100 ≤ hi`) and the grid evaluates swapK; ≈ 120 lines. Low
  risk. (The swap tile is in fact fixed by the tile parity of A, `m3_layout.py`, checked against
  the layout for n ∈ [5000, 9000]; the certificate does not need this, it checks both.)
* **c2 patch split.** The worst patch with all gaps ≤ 10 is **68** ({3,5,7,9} odd + {2,4,6,8}
  even; re-run of the `facts.py` enumeration), with one gap in 11..20 it is 108; a gap > 10 needs
  the missing rough cell k′, i.e. the τA swap, where A′ = 6k′ ≤ A + 60. Change: `WindowSpec` gets
  the bound 68 under "all gaps ≤ 10" (`cfg_all` restricted, `decide`), the ladder a second core
  (c0 = 324 instead of 364; re-derive the `Ladder.lean` constants 476/12179/119 or parametrise the
  core), `XSpec` a case split; ≈ 300 lines. Risk low–moderate (Ladder constants).
* **Per-A refinements.** Need per-A data that is not monotone (parities of 45 type counts; smooth
  ratio-6 cells near A/6); gain ≈ 300 in A each; not recommended.
* **Filler (X blocks).** The 50 blocks are the largest overhead (200 integers inside the nest cost
  ≈ 100 of D). Blocks from the paired region (Atop, B] cost 4 integers each outside the nest, so
  moving them there is worse; blocks below Atop are not produced by the gap pairing in the worst
  case (taking 4-runs out of E before the pairing breaks Lemma 3′ at ≤ 50 places — affordable for
  (T) now — but a guaranteed supply of 4-runs of E near A needs a sieve count). Open; the only
  route towards n ≈ 4000 inside this family.
* **NEED / ladder.** D grows by ≈ 1 per 100 of NEED in regime 0 (`ladopt.py`); capping q cannot
  bring the worst case below s = Atop − ⌈A/6⌉ ≈ 0.94·NEED: saves ≤ 8 integers (≈ 170 in A). Not
  worth a change. The M3 core is within 16 of the optimum for its free length (`ladopt.py check`:
  472 vs 456 at NEED = 11265).

### 2.3 Overheads, other conditions

* Constants +18/+19, C1 = 11, target table (310, 221, 105, 93): irrelevant above A ≈ 9200 once (T)
  uses quads ((T) margin ≥ 245 there). C1 = 9 would suffice for Lemma 11 (ordinary coefficients
  ≤ 10 ≤ 9 + 1) and moves (O) below A = 9186; relevant only below the room floor.
* Patch worst case 108 "reachable together with the others": it needs a gap in 11..20, i.e. a
  ratio-6 cell in (A/6, k′) and the τA swap; only 198 of the 7200 A in [9000, 16200] allow it. The
  split (c2) captures most of this cheaply.
* (N): `LadderSpec` must cover NEED ≤ 12179 (regime 0: D = 364 + 4j, j least with
  419 + j(364 + 2j) ≥ NEED; nsq = 14 + j; D monotone in NEED, checked for NEED ≤ 40000), and
  `42 ≤ |Lad|` in `XSpec` becomes 34 (33 ones + rung 0), true for NEED ≥ 8058.

## 3. Experimental confirmation

`construct_v3.py` = v2 + quads (b1) + patch split (c2) (switches `M4_QUADS`, `M4_PATCH_SPLIT`),
exact Atop as in v2 (B ≥ Atop); every n is verified by `scripts/verify.py` `check` (permutation of
1..2n and equal prime exponent vectors of both sides). Sweep `sweep_v3.py 4800 12000` →
`sweep_v3_4800_12000.log` (result in §3.1).

### 3.1 Result (EXPERIMENTAL)

* **Every n in [5534, 12000] passes** (6467 consecutive values, each verified exactly). All 416
  failures in [4800, 5533] are "designed region does not fit" (room); 318 values below 5534 pass
  sporadically. The last failure, n = 5533 (A = 10580, patch 108 because of a gap > 10), is exactly
  the worst case predicted by the per-A room analysis (§2.2 row "big gap possible": A0 = 10584,
  n0 = 5534), so the room model is sharp.
* (T) has a huge real margin everywhere: absorber margin ≥ 596 among the passing n; twinless
  squares 160 at most before the quads, 67 at most after; 9–28 quads placed per n.
* For comparison, the unchanged v2 construction fails below n = 5970, matching stage 2a
  (A0 = 11410, n0 = 5970).

## 4. Recommendation

**Stage 1 (≤ 6700): lever b1 + extension of the existing certificates; n0 = 6698 (A0 = 12810).**
New Lean ≈ 1050 lines: b1 ≈ 800 (weak-Sidon bound — done in scratch, ≈ 130 lines; quad extraction;
`cancel_quads`; `XSpec` exports the per-family odd q-lists; `LemmaZM3` places quads; numeric (T) on
[12810, 16121] by a few intervals), plus ≈ 250 of routine extensions: `LadderSpec` regime 0
(NEED ≤ 12179) and `34 ≤ |Lad|`; `room_all` with ≈ 45 intervals on [12810, 16122] and
`A_ge_of_count` at 12810 (`layout_low` for n ≥ 6698); the constants 16122/8462 in the specs.
The M3 theorem stays as the regression baseline (old `TwinSpec` implies the new (T) for
A ≥ 16122, so the high range is untouched). Ratio ≈ 1764 in n per ≈ 1050 lines.

**Stage 2 (floor of the family): exact swap top, then patch split; n0 = 5970, then 5654.**
2a: `RoomOK` with Atop = m·swapK τ′ A instead of A + 100 (≈ 50 monotone intervals), ≈ 120 lines,
−728 in n: the best ratio of all levers. 2b: patch 68 when all gaps ≤ 10 (second ladder core
c0 = 324, `WindowSpec` bound under "no big gap", case split in `XSpec`), ≈ 300 lines, −316 in n.
Per-A refinements (big-gap possible, |X|) would give 5494 but need non-monotone per-A data: not
recommended.

**Floor of this family: ≈ n 5500 (A ≈ 10500).** The resource that runs out is the top interval
(Atop, hi] of consecutive integers, of length hi − A ≈ 0.046A, which must hold the designed region:
the e1 ladder (≈ √(8·NEED) on its own) wrapped around the 50 filler blocks (|X| ≤ 47 plus 3 flips,
200 integers) and the patch (68–108). Twin supply, targets, ones and family sizes all have slack
there once quads are used. Going below needs X blocks from outside the designed region (with them
the room floor is ≈ n 4030 and (Tg) binds at n 3830), or a different design.

**Open risks.** (i) `LemmaZM3` bookkeeping for quads (pair-pairs of one type out of
`exists_key_pairs`, interaction with the star extraction): moderate. (ii) `XSpec` must expose the
odd-shape q-lists per family together with `HullFit`; the mixing with non-regular squares (patch,
window, straddling) is handled by Lemma 8 (subadditivity) exactly as today. (iii) Stage 2b re-derives
the `Ladder.lean` constants for a second core. (iv) The (R) margins near A0 are small (6 at 12810),
so the room grid needs short intervals there (greedy count 45, already included).
