# B6 LOG — Agent B (adjustment 6), symmetry-first balancing

Branch `exp/adj6-b-symmetry`, directory `research/beautiful/b6/`. Status words: LEAN / CAND / TESTED.
Times are UTC, 2026-12-20.

## 04:37 start
Read MISSION_ADJUSTMENT_6, ADJ6_BRIEF, N's ONE_PAGE and PATH_FREE_SIXES, `Free6/Layout.lean`,
`LN/Families.lean`, `LN/TileFrame.lean`, OBSTRUCTIONS. Phase 1 (independent; PAIRED_FIVES.md not read).

## 04:50 first observations (paper, CAND; enumeration in `scripts/orders.py`, TESTED)
* **Torque of a triple = top − bottom** (signed entries x + y + z = 0 on offsets 0, 1, 2:
  D = y + 2z = z − x). The middle entry is invisible.
* **Even exponent in the middle ⇒ the torque is the family's invariant.** Slide (s′ + b′ = v′,
  both odd members move up): order (s′, −v′, b′), D = b′ − s′ = Δ, the same for all (baseline).
  Fold (s + v = b, s up, b down): order (−b, +v, +s) (= Lean `tripleBlock'`), D = s + b = v + 2s
  = 4σ + 4(a − 1) =: C, **the same for every fold triple** (the baseline uses (s, −b, v),
  D = v − s, an AP of step 6). So both triple families cancel *identically* in pairs.
* **Rotation identity**: the k cyclic rotations of a zero-sum tile of size k have torques summing
  to 0 (rotating the bottom entry e to the top adds k·e). In an affine family three neighbouring
  triples in the three rotations have total torque ±6·(index difference): an odd family of
  triples closes with residue exactly 6 (one coin in its 6-order).
* `scripts/orders.py`: all orders of each family, torque as an affine function of the index.
  Constant-torque orders: slide 1, fold 1; baseline five (pairs = consecutive V-dominoes, step 8):
  **none** (min |slope| 2); five with pairs stepping 4: 4; free six with pair step = coin step:
  **none** (all slopes ≡ 8 mod 16; parity obstruction: positions 0..5 sum to 15).
* `scripts/families.py`: sizes and parities of the families of the Free Sixes inventory,
  n = 438..3000: all 16 parity patterns of (slide, fold, five, six) occur; 1–5 non-coin quads
  per n with n-dependent torques of order N.

## 05:00 complementary pairs, steelyard (TESTED)
* `scripts/pairs_search.py`: two neighbouring baseline fives sharing a re-cut coin never cancel
  identically (least |D1 + D2| = 2 over all 120 × 120 orders); stretch-2 fives on consecutive
  O-dominoes do (12 forms). Free sixes: no constant order when pair and coin move together
  (parity: offsets 0..5 sum to 15).
* `scripts/steelyard.py`: balance of the Free Sixes inventory with no sorting, no greedy, one
  coin: fold triples (baseline order, AP of step 6) signed by a sliding block of plus signs.
  `steelyard.py 39 4200 -q`: exact verification passes for every n in [733, 4200]; 241 failures
  (capacity k² too small), last n = 732. Residual |R| ≲ 1.3 N.
* Side facts checked: rotation trio = ±6; zero-torque five {101, 103, 251 ‖ 258, 197};
  window quads have small torques 1, 5, 7 / 3, 7, 9, 11 (odd only).

## 05:10 INITIAL.md written and pushed (phase 1 closed; PAIRED_FIVES.md not yet read)
Best perspective: even exponent in the middle, torque of a family = its invariant (fold: C).
Verdict on STEELYARD: defer (relocates about as much as it removes). Leads: column 1 needs no
zero-sum; homogeneous families; self-balanced fives.

## 05:20 phase 2 — PAIRED_FIVES.md read; local identity LEAN
`lean/PairedFives.lean` (imports `LN.Families`; checked with
`cd …/audit-slide && lake env lean …/b6/lean/PairedFives.lean`, no errors, no sorry; 3.7 s):
`pairA_ssum`, `pairB_ssum`, `pairA_D`, `pairB_D` (= v − s − x − 3d), `pairB_flip_D`,
`pair_balance`, `pair_balance_at` (any starting levels), `pair_exps` (the ten exponents are a
permutation of the two triples' exponents and `run x d 4`), `pair_nodup`, `fold_neighbours`
(d = 2 for neighbours of `aPairs`), the example s = 45, v = 110, d = 2, x = 73 (D = −14).
`#print axioms`: ⊆ {propext, Classical.choice, Quot.sound} for all nine. **LEAN.**
Relation to phase 1: my search (`pairs_search.py`) had both fives stretched the same way
(b + 2 twice: exact pairs exist but leave a hole in the b-block) or the baseline stretch 4 with
a shared re-cut coin (no exact pair). The owner's exchange stretches the two fives in opposite
directions (−d and +d) by swapping the sums: no hole, no shifted block.
