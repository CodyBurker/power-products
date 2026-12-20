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
