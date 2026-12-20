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

## Phase 2, global work (real clock; the times of the entries above from "05:00" on were estimated and run about 10 minutes ahead)

**05:18 UTC** `scripts/build_pf.py` (modes fs / overlay / pairs): Agent N's builder with paired
fives (and paired sixes). n = 87 exact check OK in every mode. `scripts/paired_sixes.py`: twelve
consecutive odd numbers split into two sixes of equal torque (exhaustive; 144 splits). Commit 17d7974.

**05:23 UTC** sweeps 39..4200: overlay 62 failures, last 437, 0 re-cuts; pairs 71 failures, last
437, 0 re-cuts (FS: 70, last 437). All failures above 150 are FS's square failures.
`scripts/lone.py`: after pairing all families the lone set has ≤ 6 tiles (pairs mode), least
signed sum of order N. Steelyard balance ported to the paired inventory (last failure 874 / 858).
Commit b5b5cca.

**05:26 UTC** `lean/PairedSixes.lean` kernel-checked: sixA/sixB (ssum, D = 16 − x, balance at any
levels, exponents = run x 2 12), slide_D_const, aPairs_D_const, fold/slide pair balance, rot_sum,
fold_slider; later fold_trio. No sorry; axioms ⊆ {propext, Classical.choice, Quot.sound}.
One error on the way: `ring` after a `simp` that had already closed the goal (removed).
Commit 3acd951.

**05:31 UTC** mode `cut`: parity of F and H repaired by cutting one column (8 = 3 + 5, 6 = 3 + 3)
instead of keeping an old five / six. 39..4200: greedy balance 128 failures, last 525; steelyard
last 858; never a re-cut. Lone set (cut): sizes 0..5, empty exactly for n ≡ 7 (mod 16).
Commit 8269cb1.

**05:37 UTC** experiments (inline snippets, `build_pf.build(n, 'cut', extra=…, hx=…)`):

    # E11: for n in 1600..2111, extra in {0,1,2}x{0,1}^3: classify (fold%2, slide%2, #non-coin quads, window)
    # E12: for n in 1600..1615, hx in 0..3: the same plus run lengths mod 4

Result: the lone composition and the residues mod 4 of the free runs depend only on n mod 16;
extra cuts that change m by 4 change nothing; those that change m by 2 (x10 = 1) leave an odd
number of V-dominoes and the closure fails; `hx` (slide shifted by 4) toggles the first two
O-runs mod 4 and frees n ≡ 8 (mod 16) of irregular quads. Table in `CANDIDATE_PAIRS.md` §4.
Dead end recorded: voluntary cuts cannot normalise the runs (they move every boundary by a
multiple of 4 or break the V-track's parity).

**05:40 UTC** `PAIRED_FIVES_EVAL.md` (pursue) and `CANDIDATE_PAIRS.md` written.

**05:45 UTC** E13 (inline; `build(n, 'cut', extra=…, hx=…, force=False)` for n = 1600..1727):
the cuts all toggle the parity of the free V-dominoes together with the parity of F or H, and
never the parity of the free O-dominoes; so the window quad cannot be cut away (invariant in
`CANDIDATE_PAIRS.md` §4). Bug found and fixed on the way: the experimental cut 10 = 5 + 5 must
add 2 to m (two more fold stubs); the default path (cuts 6 and 8 only) was not affected
(regression: cut 39..1500 greedy 128 failures / last 525, steelyard 270 / 858, as before).
`lean/Steelyard.lean` kernel-checked: `exists_plus_set`, `steelyard_total`, `steelyard`
(axioms propext, Classical.choice, Quot.sound). One error on the way (a cast, fixed).

Dead ends of phase 2 (for `failed_approaches`): (1) d = 4 paired fives from W — same V-domino
consumption as FS; (2) normalising the free runs by voluntary cuts — impossible (invariant);
(3) balancing the lone set by a bounded identity — its least signed sum is of order N;
(4) one fold slider pair or the bank alone as the device — range N/4 and 10·coins are too small
for the lone total (`lone.py`: 3264 resp. 3215 of 3675 n fail).

**05:48 UTC** balance "identities" in `build_pf.py` (no greedy, no bank, no steelyard; a tile with
torque outside the identities raises; an odd number of fold or slide triples is pairs + one trio
+ one coin of ∓6). First run failed for n ≡ 14: I had put the rotations (s, −b, v) and (v, s, −b)
on triples two apart (torque 12); corrected to neighbours (6). Sweep 39..4200: exact for every
n ≡ 7 (mod 16) from 135, every n ≡ 14 from 222; with `hx1` every n ≡ 8 from 216 (E14).

**05:50 UTC** the ruler: the least fold torque (order (s, −b, v), last fold triple) minus the slide
torque is d₀ = 2σ − τ + 2ε − 2h ∈ {1, 3, 5} (derived from |S| = a + ε + 2c + h + 2ι and Δ = 4(c + h + ι);
`ruler_gap` LEAN; E16: inline loop n = 603..1399 printing d₀, h, ε, ι, trios per class mod 16).
So the parity switch can be "one fold triple faces one slide triple". Balance "ruler" in
`build_pf.py`; cut + ruler 39..4200: 167 failures, last 602 (E15); the failures above 440 are all
n ≡ 2 (mod 8) (the 1-triple). E10 (inline): `build(n, 'cut', bal=…)` for n = 20..299, list of
successes. Commit 5b9138d.

**05:55 UTC** documents revised (`CANDIDATE_PAIRS.md` §2 (b), §4, §9; `PAIRED_FIVES_EVAL.md` §5, §7, §8;
`CANDIDATE_STEELYARD.md` pointer).
