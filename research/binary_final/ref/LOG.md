# Design agent B log (branch `exp/binary-design`, directory `research/binary_design/`)

Labels: CONJ, TESTED (range), PAPER, LEAN. Nothing here is LEAN.

## 2026-12-06 20:22–20:50 UTC — Design L found, implemented, tested; stopped by quota pause

**Resource view (PAPER).** Every odd-size zero-sum group contains an odd number of V elements,
and a triple contains an element of S. So each odd column needs one *core* s + v = b
(orientation A: {s, v | b}; C: {s, b | v}; B-type {s, s′ | v} costs two S). Cores needed:
m ≈ N/12; S has N/8 elements. Affine families with consecutive runs: A (S up, V down, B down)
gives at most N/16 cores, C (all up) at most N/32 on top of A; 3N/32 > N/12, so two runs with
linear slack suffice and no family needs residues mod 3 or 6.

**Design L (TESTED).** See DESIGN.md §2. c = ⌊N/32⌋ C-triples, a = m − c A-cores of which the
first F are fives (core off by 2 plus one domino), sixes are windows of 8 integers, the rest is
6 named free intervals cut into block quads.

**Square gadget (PAPER).** (p²)^e = p^(2e): for n ≡ 1 (mod 4) the extra base p² with exponent e
and the cell p with exponent 2e form a balanced pair with 2-adic defect 0. Found independently
of the coordinator's (9b², 3b², 6b²) form.

**C-triples have 2-adic size exactly 4c (PAPER):** b′_j − s′_j = 2(τ+2) − 2τ + 4(c−1) = 4c.
This gives a three-tier absorber argument with explicit counts (DESIGN.md §5).

**Tests (`verify.py LO HI [STEP]`; exact permutation of 1..2n, every prime balanced by
factorising all bases, complete sorted defect sequence, D = 0).**
- Version 1 (dominoes taken greedily from the free set): every n in [4096, 6000] ok; in
  [100, 4095] 76 failures, the largest n = 1093, the last ones all n ≡ 1 (mod 4) with p² colliding.
- Version 2 (all pieces explicit, free set checked to equal the named runs): every n in
  [4096, 6000], n = 6001 + 9973t up to 200001, and n = 500000..500003: all ok, junk ≤ 10.
- Version 3 (current file: sixes as windows above the coin block, p² ≤ 27N/32, inequalities
  I1–I6 and the count bounds asserted): every n in [4096, 4300] ok, no asserted inequality
  violated. **Not yet rerun on [4301, 6000] or on large n.**
- A scan of version 2 on [300, 4095] finished but its output was not read before the pause:
  `/tmp/claude-0/s/745849741750/scratchpad/low_range.txt` (scratch, may be gone).

**Dead ends / rejected.**
- All triples as coin-4 R4 triples {x, x+4 | 2x+4}: uses all of S exactly, so boundary cases by
  N mod 16 and the fives must avoid S (E2's design). Rejected for exactness.
- One Langford run only: at most N/16 cores < N/12.
- Fives without a hole in B: impossible for a run of cores with one shifted sub-run.
- Putting the sixes' odd parts below the coin block: M′ margin only N/80 (fails the crude
  bounds at N = 8192); moved above (windows).

## 2026-12-07 01:15–01:30 UTC — resumed: validation, version 4, PROOF.md, Ineq.lean

Design L was adopted by the coordinator as the target construction.

**Version 3 validated (TESTED).** `verify.py` at commit 46f7a39: every n in [4301, 6000];
n = 4094..4098, 8190..8194, 32766..32770, 65534..65538; n = 7001 + 33331t ≤ 10^6 (30 values).
No failure, junk ≤ 11, no asserted inequality violated. An independent rebuild by the referee
(`research/binary_referee/design_l.py`, branch `exp/binary-referee`) is reported by the
coordinator to close at 56 test values; I have not read that code.

**Version 4 (three local changes; `PROOF.md` is authoritative).**
1. Coin block with sizes 1, 2, 4 and no holes, found by an exhaustive scan of small windows
   (scratch script, not kept): V {x₁, x₁+4} and the odd numbers x₁−1..x₁+17 split into
   {x₁, x₁+4 | x₁+1, x₁+3}, {x₁+9, x₁+17 | x₁+11, x₁+15}, {x₁−1, x₁+13 | x₁+5, x₁+7}. PAPER
   (three one-line identities). This matches the bank's base coins 1, 2, 4.
2. Sixes before the coin block: {y+1, y+2, y+6 | y, y+4, y+5}, y = x₀−1+8j. PAPER.
3. n ≡ 1: p = greatest odd with p² ≤ 87N/128, hole in M′. Reason: with the three-interval
   count bounds C1–C5, p² ≤ 27N/32 (version 3, hole in M″) cannot be shown to lie inside M″ at
   N = 8192, whereas 81N/128 + 16 ≤ p² ≤ 87N/128 lies inside M′ for N ≥ 1536. PAPER (Lemma 5).
   L2's `pOf` (p² ≤ 5N/8) cannot be used: (N/2, 5N/8] is occupied by the C-run's B and the
   five dominoes.

**Version 4 validated (TESTED).** Same ranges as above plus every n in [4096, 6000]: no failure,
junk ≤ 11, no asserted inequality violated (C1–C4, I1–I6, junk ≤ 12, (K), base coins, Lemma 5).
For n ≡ 2 the junk exponent 1 sits on the cell 2 and is a second item of size 1.

**LEAN** (`Ineq.lean`, checked with `lake env lean`; no `sorry`):
- `DesignL.ineqs` (I1–I6 from the count bounds): axioms `propext`, `Quot.sound`.
- `DesignL.chains` (the five well-formedness inequalities of Lemma 2): `propext`, `Quot.sound`.
- `DesignL.tierT` ((T): (L−1)N ≤ 4c(c−1)): `propext`, `Classical.choice`, `Quot.sound`.
- `DesignL.psq` (core of Lemma 5): `propext`, `Classical.choice`, `Quot.sound`.
These are arithmetic only; they take the count bounds and the bounds on σ, τ as hypotheses.
Lean found that I1–I6 need neither m ≥ 5N/64 − 3 nor the bound on F.

**PAPER** (`PROOF.md`): Lemma 1 and C1–C5; Lemma 2 (coverage); junk ≤ 12; Lemma 3 (surplus);
filling; the level chain with (K), (T), Lemma 4, parity; residues, Count, Lemma 5.

**CONJ / not done.** The construction works well below the proved threshold (version 1 had no
failure for n ≥ 1094); no attempt to lower n₀ = 4096. The paper proof has not been read by a
second person; (K) and Count are the places where an off-by-one is most likely.

## 2026-12-07 01:30 UTC — fit to the Lean interface v4 (`LayoutOK`)

Read `research/binary_final/Obligations.lean` (exp/binary-final, d6da37d and later): column 1 is
a list of single cells (`Layout.junk`), sizes are `(gDefect g).natAbs` and position · exponent.
`verify.py` now builds column 1 that way (junk in increasing order, then the elements of the
surplus quads) and checks `bank1`, `bank2` (2 ∈ sizes), `bank4` with m = 1, `lvDistinct`,
`chain` for levels (K₈′, 8), (K₁₆′, 16), (c′, 4c), `maxBound` and `parity` (field `iface`).
PAPER: PROOF.md §5 ((K′) and "Fit to LayoutOK"). TESTED in this final form: every n in
[4096, 6000]; n = 4094..4098, 8190..8194, 32766..32770, 65534..65538; n = 7001 + 33331t ≤ 10^6:
no failure, junk ≤ 11, no asserted inequality or interface field violated.

After that run the assertion I5 in `verify.py` was made literal (2c + 4F + 2 ≤ 4a); rerun on
every n in [4096, 6000] and n = 20001 + 95000t ≤ 400001: no failure.

**LEAN** (`Atoms.lean`, checked with `lake env lean`, no `sorry`, no warnings): `DesignL.cTriple`
(size 4c), `cTriple_switch` (size b + 2s), `aTriple`, `five`, `six`, `blockQuad` (size 4d),
`dominoQuad` (defect B − A − 2d), `coin1`, `coin2`, `coin4`: each atom is `ZeroSum` and has the
stated `gDefect`. `#print axioms` for all ten: `propext`, `Quot.sound`. The definitions
`SignedGroup`, `lhsSum`, `rhsSum`, `ZeroSum`, `defectAt`, `gDefect` are copied from the bank's
`Obligations.lean` into the namespace `DesignL`, so these are statements about copies.

**LEAN** (`RunCut.lean`, namespace `DesignL.RunCut`, checked with `lake env lean`, no `sorry`,
no warnings; obligation row 5 for one run with arbitrary step d): `run d lo n` is the list
lo, lo+d, … (n terms); `mem_run_interval`: for 0 < d and lo ≤ hi, x ∈ run d lo ((hi−lo)/d+1) ↔
lo ≤ x ≤ hi ∧ d ∣ x − lo; `cut_cover`: run d lo len = exps (cutQuads d lo (len/4)) ++
remainder d lo len; `mem_cut` (membership form); `cutQuads_length` (= len/4);
`remainder_length` (= len % 4); `cutQuads_ok` (every quad is `ZeroSum` with |gDefect| = 4d);
`remainder_cases` (remainder is [], [r], [r, r+d] or [r, r+d, r+2d] according to len % 4).
In the form of `research/binary_final/DesignL.lean` (its `quad`, `runCount`, `runQuads`,
`runRest`, `runSpare`, `runJunk` copied verbatim; `quad` is copied as `quadA`):
`runPieces_eq`: exponents of `runQuads r` ++ cells {A, A+d} of `runSpare r` ++ `runJunk r`
= `List.range' lo (runCount r) d` (an equality of lists, which gives the `runPieces_perm` asked
for in that directory's HANDOFF.md); `mem_runPieces`: the same as membership in
{x : lo ≤ x ≤ hi, d ∣ x − lo}; `runQuads_length`. `#print axioms` for ten theorems: within
`propext`, `Classical.choice`, `Quot.sound`. The definitions are copies, so the statements are
about copies until the file is rebased on `Obligations.lean` / `DesignL.lean`.

**LEAN** (`RunCut.lean`, same check; obligation row 5′, pairing of the spare dominoes of one
step d, on verbatim copies of `loose` and `pairUp` of `DesignL.lean`): `pairUp_perm`:
exps (pairUp d l).1 ++ (pairUp d l).2 is a permutation of l.flatMap (A ↦ [A, A+d]);
`pairUp_fst_length`: (pairUp d l).1.length = l.length / 2; `pairUp_snd_length`:
(pairUp d l).2.length = 2 · (l.length % 2). `#print axioms`: within `propext`,
`Classical.choice`, `Quot.sound`.

**PAPER** (not in Lean): that the left-over cells of the two steps together with the singles of
all runs number at most 12 (bound (J) of `PROOF.md` §4); it follows from `remainder_cases` and
`pairUp_snd_length` by counting 6 + ε runs (one single each), the hole h, one left-over domino
per step and the exponent 1 for n ≡ 2, but that count is not formalised.

Checked on `origin/exp/binary-final` (2026-12-07 01:35 UTC): `DesignL.lean` there already has the
atoms against the bank's originals (`tri`, `five`, `ctr`, `ctrSw`, `six`, `quad`, `loose` with
`_zero` and `_defect` theorems), with the two sides swapped relative to `Atoms.lean`. So
`Atoms.lean` is not restated.

**CONJ** (`TierK_WIP.lean`, never compiled: the one check run was killed for lack of memory):
the statement `tierK`, (K′) of `PROOF.md` §5 in natural numbers over the run list of
`research/binary_final/DesignL.lean`: from the bounds on σ, τ, c, m, F, H, 4s ≤ L, 512L ≤ N and
(sum of `runCount r / 4` over the odd runs) ≤ K + s it concludes 4c ≤ 8K + 8, by `omega`.
`Ineq.lean` is unchanged (four theorems).

## RESUME (written 2026-12-07 01:44 UTC, at the coordinator's wrap-up order)
- Pushed and kernel-checked: `Ineq.lean`, `Atoms.lean`, `RunCut.lean` (rows 1, 2, 5, 5′ of
  `PROOF.md` §8).
- First thing to do: check `TierK_WIP.lean` alone (nothing else running); if it passes, move
  `tierK` into `Ineq.lean`; if `omega` runs out of memory, use the weakening named in its header.
- Then, in this order: rebase `RunCut.lean` on the originals in `research/binary_final/`
  (its definitions are verbatim copies; `quad` is called `quadA`); the bound (J) from
  `remainder_cases` and `pairUp_snd_length`; counts C1–C4 (row 3); chain coverage (row 4).
- `Atoms.lean` needs no restating: `research/binary_final/DesignL.lean` has the atoms against
  the originals, with the two sides swapped.

## Next steps
1. Lean: the obligations table in `PROOF.md` §8 (rows 3, 4, 5′, 6–10 are open).
2. If the bank's interface objects to the extra size-1 item for n ≡ 2, put the exponent 1 on
   the last cell of column 1 instead of the first.
