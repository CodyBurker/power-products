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

## Next steps (for whoever resumes)
1. Rerun `python3 research/binary_design/verify.py 4096 6000` and a scattered large range.
2. Write the full paper proof from DESIGN.md §2–§5 (derivations of I1–I6 from the counts).
3. COMPARISON.md and SCORECARD.md were not written separately; their content is DESIGN.md §6.
