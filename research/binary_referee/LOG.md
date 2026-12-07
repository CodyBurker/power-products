# Referee log (agent R, branch `exp/binary-referee`)

Job: falsify. Severity: FATAL / GAP / MINOR / CLEARED. "CLEARED" lists exactly what was tested.
(The harness refused a separate REPORT.md for a sub-agent, so the numbered findings live here,
followed by the dated log.)

Tools (all untrusted Python, exact integer arithmetic): `lean_defs.py` (independent transcription
of `Obligations.lean`), `check_e1.py` (E1 output → `Layout`, evaluates every `LayoutOK` field),
`probe1.py` (size distribution, true completeness), `e1_uniform.py` (verbatim copy of
`origin/exp/elegant-proof:research/elegant/uniform.py` at ec8c44f).

Sample S1 = {4096..4103, 5396..5400, 8190..8194, 16383..16386} ∪ 12 random n ≤ 10^5 (3 per residue
mod 4: 83340, 14528, 40944, 91169, 47085, 76765, 51042, 56266, 37538, 8467, 64939, 88411).

## Findings

### 1. GAP — single-`w` coin bank is not met by E1's construction for about half of all n
- Object: `origin/exp/binary-final:research/binary_final/Obligations.lean` (c5e6c24), fields
  `bank4`, `bankW`, `wRange`, `maxBound` of `LayoutOK` (= hypotheses of
  `BinaryFinal.smaller_of_bank`).
- Test: `check_e1.py --sample` (log `sample_v1.log`), groups in the `BinaryFinal.lean` orders
  (`t1A`, `tri`, `five`, `quad`, `six`, `sq13_coin1`, `sq14_coin2`), junk in E1's order.
- Outcome (TESTED): the largest size is always a junk cell `pos·e` (≈ 7N..13N). The only defect
  value with enough copies to cover it is the T2 defect `w = 2h` (t ≈ 0.026N copies,
  2h ≈ 0.1146N), and `wRange` then needs `4m + 4 ≥ 2h`. E1's greedy domino pairing has two
  alignments:
  - good (n = 4096, 4101..4103, 5397..5400, 8190..8192, 16383, 16384, 14528, 40944, 47085, 76765):
    m ≈ 0.031N, `4m+4 = 1.06..1.09 × 2h`; all eleven fields hold.
  - bad (n = 4097..4100, 5396, 8193, 8194, 16385, 16386, 83340, 91169, 51042, 56266, 37538, 8467,
    64939, 88411): m ≈ 0.0218N, `4m+4 ≈ 0.75 × 2h`; ≈ N/85 quads have defect 14 instead of 4.
    Example n = 4097: m = 168, 4m+4 = 676 < 2h = 940; best admissible w = 14 (t = 96) gives
    bound 2020 < max size 53604. `wRange`/`maxBound` cannot both hold for any (m, t, w).
- The true completeness hypothesis of `complete_of_smaller` (every d ≤ 1 + Σ strictly smaller)
  holds at the 26 n probed (`probe1.py`). So the design is fine; the bank shape is too narrow,
  and even in the good alignment the slack is only 6–9 %.
- Fixes: (a) a second bank level `t1×w1` then `t2×w2` (`w2 ≤ 4m+4+t1·w1`); natural `w1 = 8` from
  the fives in the order `(x+2, y, v, y+4, x)` (defect −8 identically; ≈ N/64 fives, so
  `8·#F ≈ 0.125N > 2h`, independent of domino alignment); (b) a deterministic closed-form domino
  pairing with provably `m ≥ h/2 − 1`; (c) use the `complete_of_smaller` hypothesis directly.
- Not tested: whether another ordering of E1's groups yields more defect-4 items (PAPER, by hand:
  a quad of two equal-difference dominoes has x-independent defects only `|q−p−2d|`, `q−p+2d`,
  `2(q−p)−d`; a five only 0, 6, 8, 10; so no).

### 2. CLEARED (on sample only) — `len`, `ghost` (v1, 3j), `zero`, `cover`, `bank1`, `bank2`, `parity`
- Object: same file, same commit; `O1_baseEnum` instance at the same n.
- Test: exact evaluation at all 34 n of S1. `parity` needs one T1 switch (`t1B`) at about half
  of the n; a T1 group always existed.
- Outcome (TESTED): all hold at all 34 n. `O1_baseEnum` (both sides enumerated) holds at all 34 n.
- Not tested: any n outside S1; the v2 interface (square gadget), see later entries.

### 4. GAP (interface mismatch, expected) — Design L has no size-2 item: `bank2` fails at every n
- Object: `LayoutOK.bank2` (Obligations.lean v3, binary-final d6da37d) against Design L
  (`origin/exp/binary-design:research/binary_design/DESIGN.md`, 46f7a39).
- Test: `design_l.py --sample` (log `sample_designL.log`), 56 n. Count of size 2 is 0 and count of
  size 1 is 3 at all 56.
- PAPER (by hand): a (1,3)-square {y, y+4 | y+1, y+3} has x-independent sizes 1, 5, 7 only, so
  no reordering of the three coin squares gives a 2.
- Fix: interface alternative "three 1s" (1+1+1+4m is the same bank as 1+2+4m), or add one
  (1,4)-square (coin 2, `sq14_coin2`) to the design.

### 5. CLEARED (56 n) — Design L, all other v3 `LayoutOK` fields
- Object: Design L piece table (DESIGN.md §2, §4, §5) through my own builder `design_l.py`
  (B's verify.py not read) and `lean_defs_v3.py`.
- Sample: S1 (34 n) + 22 n ≡ 1 (mod 4) on both sides of the p-switch thresholds 27N/32 = p²,
  p ∈ {85, 87, 89, 121, 211, 301, 399} (n = 4277..94345).
- TESTED: `len`, `ghost` (j = p), `zero`, `cover`, `bank1`, `bank4` (m = 1), `lvDistinct`,
  `bankLv`, `chain`, `maxBound`, `parity` hold at all 56 n with levels
  [(K8, 8), (K16, 16), (c or c−1, 4c)]; parity by one C-triple switch at 26 n. Margins:
  4m+4+8·K8 − 4c ≥ 1272; total/max ≥ 3.18 (n = 4101). Direct completeness holds at all 56.
  Free set = six named runs + hole (+ element 1) exactly at all n with n mod 4 ≠ 1.
- Not tested: `PartitionOK`/`sizesMatch` (not transcribed); n outside the 56.
- Under-specified in DESIGN.md (my choices, see `design_l.py` header): for n ≡ 1 whether m, F, H
  use column p's shortened length (I did), that the six-run moves up by 4 with the coin block,
  which quads are surplus, the orders of A-triples, fives, sixes, loose quads.

### 6. CLEARED (exact sweep, every even N in [8192, 2·10^6]) — DESIGN.md §3 and §5 inequalities
- Object: count bounds (m, F, H, T), I1–I6, the chain conditions they stand for, tier 1, tier 2,
  K8 ≥ (59N/512 − 65)/4, junk ≤ 12, junk ≤ column-1 cells, cells − junk ≡ 0 (mod 4).
- Test: `design_l.py --ineq 8192 2000000` (log `ineq_designL.log`), `k8_sweep.py` (pure design,
  n mod 4 ≠ 1; log `k8_sweep.log`), `gadget_sweep.py` (n ≡ 1 mod 4, 248976 cases; log
  `gadget_sweep.log`), all with real floor counts.
- TESTED: 0 violations of anything. Smallest margins: H ≤ 9N/1024+3 by 5.8 (N = 8736);
  F ≤ 9N/512+3 by 9.8 (N = 8464); I2 by 82 (N = 8212); I3 by 166; junk ≤ 12 by 1 (junk = 11 at
  N = 32812); column-1 cells − junk ≥ 4; shortest free run 85 elements (N = 8196).
  Gadget: p² inside M″ with margins ≥ 222 (low end) and ≥ 92 (high end, N = 8570); e ∈ R1.
- PAPER (slopes, by hand): m ≈ N/12 against 5N/64 and 11N/128; F ≈ N/60 against 9N/512;
  H ≈ N/120 against 9N/1024; a ≈ 5N/96. From the crude counts alone: I1 margin 0.0293N − 5,
  I2 N/128 − 7, I3 N/64 − 15, I4 11N/128 − 70, I5 7N/128 − 20, I6 9N/128 − 65. All positive at
  N = 8192; I2 is the tightest (57).
- Not tested: N > 2·10^6 (covered only by the slope argument).

### 7. GAP (proof level) — the gadget's `p² ≤ 3σ+2a−4` does not follow from the §3 crude counts
- Object: DESIGN.md §4 ("p = greatest odd with p² ≤ 27N/32, a hole inside M″") with §3's
  m ≥ 5N/64 − 2.
- Argument: a ≥ 3N/64 − 2 gives only 3σ+2a−4 ≥ 27N/32 − 6.5, so the top of M″ can sit below
  27N/32 as far as the crude bound knows (`gadget_sweep.py`, `crude_hi` = −6.5 at every n).
  The statement itself is true with real counts (finding 6).
- Fix: use m ≥ c3 + c5 + c7 ≥ 5N/64 + N/256 − 3 (margin N/128 − O(1)), or lower the cut to
  e.g. p² ≤ 13N/16.

  SUPERSEDED by Design L v4 (gadget root moved into M′), see finding 9.

### 8. CLEARED (67 n) — Design L v4: every v3 `LayoutOK` field, `bank2` included
- Object: "Design L v4" as described to me by the coordinator (B's PROOF.md not yet pushed;
  binary-design still at 46f7a39): sixes {y+1, y+2, y+6 | y, y+4, y+5}, y = x0−1+8j, before the
  coin block; x1 = x0+8H; coins {x1, x1+4 | x1+1, x1+3} (1), {x1+9, x1+17 | x1+11, x1+15} (2),
  {x1−1, x1+13 | x1+5, x1+7} (4); x0 = 2σ+4a+4ε; gadget root p = odd of isqrt(87N/128).
- Test: `design_l.py --sample` (VERSION = 4; log `sample_designL_v4.log`): S1 (34 n) + 33
  n ≡ 1 (mod 4) on both sides of the p switches 87N/128 = p², p ∈ {75, 77, 79, 85, 87, 89, 121,
  211, 301, 399} (n = 4133..117117).
- TESTED: all twelve fields hold at all 67 n with m = 1 and levels
  [(K8, 8), (K16, 16), (c or c−1, 4c)]; sizes 1, 2, 4 each occur exactly once (orders:
  sq13 for coin 1; (x1+11, x1+9, x1+17, x1+15) with sides (R, L, L, R) for coin 2;
  (x1+7, x1+13, x1−1, x1+5) with sides (R, L, L, R) for coin 4). Free set = named runs + hole
  (+ element 1; M′ split at p² for n ≡ 1) exactly at all 67 n. Margins: 4m+4+8·K8 − 4c ≥ 1256;
  total/max ≥ 3.77 (n = 4101).
- PAPER (by hand): {a, a+14 | a+6, a+8} has x-independent sizes 4, 10, 20, 22 only.
- Not tested: `PartitionOK`/`sizesMatch`; B's own orders (PROOF.md not available).

### 9. CLEARED (exact sweep, every even N in [8192, 2·10^6], 995905 cases) — Design L v4 chains and gadget
- Test: `v4_sweep.py 8192 2000000` (log `v4_sweep.log`), real floor counts, m/F/H with column p
  shortened for n ≡ 1.
- TESTED: 0 violations. Every free run has ≥ 61 elements (shortest: lower part of M′ at
  N = 8274); p² inside M′ with margins ≥ 122 (low) and ≥ 242 (high); the claimed window
  81N/128+16 ≤ p² ≤ 87N/128 holds (low margin ≥ 77); p is a column with effective length ≥ 6;
  tier 1 margin ≥ 1256, tier 2 ≥ 154234; junk ≤ 11; column-1 cells − junk ≥ 4 and ≡ 0 (mod 4).
- PAPER (by hand, from the §3 crude counts only): for n ≡ 1, τ = N/2 and
  M′ low end = τ+2c+4F+2 ≤ N/2 + N/16 + 4(9N/512+2) + 2 = 81N/128 + 10 (F with the shortened
  column is still ≤ c5 + #{odd ≤ N/256} ≤ 9N/512 + 2, because L_p ≥ 7 for N ≥ 8192);
  M′ high end = x0−3 = 2σ+4a+1 ≥ N/2+2+4(3N/64−2) = 88N/128 − 6 ≥ 87N/128 once N ≥ 768
  (m with the shortened column is still ≥ c3 + c5 ≥ 5N/64 − 2);
  p ≥ s−1 > √(87N/128) − 2 gives p² > 87N/128 − 3.298√N + 4 ≥ 81N/128 + 16 iff
  6N/128 ≥ 3.298√N + 12, true for N ≥ 8192 (384 vs 310.5) and increasing. So the v4 placement
  DOES follow from the crude bounds; finding 7's gap is closed.
- Not tested: N > 2·10^6 (slope argument only).

### 10. CLEARED (67 n) — A's Lean draft `DesignL.lean`: `PartitionOK` (interface v4), all 13 fields
- Object: `origin/exp/binary-final:research/binary_final/DesignL.lean` (8753637) definitions
  `designL n` (`sig`, `tau`, `pD`, `leff`, `mD`, `FD`, `HD`, `cD`, `aD`, `x0`, `xi`, `x1`, `hole`,
  `eD`, `triples`, `fives`, `ctrs`/`ctrsSw`, `sixes`, `coins`, `runs`, `runQuads`, `runSpare`,
  `runJunk`, `pairUp`, `demandOf`, `qNeed`, `junk1`, `needSw`) against `PartitionOK`
  (`PartitionPart.lean`, bank2 = `2 ∈ sizes ∨ 3 ≤ count 1`).
- Test: `designL_lean.py --sample` (log `sample_designL_lean.log`): a Python transcription with
  Lean's truncated subtraction, evaluated at the same 67 n as finding 8.
- TESTED: `len`, `sizesMatch`, `ghost`, `zero`, `cover`, `bank1`, `bank2`, `bank4`, `lvDistinct`,
  `bankLv`, `chain`, `maxBound`, `parity` hold at all 67 n with m = 1 and levels
  [(#8, 8), (#16, 16), (#4c, 4c)]; total/max ≥ 3.5. `demandOf L = ruleL L` (L2's `Demand.lean`)
  for all L < 200. Pieces agree with my independent builder at all 67 n: same parameters
  (m, F, H, c, a, x0, p, e, σ, τ), every Lean atom is one of my column groups, every Lean
  coin/block quad is one of my groups or lies inside my junk, and the 4-group + junk element
  multisets are equal (loose-quad pairing and the choice of surplus quads differ, as allowed).
- Not tested: anything in Lean itself (I did not compile DesignL.lean); n outside the sample
  (random run in progress, see dated log).

### 11. CLEARED (read line by line, by hand) — B's `PROOF.md` (Design L v4, binary-design 55970b7)
- Object: every numbered claim of PROOF.md §1–§6 and the four statements of `Ineq.lean`
  (`ineqs`, `chains`, `tierT`, `psq`; statements read, proofs not).
- PAPER (re-derived by hand, all agree):
  - §1 table of (σ, τ) per n mod 4; Lemma 1; K₃, K₅, K₆ and the tail counts; C1–C5 including the
    effect of the shortened column; I1–I6 with their thresholds (896, 960, 815, 476, 925);
  - Lemma 2 well-formedness S3, V5, B3, B6, B7, B9/B10 (each implied with room to spare);
    I also checked the cases the text leaves implicit: e = σ+2a ≤ τ−4c follows from S3 with
    ε = 1; B7 needs exactly I1;
  - every atom of the §3 table: sum identity and size for the stated order and signs
    (C-triple 4c, A-triple v−s, five v−s−ξ−6, six −(y+11), coins 1, −2, 4, block quad 4d,
    loose quad A−B+2d);
  - (J) ≤ 12; Lemma 3; (K): used odd elements = 2m+2F+4H+11+2ε, |S|+|B| ≥ 3N/8 − ½,
    4K₈ ≥ 17N/128 − 57.5, threshold N ≥ 818; (T) with L₁ ≤ N/512; Lemma 4; parity switch;
  - §6 Count per residue; Lemma 5: (p+2)² ≥ (s+1)² > 87N/128, the step 4p+21 ≤ 6p²/87 is tight
    at p = 63 (273 ≤ 273.7; false at p = 61), p ≥ 73 from s ≥ 74, M′ ends.
- `Ineq.lean` statements match the paper and are not vacuous (the real parameters satisfy the
  hypotheses, see finding 9); `ineqs` indeed needs neither m's lower bound nor F's upper bound
  (I5 follows from T ≥ N/16 − 2 because a − F = T − c); `psq` is true for p ≥ 60 by my algebra
  (6p² − 324p − 1797 ≥ 0).
- Outcome: no error found. Remarks, none of them a gap:
  (a) the proof's level chain is "≥" counts throughout, as it must be (finding 10's remarks);
  (b) what is PAPER only and has no Lean counterpart yet: Lemma 1/C1–C5, Lemma 2 coverage,
  run cutting, Lemma 3, (K) from run lengths, 512·L₁ ≤ N, Lemma 5 around `psq`.
- Not checked: `verify.py` (deliberately not read); the Lean proofs inside `Ineq.lean`
  (I did not compile it).

### 12. CLEARED — `Compose.lean` (binary-final 8753637) is what it says
- Test: (i) regenerated `Compose.lean` from `BinaryFinal.lean` + `Obligations.lean` (imports
  stripped) + `ComposePart.lean` + `PartitionPart.lean` as in `assemble.sh`: byte-identical to
  the committed file, so `composition : Composition` and `binary_of_partition` are stated with
  exactly the interface definitions; (ii) no `sorry`, `admit`, `native_decide`, `axiom`,
  `implemented_by`, `@[extern` in the file (text scan); (iii) LEAN: I compiled the file
  (`lake env lean`, exit 0): `'PowerProducts.BinaryObligations.composition' depends on axioms:
  [propext, Classical.choice, Quot.sound]` and the same for `binary_of_partition`.
- By hand (v1, still valid for v4): no hidden hypothesis between `LayoutOK` + `O1_baseEnum` and
  `Solution n`; `binary_of_partition` needs only `O1_baseEnum` and `PartitionOK` for n ≥ 4096.
- Not checked: `O1_baseEnum` itself is still a hypothesis (exp/binary-cover), and nothing proves
  `PartitionOK n (designL n)` yet; `DesignLCheck.lean` not compiled by me.

### 13. CLEARED — `Cover.lean` (binary-cover 3dfbf2f): `O1_baseEnum_proof` proves the interface's O1
- Test: (i) the definitions `oddPart`, `isBase`, `expList`, `colKeys`, `colLen`, `start1`,
  `Layout`, `colStart`, `layoutExps`, `O1_baseEnum` in `Cover.lean` are textually identical
  (comments and whitespace removed) to those of `Obligations.lean` at binary-final 8753637;
  `O2_exactCover_proof`'s statement equals `O2_exactCover` (read by eye);
  (ii) LEAN: compiled by me (`lake env lean`, exit 0, 0 errors):
  `'PowerProducts.Cover.O1_baseEnum_proof' depends on axioms: [propext, Classical.choice,
  Quot.sound]`, same for `O2_exactCover_proof`; all 28 axiom reports are standard.
- Caveat (MINOR): the proof lives in namespace `PowerProducts.Cover` with its own copies of the
  definitions, so the final file must re-state or re-prove it against
  `PowerProducts.BinaryObligations.O1_baseEnum`; identical text makes that a copy, not new work.

### 14. CLEARED (16 n) — end to end: Design L v4 layouts are genuine solutions
- Object: the meaning of the whole chain, independent of my `LayoutOK`/`PartitionOK`
  transcriptions: `e2e_check.py` (log `e2e_check.log`) places every group on its cells
  (column k from `colStart`, column 1 from `start1`, gadget pair (p², e) | (p, 2e)), picks flips
  greedily by decreasing size, and checks with a factorisation of every base that
  1..2n is used exactly once and that every prime has equal exponent sums on both sides.
- TESTED: n = 4096, 4097, 4098, 4099, 8193, 16386, 50001, for my builder's layout and for A's
  `DesignL.lean` partition assigned to columns: all 14 are solutions (2-adic residual 0, no
  unbalanced prime, n pairs).
- TESTED, second batch (`e2e_check2.log`): n = 4101, 4137, 4141, 8229, 9729 (the n ≡ 1 cases
  where finding 16's margins are tightest: shortest M′ halves, junk = 11, p² floor margin 0.36),
  131073, 250001, 250002, 500003: all 18 are solutions.
- Not tested: other n. The check proves equal prime exponent sums and exact use of 1..2n; it
  does not re-check any side condition of `Solution n` beyond that (the Lean `composition`
  theorem is what links `LayoutOK` to `Solution n`).

### 15. CLEARED (3159 random n in [4096, 60000]) — A's `DesignL.lean` definitions, all 13 `PartitionOK` fields
- Object: same transcription as finding 10 (`designL_lean.py`, interface v4 `PartitionOK` with
  L2's `ruleL` demand), run on uniformly random n with an 8-minute budget
  (`designL_lean_random.py 480`, log `designL_lean_random.log`).
- TESTED: 3159 n (781 / 832 / 799 / 747 by n mod 4), largest n = 59991: 0 failures of any field
  (len, sizesMatch, ghost, zero, cover, bank1, bank2, bank4, lvDistinct, bankLv, chain, maxBound,
  parity). Worst total/max size = 3.49 at n = 4106.
- The definitions of `DesignL.lean` at binary-final 8ee1f7a and 5e6b87f are unchanged from the
  8753637 draft I transcribed (diff read: only proofs, `#eval report`, `designL_len_cols` added).
- Not tested: n > 60000 other than the 67-n sample of finding 10 (largest 91169).

### 16. CLEARED (exact sweep, every even N in [8192, 2·10^6], 995905 cases) — PROOF.md C1–C5, (K), (K′), 512·L₁ ≤ N
- Object: the count bounds of PROOF.md (binary-design 357e3b4) in their literal form, with m, F, H
  counted on effective column lengths (column p one cell shorter when n ≡ 1 mod 4); `v4_sweep.py`
  (extended), log `v4_sweep.log`. 0 violations of anything. Worst margins:
  C1 m ≥ 5N/64 − 3: 42.7 (N = 8234); m ≤ 11N/128 + 4: 24.2 (N = 8276);
  C2 F ≥ 1: F ≥ 136; F ≤ 9N/512 + 3: 9.8 (N = 8464); C3 H ≤ 9N/1024 + 3: 4.8 (N = 8738);
  C4 m − F ≥ N/16 − 2: 34.4 (N = 8202); C5 a ≥ 3N/64 − 3: 43.0; a ≤ 7N/128 + 5: 24.6;
  (K) 4·K₈ ≥ 17N/128 − 57.5: 104.7 (N = 8258); Lean-ready form 17N ≤ 64(8K₈ + 116): 13470;
  512·L₁ ≤ N: 1024 (N = 8192); (T) 4c(c−1) − (L₁−1)N ≥ 154234; 8 + 8K₈ − 4c ≥ 1256 (N = 8194);
  junk ≤ 11; p² ≤ 87N/128 has margin as small as 0.36 (N = 19458, as it must: p is a floor).
- (K′) (PROOF.md, "column 1 as single cells"): at most L₁/4 ≤ 5 surplus quads are dissolved, so
  8 + 8K₈′ − 4c ≥ 1256 − 2·L₁ ≥ 1214 on the whole range whichever quads are the surplus. TESTED.
  PAPER (re-derived by hand): 8K₈′ + 8 ≥ 17N/64 − 115 − N/256 + 8 = 67N/256 − 107 ≥ N/8 once
  N ≥ 783 (PROOF.md says 818, which is sufficient); uses (K) and 512·L₁ ≤ N only.
- Not tested: N > 2·10^6 (slopes: every margin above grows linearly in N by the hand bounds of
  finding 11, except the p² floor margin, which is ≥ 0 by definition of p).

### 17. CLEARED — L2's `Demand.lean` (binary-residues cb9c0a3): the count hypotheses of `Ineq.lean` are discharged in Lean
- LEAN (compiled by me from a scratch copy, `lake env lean`, exit 0, 0 errors, linter warnings
  only): all 27 `#print axioms` lines are within [propext, Classical.choice, Quot.sound]. No
  `sorry`/`native_decide`/`axiom` in the file. Theorems whose statements I read against PROOF.md:
  `designL_counts_D` (C1–C4, in fact m ≥ 5N/64 − 2), `designL_ineqs_D` (c ≤ m and I1–I6),
  `sig_tau_bounds`, `designL_chains` (the five chain inequalities of Lemma 2 with ε = `gad n`),
  `designL_tierT_nat` ((L₁−1)·2n ≤ 4c(c−1)), `designL_psq` (p odd, p ≥ 73, 4p ≤ N,
  81N + 2048 ≤ 128p² ≤ 87N, τ+2c+4F+2 < p², p²+3 < x0), `designL_demand_perm`, `designL_len`,
  `designL_cell_count_D`. Only hypothesis: `4096 ≤ n` (plus `htot` = conclusion of
  `Residues.total_cells`, i.e. O1, for the cell count). None is vacuous: n = 4096 satisfies it.
- Definitions: `sig, tau, pD, gad, leff, mD, FD, HD, cD, aD, x0, demandOf(D), qNeed` are textually
  identical (comments and whitespace stripped) to `DesignL.lean` at binary-final 5e6b87f, and
  `colKeys, colLen` to `Obligations.lean`. Statements agree with my exact sweeps (findings 9, 16).
- Consequences for the open fields: `ghost` (p ∈ colKeys n, 2n < 4p², p² ≤ 2n) follows from
  `designL_psq` by `omega` (128p² ≥ 81N gives 4p² > N; 128p² ≤ 87N gives p² ≤ N).
- MINOR: (i) separate namespace `PowerProducts.BinaryDemand` with copied definitions: the
  theorems must be restated (or the definitions unified) at integration; (ii) the chain
  inequalities are the weak forms (each free run may be empty). That is enough for
  disjointness and cover, but NOT for `chain`/(K′), which needs run lengths: (K)/(K′) is still
  PAPER + TESTED only.

### 18. CLEARED — `Ineq.lean`, `Atoms.lean` (binary-design), `DesignLCheck.lean` (binary-final)
- LEAN (compiled by me, exit 0, 0 errors): `Ineq.lean` at 55970b7: `DesignL.ineqs`, `chains`
  depend on [propext, Quot.sound]; `tierT`, `psq` additionally on Classical.choice.
  `DesignLCheck.lean` at 8753637 and again at 5e6b87f: `designL_zero`, `ctrs_defect`,
  `coins_defect`, `quads_defect` depend on [propext, Quot.sound]; `designL_len_cols` (5e6b87f)
  on [propext, Classical.choice, Quot.sound]. Lean's own `#eval report n` at
  n = 4096, 4097, 4098, 4099, 5001, 6002, 10001 prints zero = cover = lenk = len1 = sizes =
  parity = true (TESTED inside Lean, by evaluation, not a proof).
- LEAN (compiled by me, exit 0, 0 errors): `Atoms.lean` (357e3b4): `cTriple`, `cTriple_switch`,
  `aTriple (h : s ≤ v)`, `five`, `six`, `blockQuad` (4d), `dominoQuad`, `coin1`, `coin2`,
  `coin4` all depend on [propext, Quot.sound]; each states `ZeroSum` and the `gDefect` of
  PROOF.md §3's table, on verbatim local copies of the interface definitions (so they too must
  be restated against `Obligations.lean`). They agree with the sizes my own builder produces
  (finding 8) and with A's `tri/five/ctr/six/quad/loose` lemmas.
- Fidelity of my Python transcription of A's definitions (`cmp_eval.py`, log `cmp_eval.log`):
  at those 7 n the values m, F, H, c, a, p, `needSw`, `qNeed`, |junk1| computed by
  `designL_lean.py` equal the ones Lean prints, and |allq| is consistent (qNeed + dissolved
  surplus). So findings 10 and 15 are statements about the Lean definitions, up to errors in my
  transcription of the `PartitionOK` predicates themselves (those were only read, not evaluated
  in Lean). The surplus is small: |allq| − qNeed = 3, 1, 1, 3, 1, 1, 2 at those n.

### 19. OPEN (status, not an error) — what is still not LEAN for Design L as of binary-final 5e6b87f
- `binary_of_partition` needs O1 and `∀ n ≥ 4096, ∃ P m levels, PartitionOK n P m levels`.
  LEAN so far for `designL`: `zero` (`designL_zero`), `len` for columns k ≥ 3
  (`designL_len_cols`), and on other branches O1 (finding 13) and the arithmetic of finding 17.
- NOT LEAN (TESTED by me on the ranges of findings 10, 15, 16; PAPER in PROOF.md): `len` for
  column 1, `sizesMatch` (needs qNeed ≤ |allq|), `ghost` (one `omega` from L2), `cover` (the
  bulk: Lemma 2), `bank1`, `bank2`, `bank4`, `lvDistinct`, `bankLv`, `chain` (needs (K′), a
  counting lemma on run lengths), `maxBound`, `parity`. So the binary design does not yet give
  `BinaryTheorem` in Lean; no evidence against any of these fields was found.
- `HANDOFF.md` (5e6b87f) still lists O1 as "OPEN (assigned elsewhere)" although
  `Cover.O1_baseEnum_proof` exists on exp/binary-cover with textually identical definitions.

### 20. CLEARED (7 + second batch n, evaluated inside Lean) — the real `PartitionOK` holds for A's `designL n`
- Object: the remaining weak point of findings 10 and 15 (my Python reading of the `PartitionOK`
  predicates). `mk_parteval.py` generates a scratch Lean file = `DesignLCheck.lean` (binary-final
  5e6b87f; its interface part is byte-identical to `Obligations.lean`, which is also a substring
  of `Compose.lean`) ++ the verbatim text of `Partition`, `Partition.frame`, `partExps`,
  `partSizes`, `PartitionOK` cut from `PartitionPart.lean` (asserted to be a substring of
  `Compose.lean`) ++ a Bool evaluator `okB` (one `decide` per field, `chainB` for `LevelChain`).
- LEAN (scratch file, compiled by me, exit 0, 0 errors):
  `RefEval.okB_sound : okB n P m levels = true → PartitionOK n P m levels`, axioms
  [propext, Classical.choice, Quot.sound]. So `okB` cannot say `true` on a partition that is not
  `PartitionOK` (for the structure exactly as in `PartitionPart.lean`).
- TESTED (Lean `#eval`, i.e. compiled evaluation, not a kernel proof; log `parteval_lean.log`):
  `okB n (designL n) 1 [(count 8, 8), (count 16, 16), (c − 1, 4c)] = true`, all 14 conjuncts
  true, at n = 4096, 4097, 4098, 4099, 5001, 6002, 10001. Levels printed, e.g. n = 4096:
  [(284, 8), (51, 16), (255, 1024)]. A second batch (14 more n) was cut off by the wrap-up and
  is NOT recorded (see the dated log).
- Meaning: at these n the hypothesis of `binary_of_partition` is true for `designL` with m = 1 and
  those levels; what is missing for a proof is a derivation for all n ≥ 4096 (finding 19), not
  any property of the construction. `designL` there is `DPartition` mapped field by field to
  `Partition` (`toP`).
- To regenerate: `git show origin/exp/binary-final:research/binary_final/DesignLCheck.lean`,
  `…/PartitionPart.lean`, `…/Compose.lean` into a directory D as `bf_DesignLCheck_5e6b87f.lean`,
  `bf_PartitionPart.lean`, `bf_Compose.lean`; `python mk_parteval.py D D/out.lean <n…>`;
  `lake env lean D/out.lean` (about 10 s per n near 4096, quadratic in n).
- Not tested: other n; `native_decide`/kernel `decide` deliberately not used.

## Dated log

### 2026-12-06 20:36 UTC — start
- Branch `exp/binary-referee` from origin/master. Sources read: `Obligations.lean`, `BinaryFinal.lean`
  (binary-final c5e6c24), `uniform.py`, `absorb.py`, `SCORECARD.md` (elegant-proof ec8c44f).
- Wrote `lean_defs.py` (transcription of the Lean interface) and `check_e1.py`.

### 20:50 UTC — target 1, first pass (v1 interface)
- TESTED (34 n, S1): findings 1 and 2 above. Finding 1 reported to main.
- PAPER (by hand): x-independent defects of a five `{y, y+4 | x, x+2, v}` are 0, ±6, ±8, ±10
  (position of v must be 2; the pairs {x, x+2}, {y, y+4} take {0,4} and {1,3});
  order `(x+2, y, v, y+4, x)` gives −8.

### 21:15 UTC — finding 3: CLEARED (sample + closed-form sweep) — v3 bank chain 1, 2, m×4, #F×8, t2×2h
- Object: the bank shape decided by main after finding 1 (v3: levels (c_i, w_i) with
  w_i ≤ 4m+4+Σ earlier, max ≤ total); instance w1 = 8 (fives in order (x+2, y, v, y+4, x)),
  w2 = 2h (T2 in order `tri`). Script `probe2.py`, log `sample_v3.log`.
- TESTED (34 n of S1, v1 ghost for n ≡ 1 mod 4): all conditions hold; every reordered five is
  zero-sum with gDefect = −8; `8·#F + 8 − 2h` ≥ 88 (m = 1 only), ≥ 760 with all fours;
  total / max size ≥ 2.75 (worst n = 4102, max = junk cell ≈ 9.0·N), growing linearly in N.
- TESTED (closed-form counts of the pure design, every n in [4096, 10^6]): `8·#F + 8 − 2h ≥ 84`
  (worst n = 4117), relative ≥ 0.00989·N (n = 5461), 0 negatives. Closed forms equal uniform.py's
  counts at the sample n with n mod 4 ≠ 1.
- PAPER (by hand): #F ≥ N/64 − 1, needT ≥ c3 + c7 ≥ N/16 + N/256 − 2, |T1| ≤ N/24 + 1,
  |S2| ≤ N/12 + 1 ⟹ 2h ≤ 0.1172·N + 8 and 8·#F + 8 ≥ N/8: margin ≥ 0.0078·N − 8 (≥ 56 at N = 8192).
- Not tested: n ≡ 1 (mod 4) under the v2 square gadget (counts shift by O(1)); the proof that
  max size ≤ total (crudely (L1−1)·N vs 2h·t2 ≈ 0.00298·N², factor ≈ 1.9 at N = 8192).

### 21:25 UTC — v2 interface (square gadget) read; attack prepared, NOT yet run
- Read `Obligations.lean` v2 (binary-final a6b1c0e / 1fa1262). PAPER (by hand, not machine-checked):
  with j = 3b, e = 3b², b odd, 3N/4 < 9b² ≤ N: j² = 9b² is odd with 4j² > N (not a binary base),
  e = 3b² is odd with 12b² > N and 2e = 6b² ≤ 2N/3 has odd part e, so e, 2e are exponents;
  {9b² | 3b², 6b²} is exactly the T1 triple a = 3b²; gadget defect 0 (j and j² odd, cell 0).
  The `ghost` field (j ∈ colKeys, 2n < 4j², j² ≤ 2n) is satisfiable; e, 2e ∈ expList is enforced
  only through `cover` (fine).
- CONJ (argued, brute force not run): an odd b exists for all N ≥ 8192, since the interval
  (√(N/12), √N/3] has length 0.0447·√N ≥ 2 once N ≥ 2005.
- `e1_uniform_v2.py`: E1's uniform.py patched for the gadget (drop T1 triple a = 3b², column 3b one
  cell shorter, 3j ghost removed). UNTESTED: it has not been executed yet.

### 2026-12-07 01:15–01:35 UTC — resumed; target switched to Design L (coordinator's decision)
- E1 is now the fallback; the E1 v2-gadget attack prepared on 12-06 (`e1_uniform_v2.py`) was never
  run and is superseded.
- TESTED / PAPER / LEAN items of this session are findings 4–12 above. Scripts: `lean_defs_v3.py`,
  `design_l.py` (my builder, v3 table with `--v3`, v4 by default), `summ_l.py`, `gadget_sweep.py`
  and `k8_sweep.py` (v3 table), `v4_sweep.py`, `designL_lean.py` (A's Lean definitions),
  `designL_lean_random.py`. Logs: `sample_designL.log` (v3 table), `sample_designL_v4.log`,
  `ineq_designL.log`, `gadget_sweep.log`, `k8_sweep.log`, `v4_sweep.log`,
  `sample_designL_lean.log`, `designL_lean_random.log`.
- LEAN (compiled by me from the branch files, `lake env lean`, exit 0, 0 errors):
  `Compose.lean` at binary-final 8753637: `composition` and `binary_of_partition` depend on
  [propext, Classical.choice, Quot.sound]; all 22 `#print axioms` lines are standard.

### 01:35–01:50 UTC — PartitionOK random run, PROOF.md count bounds, L2's Demand.lean, compiles
- Findings 15–19 above. New scripts: `cmp_eval.py`; logs `designL_lean_random.log`,
  `v4_sweep.log` (extended run), `cmp_eval.log`, `e2e_check2.log`.
- Fetched heads: binary-final 5e6b87f, binary-design 357e3b4, binary-residues cb9c0a3,
  binary-cover 3dfbf2f.
- PROOF.md diff 55970b7 → 357e3b4 read: only the "column 1 as single cells" paragraph ((K′)),
  the "Fit to `LayoutOK`" paragraph and labels are new; no error found (finding 16).

### 01:50 UTC — wrap-up ordered by the coordinator (early); what was read but NOT checked
- New commits seen at the last fetch, statements READ ONLY, not compiled by me:
  binary-final b98da15 (`designL_ghost`, `designL_parity`, `designL_lvDistinct`, `ctrsSw_sum`
  in `DesignL.lean`; the statements match the `ghost`, `parity`, `lvDistinct` fields, `parity`
  being about `dSizes` of `DPartition`, same text as `partSizes`);
  binary-residues a80718c (`designL_K : 4c + 2·L₁ ≤ 8·K8 + 8`, `designL_K'`, `designL_junk_le`
  (≤ 12), `designL_J`, `designL_cut`, `designL_cut_junk`, a second `designL_ghost`);
  binary-design 478dd1b (`RunCut.lean`, not read).
- MINOR (by reading, CONJ until someone checks it in Lean): `runCount r = (hi − lo)/d + 1` uses
  truncated subtraction, so an empty run (hi < lo) counts as 1 element and would emit a phantom
  junk cell `lo`. L2's `designL_chains` proves only the weak forms `lo ≤ hi + d` for R1, W, M′,
  M″, U, which allow an empty run. The `cover` proof therefore needs the strict forms
  `lo ≤ hi` for every run. They are true with large margins (TESTED, finding 9: every run has
  ≥ 61 elements for N ≥ 8192) and follow from C1–C5 by the same `omega`; for the two halves of
  M′, `designL_psq` plus parity already gives them.
- The second in-Lean `PartitionOK` batch (n = 4100, 4101, 4102, 4103, 4106, 4137, 4141, 8190,
  8229, 9729, 16385, 16386, 20003, 30000) was stopped unfinished; nothing from it is claimed.

## RESUME (written 2026-12-07 ≈01:50 UTC; a fresh referee can start here)
0. First: compile `Demand.lean` (binary-residues a80718c), `DesignLCheck.lean` (binary-final
   b98da15) and `RunCut.lean` (binary-design 478dd1b) alone and read the axiom lines; re-run the
   second `mk_parteval.py` batch listed in the dated log.
State: nothing falsified in Design L v4. Findings 1, 4, 7 were real gaps and are resolved by
interface v3/v4 and Design L v4. Open referee work, most valuable first:
1. Each time A (exp/binary-final) pushes a new `PartitionOK` field proof for `designL`: check that
   the statement is the field of `PartitionPart.lean` verbatim (no weakened copy, no extra
   hypothesis beyond `4096 ≤ n`), that `DPartition`/`dSizes`/`dExps` have been replaced by or
   proved equal to `Partition`/`partSizes`/`partExps`, compile the file alone
   (`lake env lean`), read every `#print axioms` line. `mk_parteval.py` builds a scratch file
   whose `okB_sound` ties a Bool evaluator to the real `PartitionOK`; extend its n list.
2. `chain` needs (K′) (8K₈′ + 8 ≥ 4c): only PAPER + TESTED (finding 16). When a Lean counting
   lemma for run lengths appears, check it counts quads actually placed in columns
   (`allq.take qNeed`), not all of `allq`; `bankLv` must be "≥ c − 1" for 4c (finding 10).
3. `sizesMatch` needs qNeed ≤ |allq| (surplus ≥ 0). TESTED only: cells₁ − junk ≥ 4 on
   N ∈ [8192, 2·10^6] (`v4_sweep.py`), surplus 1–3 quads at small n. This is the thinnest
   margin in the design; the hand argument is PROOF.md Lemma 3 (junk ≤ 12 ≤ 14 ≤ L₁ plus the
   cell count `designL_cell_count_D`); re-check it against any change of the piece table.
4. Integration: O1 (`Cover.O1_baseEnum_proof`, exp/binary-cover), L2's `Demand.lean`
   (namespace `BinaryDemand`), B's `Atoms.lean`/`Ineq.lean` all carry local copies of the
   definitions. In the final single file confirm there is exactly one copy of each definition,
   that the final theorem is `BinaryTheorem`/`Solution n` of the immutable `PowerProducts.lean`,
   and run `scripts/check.sh`.
5. Not done: E1 fallback under the v2 square gadget (`e1_uniform_v2.py` never run); sweeps
   beyond N = 2·10^6; `PartitionOK` runs for n > 60000 beyond a handful of n.
Re-run commands (each < 10 min, one process): `python design_l.py` (67-n sample, my builder),
`python v4_sweep.py 8192 2000000`, `python designL_lean.py`, `python designL_lean_random.py 480`,
`python e2e_check.py <n…>`, `python cmp_eval.py`.

## RESUME (older, superseded: paused 21:27 UTC on owner quota; resume after 01:10 UTC)
1. v2 square-gadget attack at n ≡ 1 (mod 4): write `lean_defs_v2.py` (copy `lean_defs.py`, change
   `isBase` to `x == j*j`, `colStart` = 1 iff n%4==1 and k==j, `layoutExps` += [e, 2e], no ghost
   size, `ghost` field = j ∈ colKeys ∧ 2n < 4j² ∧ j² ≤ 2n; or the v3 file if A has pushed it);
   adapt `check_e1.to_layout` to `e1_uniform_v2.build` (L['j'], L['e'] from `special`); run at
   n = 4097, 4101, 5397, 8193, 16385, random n ≡ 1 mod 4, with BSEL = 'max' and 'min', and at the
   boundary families n = (9b²+1)/2 (j² = N−1) and n = 6b²−1 (e just above N/4), both always
   ≡ 1 (mod 4). Brute-force existence of b for all n ≡ 1 (mod 4) in [4096, 10^6]. Check whether the
   construction still closes (junk count = L1, T2 count ≤ h, all fields incl. v3 bank).
2. M1 `origin/exp/binary-math:research/binary_math/MATH.md` and E1L
   `origin/exp/binary-e1layout:research/binary_e1layout/PIECES.md`: every floor/ceiling inequality
   at its boundary, exact evaluation N₀ ≤ N ≤ 10^6, slope argument by hand.
3. Target 4: compare the `Defs` copied into `Compose.lean` / `Cover.lean` / atoms / residues with
   `Obligations.lean` textually; read final theorem statements for vacuity.
4. Still open from target 1: "LayoutOK + O1 ⟹ Solution n" was only argued by hand against v1
   (no hidden hypothesis found; count identity #binary bases = n + [n%4=2] − [n%4=1] checked by
   hand). `Compose.lean` (1fa1262) claims it in Lean: verify its statement equals `Composition`.
