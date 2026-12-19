# paper/ — log of the PAPER agent (sprint 2, 2026-12-19/20)

Files: `power_products.tex` (source), `power_products.pdf` (built, committed), `Makefile`
(`make`, `make checks`), `checks/*.py` (referee checks; untrusted discovery aids, NOT proofs).
Labels as in `research/binary_final/AGENT_RULES.md`: LEAN, TESTED, PAPER, OPEN.

## Status (2026-12-19, end of first full draft)
- All sections written (1 intro + reading guide, 2 reduction + n = 12 example, 3 groups + table
  of shapes, 4 absorber, 5 Design L with running example n = 4096, chains table and Figure 1,
  6 balance of 2, 7 small n, 8 formalization + Lean map table, 9 remarks, notation table).
  16 pages. Builds without warnings or overfull boxes.
- `\leanstatus` (preamble) = "the theorem for n ≥ 4096 is completely formalized and
  kernel-checked; its combination with the certificates into the full statement is formalized,
  and its final compilation is in progress" (main session, 2026-12-19). Update when
  `power_products_binary` compiles. The Lean-map table row "Main Theorem" also says
  "(final compilation in progress)": remove that too.
- `\repo` (preamble) = placeholder "[repository to be supplied]"; author line is a placeholder.

## Referee checks (TESTED)
- `checks/params.py 4096 1000000`: every constant/inequality of Sections 5-6 in closed form
  (C1-C5, I1-I6, chain well-formedness, root lemma incl. the window bounds, the exact count
  4(Q_s − Q_d) = C_1 − |J|, |J| ≤ 12, the odd-element count, K bound, size bounds): 0 failures
  for all n in [4096, 10^6]; max |J| = 11. ~25 s.
- `checks/construct.py`: independent re-implementation from the PAPER text (not verify.py):
  builds bases/exponents, families, runs, filling, parity switch, coin chain, signs; checks
  1..2n used once and every prime balanced. All n in [4096, 20000]: 15905 values, 0 failures
  (`checks/construct_4096_20000.log`), plus samples up to 131071, all residues. Also succeeds
  for every n in [1914, 4095] (some failures below 1914; quoted in Section 9).
- `checks/example12.py`: the n = 12 example of Section 2.
- `checks/small_n.py`: plain-Python check of stored solutions for 3 ≤ n ≤ 4095: 4091 checked,
  0 invalid; n = 1792, 1793 exist only in the packed Lean encoding (Certs/N0179x.lean).
- `checks/running_example.py`, `checks/figure_chains.py`: numbers/figure for n = 4096.

## Gaps, doubts and differences found (referee notes)
1. **Paper vs PROOF.md: count bounds.** PROOF.md (C1)-(C3) use `≤ … + 4/+3`; the paper uses the
   sharper strict bounds from `#{k ≥ 3 : L_k ≥ j} < N/2^j` (odd k in [3,u] < u/2):
   m < 11N/128 + 3, F < 9N/512 + 2, H < 9N/1024 + 2. All re-derived by hand and TESTED. PROOF.md's
   versions are also correct (weaker).
2. **Inequalities restated in the form actually needed**: (I2) 4a ≤ N/4 − 5, (I3) 2a + 4c ≤ N/4 − 3,
   (I4) … ≤ N/2 − 14, (I6) 2a + 8H + 25 ≤ N/4 (PROOF.md: −8, −5, −30, −31 versions, stronger than
   needed). (I5) has a one-line proof 4a − 4F − 2c − 2 = 4T − 6c − 2 > N/16 − 10 from (C4) only.
3. **A- and C-triples are one shape** T(x,y) = (x, −(x+y), y), δ = y − x (Lean `tri` and `ctr`
   are the same up to naming). The paper uses one shape; PROOF.md has two table rows.
4. **Coin 1 placement**: PROOF.md writes (x₁+3, x₁+4, x₁, x₁+1) with signs (−,+,+,−) (defect +1);
   Lean `coins` uses loose(x₁, x₁+3, 1) = (x₁+1, x₁, x₁+4, x₁+3) (defect −1). Both size 1. The
   paper follows Lean: all three coins are loose quads Λ.
5. **Column 1**: the paper keeps surplus quads as groups on column 1 (defect 8 still counts in
   K); Lean dissolves them into single cells (Remark 6.5 explains why both work; the K bound has
   room, TESTED with surplus subtracted). PROOF.md §5 does the dissolved version.
6. **(T) and maxBound**: the paper uses one bound: every size ≤ N²/512 ≤ 4c(c−1)
   (groups ≤ 15N, cells ≤ (L₁−1)N, 512 L₁ ≤ N). Same as Lean `designL_maxBound`.
7. **Coin chain**: the paper uses 1, 2, 4, 8^K, (4c)^(c−1) only; Lean adds a level 16
   (harmless, not needed).
8. **Count lemma**: paper derives 4(Q_s − Q_d) = C₁ − |J| from |𝔅| = |𝔈| = n plus the chain
   partition (as PROOF.md Lemma 3). Lean (`count_identity`) counts run elements directly by a
   closed formula and gets disjointness of the cover by counting + surjectivity. Both noted in
   Section 8.
9. **Root lemma**: PROOF.md's step "For p ≥ 63, 4p + 21 ≤ 6p²/87" is correct but tight (p = 63:
   273 ≤ 273.7). The paper uses p ≥ 73 and 8p² ≥ 584p ≥ 512p + 2560. Also the paper's bound
   ξ + 4F < 81N/128 + 10 (PROOF.md: +14) — both fine.
10. **Stored certificates**: `PowerProducts/Certificates/Stored/*.lean` for some n (e.g. 515) do
   not parse as complete plain lists with my regex (the stored lists are probably only part of
   the solution, combined with cube data). `small_n.py` therefore prefers
   `data/cube_solutions/`. Not a gap in the proof (the Lean kernel checks them).
11. **Bibliography**: only Friedman's page is in `research/literature.md`. The entries for Lean 4
   (de Moura–Ullrich, CADE 28, LNCS 12699, 2021) and Mathlib (CPP 2020) are standard and
   correct to my knowledge but are NOT in the repo's literature notes; the owner may want to
   confirm or drop them. Brown's 1961 note on complete sequences (cited in the old draft) was
   left out (not verifiable in the repo); the complete-sequence lemma is proved in full.
12. **LEAN_MAP.md** (written by FINAL before Count landed) still lists Count as open; the paper's
   Table 4 uses `designL_count`, `count_identity`, `binaryTheorem` (Main.lean) per the main
   session's message.
13. **Environment**: no TikZ/pgf/cleveref/enumitem locally; Figure 1 uses the LaTeX `picture`
   environment, generated by `checks/figure_chains.py`.
14. No mathematical error found in PROOF.md v4 or between PROOF.md and DesignL.lean (apart from
   the cosmetic coin-1 placement). Every claim of the paper is proved in the paper; the only
   non-hand-checkable input is the list of explicit solutions for 3 ≤ n ≤ 4095.

## Log
- 22:30 UTC: skeleton + Sections 1-2. params.py (TESTED, 0 failures to 10^6).
- ~23:00: Sections 3-4. ~23:40: Sections 5-6, figure, running example. construct.py.
- ~00:30: Sections 7-9, notation table, Lean map; leanstatus updated per main session.
