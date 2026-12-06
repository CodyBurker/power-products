# LOG — agent E2, odd-column families (branch `exp/elegant-odd`, dir `research/elegant_odd/`)

Labels: CONJ / TESTED (range) / PAPER / LEAN (file, theorem, axioms).

## 2026-12-06 — start

Task: explicit affine families for the odd-size exponent groups (sizes 5, 7) of the binary design
(`research/elegant/`), coverage proofs with an explicit boundary, Lean lemmas.
Rules: `RULES.md` (copy of the common brief).

Convention check (PAPER, from `binary_families.py` and `proof_draft.md` §1): a column k with
L(k) cells k·2^i ≤ N receives one exponent per cell, so its signed zero-sum group has size
exactly L(k) (not L − 1). Column 1 is free ("sink").
