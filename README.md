# Power Products

Erich Friedman's *Power Products* problem (Math Magic, December 2000).

> For every integer `n ≥ 3`, the integers `1, 2, …, 2n` can be partitioned into `n` ordered pairs
> `(aᵢ, bᵢ)` and split into two sides `lhs` and `rhs` such that
> `∏_{(a,b) ∈ lhs} a^b = ∏_{(c,d) ∈ rhs} c^d`.

Original statement: <https://erich-friedman.github.io/mathmagic/1200.html>

This repository holds the supplied starting materials for an autonomous research project on the
conjecture. The operating instructions — mission, proof-integrity rules, repository layout, git
workflow, research phases, evidence vocabulary — are in **[CHARTER.md](CHARTER.md)**.

## Contents

| File | What it is |
| --- | --- |
| `CHARTER.md` | The research charter. Authoritative operating instructions. |
| `PowerProducts.lean` | Lean 4 specification (core only, no Mathlib) plus certificates for `n = 3, 4, 5, 6`. |
| `certify_power_products.py` | Python discovery/certification tool: prime-exponent verification, backtracking search, Lean theorem emission. Untrusted by design. |
| `SHA256SUMS` | Checksums of the three supplied files as received, before any modification (state at import commit `64a9506`; `CHARTER.md` has since been amended). |

The supplied files are committed **unmodified**. Per the charter, the specification is immutable;
any defect found in it must be documented and corrected separately, never silently edited.

## Status of the supplied materials

Verified so far (independent of the charter's research phases):

- `PowerProducts.lean` compiles cleanly with **Lean 4.36.0** — no errors, no warnings.
- All four certificates (`n = 3..6`) are `by decide`, and `#print axioms` reports *"does not
  depend on any axioms"* for each. No `sorry`, no `native_decide`.
- The certificates check out under independent big-integer arithmetic, and each uses `1..2n`
  exactly once.
- `certify_power_products.py` requires **sympy**; with an equivalent `factorint` it runs as
  documented and finds verified solutions for `n = 3..8` (see `RESEARCH_LOG.md` once started).

Known observations about the source material:

- Friedman's published `n = 6` line (`12⁷ · 3¹⁰ = 6⁷ · 8¹ · 2⁴ · 9⁵`) reuses the exponent `7` and
  never uses `11`, so it is not a solution to the stated problem — it is the trivial identity
  `12⁷ = 6⁷ · 2⁷` combined with `3¹⁰ = 9⁵`. The `n = 6` certificate in `PowerProducts.lean`
  (`1¹² · 2¹¹ · 3¹⁰ · 6⁴ = 9⁷ · 8⁵`) is a genuine solution.
- `PowerProducts.lean` is deliberately core-only; Mathlib is pinned as a project dependency for
  the library lemmas that will be built on top of it (factorization, valuations).

## Reproducing

The repository is a Lake project pinned to **Lean 4.36.0** (`lean-toolchain`) and **Mathlib
`v4.36.0`** (`lakefile.toml`, exact commit in `lake-manifest.json`). `PowerProducts.lean` is the
library root and itself imports nothing beyond Lean core.

```bash
# Lean toolchain (elan reads lean-toolchain)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
source ~/.elan/env
lake exe cache get        # prebuilt Mathlib (~7 GB in .lake/); never build Mathlib from source
lake build

# Python (needs sympy)
python3 -m pip install sympy
python3 certify_power_products.py

# All pre-commit checks: spec checksum, build, placeholder scan, axiom audit, Python certifier
scripts/check.sh
```

## Scope

Nothing here is a proof of the conjecture. `PowerProductConjecture` remains **UNRESOLVED**: the
repository contains a formal statement and finitely many verified instances. Per the charter, a
result is only PROVEN when Lean has verified it and its axioms have been audited.
