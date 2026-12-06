# Power Products

Erich Friedman's *Power Products* problem (Math Magic, December 2000).

> For every integer `n ≥ 3`, the integers `1, 2, …, 2n` can be partitioned into `n` ordered pairs
> `(aᵢ, bᵢ)` and split into two sides `lhs` and `rhs` such that
> `∏_{(a,b) ∈ lhs} a^b = ∏_{(c,d) ∈ rhs} c^d`.

Original statement: <https://erich-friedman.github.io/mathmagic/1200.html>

This repository holds the supplied starting materials for an autonomous research project on the
conjecture. The operating instructions — mission, proof-integrity rules, repository layout, git
workflow, research phases, evidence vocabulary — are in **[CHARTER.md](CHARTER.md)**.

**Picking this up?** Read [PROGRESS.md](PROGRESS.md) first, then
[research/plan_review.md](research/plan_review.md) (the research plan in force) and
[AGENTS.md](AGENTS.md).

## Status: PROVEN (Lean-certified)

`PowerProductConjecture`, as stated in the unmodified `PowerProducts.lean`, is proved in Lean 4:

```lean
theorem PowerProducts.power_products_proven : PowerProductConjecture   -- PowerProductsFinal.lean
```

Its transitive axioms are only `propext`, `Classical.choice` and `Quot.sound`; there are no `sorry`,
`native_decide` or custom axioms. The proof combines one kernel-checked certificate per `n` for
`3 ≤ n ≤ 5397` (`PowerProducts/Certificates/`, `Certs/`) with a general construction for
`n ≥ 5398` (`PowerProducts/W1.lean`). Details, the coverage argument, the axiom audit and build
measurements are in **[FINAL_PROOF.md](FINAL_PROOF.md)**. To verify from a fresh clone:

```bash
lake exe cache get && scripts/check_final.sh     # ≈ 2¼ h on 4 cores, 16 GB RAM recommended
```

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
- `certify_power_products.py` requires **sympy** (pinned in `requirements.txt`, installed in `.venv`
  here as sympy 1.14.0). As supplied it runs and certifies solutions for `n = 3..10`:
  n=3 0.00s, n=4 0.01s, n=5 0.20s, n=6 0.00s, n=7 0.20s, n=8 4.1s, n=9 26s, n=10 124s.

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
lake build                # main library; the final theorem is `lake build PowerProductsFinal`

# Python (the certifier needs sympy; .venv is gitignored)
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
.venv/bin/python certify_power_products.py

# All pre-commit checks: spec checksum, build, placeholder scan, axiom audit, Python certifier
scripts/check.sh          # uses .venv/bin/python when present
```

## Scope

The formal proof is the Lean code compiled by `lake build PowerProductsFinal` (see
[FINAL_PROOF.md](FINAL_PROOF.md)). Everything else — `research/`, `data/`, the Python generators
in `scripts/`, experiment branches and write-ups — is the research that produced it and is not
part of the proof. Python is used only to *find* certificates; Lean re-checks every one.
