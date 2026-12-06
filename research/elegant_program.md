# Elegant-proof research program (started 2026-12-06)

The conjecture is PROVEN in Lean (`power_products_proven`, FINAL_PROOF.md). That proof stays
untouched on master. This program looks for a *substantially simpler* proof, independent of it.

**Success measure** (lower is better): number of essential mathematical ideas; number of
exceptional cases; number and size of numerical constants; length/complexity of the human-readable
proof; size of any finite verification. Lowering a threshold counts only if it simplifies.

**Evidence labels** (every log entry carries one): CONJ (conjecture), TESTED (computation, with
range), PAPER (human proof written out), LEAN (kernel-checked, file and axioms named). An alternative
complete proof counts only when fully Lean-certified against the unchanged spec.

## Workstreams (one branch and one directory each)

| # | Topic | Branch | Directory | Log |
|---|-------|--------|-----------|-----|
| E1 | Binary construction: a uniform zero-sum partition theorem that removes the CP-SAT repair window | `exp/elegant-proof` | `research/elegant/` | `research/elegant/LOG.md` |
| E2 | Explicit affine families for odd-sized exponent groups (5, 7): coverage and boundary conditions | `exp/elegant-odd` | `research/elegant_odd/` | `research/elegant_odd/LOG.md` |
| E3 | Classification of universal power-product identities on small groups; a universal tiling theorem | `exp/elegant-identities` | `research/elegant_identities/` | `.../LOG.md` |
| E4 | Stronger inductive invariants (not naive extension) | `exp/elegant-induction` | `research/elegant_induction/` | `.../LOG.md` |
| E5 | Replace the multidimensional absorber by a one-dimensional one | `exp/elegant-absorber` | `research/elegant_absorber/` | `.../LOG.md` |

Starting point for all: `exp/elegant-proof` (`research/elegant/results.md`: binary design R1–R8,
universal identities R6, obstructions N1–N3). Computation is for discovery (patterns, obstructions),
never a substitute for a general proof. Each workstream keeps a `SCORECARD.md` with the current
best candidate proof's ideas / exceptional cases / constants / page estimate.

## Sprint plan (2026-12-06 20:20 UTC → 02:40 UTC): a 5-page proof underpinned by Lean

Results so far: E1 search-free binary construction (TESTED n ∈ [401, 5098]); E2 odd run (LEAN
coverage); E3 classification (LEAN) — paused; E4 doubling lemmas (LEAN) — paused; E5 absorber (LEAN).

Tracks: A integration + conditional Lean theorem (`exp/binary-final`); B design simplification for
the paper, time-boxed 90 min (`exp/binary-design`); C/D obligation proofs (paper, then Lean), split
per obligation once A has stated them; P the paper (`exp/paper`, `research/paper/`); R independent
referee of the paper proof. Gates: T+1:45 design freeze (E1 as is, or B's variant only if strictly
simpler and numerically verified); T+4:30 no new mathematics; T+6:00 everything pushed, handoff
current. Target theorem: `∀ n ≥ n₀, Nonempty (Solution n)` by the binary design with n₀ ≤ 5398,
then an alternative final theorem using the existing certificates below n₀.
