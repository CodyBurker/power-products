# loss(X) measurement — fast, and the asymptotic capacity margin

Measurement only. Nothing here is PROVEN; the counting model is the same asymptotic one used in
`research/cube_gadgets.md` (capacity ≈ N·(1 − (48/210)·c), c = Σ_X loss(X)/(X(X+1))).

## Why this is cheap

1. **The sum telescopes.** `Σ_X 1/(X(X+1)) = 1/m` for the tail beyond `m`, so once every 7-smooth
   `m ≤ M` is measured, the residual uncertainty is at most `maxloss/M`. At M = 10⁴ that is
   **0.0022**. No large-X sweep is needed to pin `c`.
2. **The exact maximum packing is not needed.** A constructive rule gives
   `coverage_rule ≤ coverage_max`, hence `loss_rule ≥ loss_max`, hence `c_rule ≥ c_true`, hence
   **`capacity_rule ≤ capacity_true`** — a *lower* bound on capacity, which is the direction a
   proof needs. So the packing can be a fast greedy, not an ILP.
3. `loss(X)` only changes at 7-smooth `X`; the sweep runs over those 338 values below 10⁴.

## Convergence (files: `convergence_1e4.txt`, produced by `c_convergence.py 10000`)

| measured to m ≤ | partial c | tail bound | c + tail | capacity |
|---|---|---|---|---|
| 10 | 1.86230 | 2.2000 | 4.06230 | 0.07147 |
| 30 | 1.87763 | 0.7333 | 2.61097 | 0.40321 |
| 100 | 1.91164 | 0.2200 | 2.13164 | 0.51277 |
| 300 | 1.92436 | 0.0733 | 1.99770 | 0.54338 |
| 1,000 | 1.93182 | 0.0220 | 1.95382 | 0.55341 |
| 3,000 | 1.93118 | 0.0073 | 1.93852 | 0.55691 |
| **10,000** | **1.93438** | **0.0022** | **1.93658** | **0.55735** |

- **c ≈ 1.934** against the threshold **c\* = 2.1875**.
- **Capacity ≈ 0.557 N** against the 0.5 N required: **margin ≈ 11%**, and the tail beyond 10⁴ is
  at most 0.0022, so this is not a small-M artefact.
- This is an **upper** bound on the true `c` (the greedy is weaker than the optimum), so even with
  a suboptimal *explicit rule* the margin survives.

## The exact maximimum packing is also very efficient (validation)

`validation_vs_exact_cpsat.txt` compares this greedy against the exact CP-SAT `max_pack` used in
`research/scratch/parallelogram_cover_p.py`:

| X | \|S\| | exact cover | greedy cover | loss exact | loss greedy |
|---|---|---|---|---|---|
| 10 | 10 | 8 | 8 | 2 | 2 |
| 30 | 22 | 20 | 16 | 2 | 6 |
| 100 | 46 | 44 | 44 | 2 | 2 |
| 168 | 61 | 60 | 56 | 1 | 5 |
| 300 | 82 | 80 | 80 | 2 | 2 |
| 600 | 113 | 112 | 112 | 1 | 1 |

Exact loss is **1–2** everywhere measured, matching the values recorded in RESEARCH_LOG. The
greedy trails the optimum by a mean of 1.88 cells over 17 prefixes, which is why its own loss
climbs (2, 4, 6, 8, … 22 at m = 10⁴) without affecting `c`: the weights `1/mᵢ − 1/mᵢ₊₁` shrink
faster than the loss grows.

## What this does and does not settle

- **Does:** the capacity inequality `capacity > 0.5 N` holds with ~11% margin in the asymptotic
  model, robustly enough to survive a crude packing rule. The 0.537 measured at N = 12000 is not a
  small-N artefact; the limit is ≈ 0.557.
- **Does not:** turn the counting model into a proof. Capacity is still an asymptotic approximation
  (column counts ≈ N/(X(X+1)), density 48/210), the twin-column pairing and exact counts are still
  ignored, and no bounded-loss lemma has been proved.

## Reproducing

```bash
.venv/bin/python research/loss/c_convergence.py 10000          # ~7 min on 4 cores
.venv/bin/python research/loss/validate_greedy.py              # greedy vs exact CP-SAT
```

`loss_sweep.py` is the parallel, resumable variant (claims by m, appends JSONL, restart-safe) for
larger bounds if anyone wants them; at M = 10⁴ the tail is already 0.0022, so it is not needed for
the margin question.
