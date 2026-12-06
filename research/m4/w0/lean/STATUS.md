# W0 H2 status (branch w0/lean-small)

All W0 H2 tasks are done. Everything listed below is proven, with axioms propext,
Classical.choice and Quot.sound only.

- `GreedySigns.lean` (about 14 s): `greedy_signs`, `target_bound_greedy3/2`, `targetSpecG3/2`,
  `tsig3`/`tsig2`, `zSpecW_of_tsig`, `zSpecW_greedy3 : ZSpecW twinlessNB 44 43 44`,
  `zSpecW_greedy2 : ZSpecW twinlessNB 221 25 26`.
- `RunPatch.lean` (about 30 s): `runSpec : RunSpec`, the window-free parity fix, using runs of
  20 + 24 cells and at most |LP| + 3 shapes.

Open: nothing in this directory.

Possible next steps (for others):
- Wire `runSpec` into the phase-2 assembly in place of `WindowSpec`.
- Move the files into `PowerProducts/` after `scripts/check.sh`.
