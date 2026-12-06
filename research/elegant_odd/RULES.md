## Common rules (all elegant-proof workstreams)

Repository: /home/user/power-products (Lean 4 + Python). The Power Products conjecture: for every n ≥ 3, split 1..2n into n ordered pairs (a, b) on two sides with equal ∏ a^b. It is already PROVEN in Lean on master (`power_products_proven`, FINAL_PROOF.md), but by a heavy proof: 4397 per-n certificates plus a large general construction (M3/M4/W1 with gap pairing, twinless counting, ladders, windows and a 4-dimensional absorber over the primes 2, 3, 5, 7). **Do not touch master or that proof.**

The new goal is a substantially more elegant proof, independent of the existing one. Measure success by:
- the number of essential mathematical ideas;
- exceptional cases;
- numerical constants;
- the length and complexity of the human-readable proof.

Do not optimise thresholds or certificate throughput unless that simplifies the mathematics. Use computation for discovery (symbolic patterns, structural obstructions), never as a substitute for a general proof. Formalise promising lemmas in Lean.

Read first:
- research/elegant_program.md (on master);
- on branch exp/elegant-proof: research/elegant/README.md, results.md, ideas.md, proof_draft.md and Binary.lean.

The latter contain:
- the binary design (only the prime 2: bases with odd part ≤ N/4, column zero-sum rule (Z) plus a global 2-adic balance (D), proved in Lean as `column_design_balanced`);
- universal identities (R6);
- the obstructions N1–N3.

Log rules:
- Keep LOG.md in your directory, appending dated entries. Every claim carries exactly one label:
  - CONJ (conjecture);
  - TESTED (computation; give the range);
  - PAPER (human proof written out in the log or a .md);
  - LEAN (kernel-checked; give file, theorem name and the `#print axioms` output).
- Keep SCORECARD.md in your directory: the current best candidate argument, with its essential ideas, exceptional cases, constants and estimated page count, plus a short list of dead ends. Record dead ends in LOG.md too.

Lean:
- Toolchain Lean 4.36.0 and Mathlib v4.36.0. Run `export PATH=$HOME/.elan/bin:$PATH`. Check a scratch file with `cd /home/user/power-products && lake env lean /ABS/PATH/File.lean`. That works for files importing Mathlib and PowerProducts.* modules that are already built; your worktree has no .lake.
- Never run `lake build` of Certs and never let Lake rebuild Mathlib.
- No sorry, admit, native_decide, axiom, implemented_by or @[extern]. `decide +kernel` is fine.
- Only propext, Classical.choice and Quot.sound may appear in `#print axioms`.
- Lean files go in your directory, not in PowerProducts/.

Machine: 4 cores and 15 GB RAM, shared by 5 research agents.
- Any search uses at most 1 core and about 2.5 GB, with a timeout.
- No long background jobs without a time limit.
- Check one Lean file at a time.

Git: work only on your branch and only in your directory.
- Commit and push at least every 15–20 minutes and after every meaningful result:
  `git add <dir> && git commit -m "…" -- <dir> && git push origin HEAD:<your branch>`
- Never push to master; never force-push.
- End every commit message with these two lines:
  Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
  Claude-Session: https://claude.ai/code/session_01H563APhxShmEAJZf6ZMGvQ
- The session can stop without warning, so keep LOG.md and SCORECARD.md current in every commit so that a fresh agent can continue from GitHub alone.

Reporting: when you reach a substantial result or a clear dead end, send a short report (SendMessage to "main") with what is LEAN, PAPER, TESTED and CONJ, and the scorecard. Then continue unless the result is final. Your final report should state: the best candidate argument and its scorecard; what is proven at which level; obstructions found; and the recommended next step.
