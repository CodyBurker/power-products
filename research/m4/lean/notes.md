# M4 stage 1 in Lean (branch `m4/lean`): status notes

Goal: `power_products_ge_6698 (n) (hn : 6698 ≤ n) : Nonempty (Solution n)` (A ≥ 12810), from
`research/m4/levers/report.md` §4 stage 1 (quads, lever b1, + M3 certificates extended down).

## Build

Modules live in `research/m4/lean/M4/` (module names `M4.*`), compiled against master's built
library by `research/m4/lean/mk.sh <Name>` (writes `.build/M4/<Name>.olean`, gitignored; later
modules import earlier ones). One Lean process at a time.

## Spec list (`M4/Interfaces.lean`, namespace `PowerProducts.M4I`)

| node | spec | status |
|---|---|---|
| L0+E | `LayoutSpec4` (n ≥ 6698 ⇒ A ≥ 12810, room on [12810, 16121]) | open |
| N | `LadderSpec4` (NEED ≥ 8058, regime 0, `33 ≤ |Lad|`, `NEED ≤ ΣQ + 1`) | open |
| X | `XSpec4` (exports `S g` with `HullFitS`, `otherNB ≤ 18`) | open |
| Q | `TwQSpec` (odd shapes → quad remainder `twQ`) | open |
| T | `TwinSpec4` ((T1) twin pairs ≥ 45, (T2) weak Sidon remainder) | open |
| Z | `ZSpecW twQ 221 105 93` (W1's `ZSpecW`, copied verbatim) | open |
| M | `m4_of_specs` | see below |
| generic | `M4/Quads.lean`: `weak_sidon`, `noquad_sum_bound`, `hull_noquad_bound`, `quad_extract`, `noQuad_of_noQuadL`, `cancel_quads` | PROVEN |

## Design decisions / deviations from the report

* **Twin count `twQ` depends on `Rest` only** (coordinator request: plug into W1's
  `ZSpecW tw c₁ c₂ c₃`). `twQ Rest = quadRem (odd non-block shapes)` if
  `twinlessNB Rest + 91 ≤ |Rest|`, else `twinlessNB Rest`.
* **No capacity term H.** The report's (T) is `nsq + 3 + max(ΣK − 4H, Σ min(K, Sid)) + 19 ≤ #AB`
  with the per-type capacity H. In Z the pair-pairs are formed from the non-AB key pairs by type
  (`exists_key_pairs` on the pairs): at most 45 pairs stay unpaired (distinct non-AB types). If
  the quads exceed the pair-pairs, all pair-pairs are used and the ≤ 45 leftover pairs need only
  45 twin pairs. Hence (T) splits into (T1) "Rest has ≥ 45 twin pairs"
  (`Σ|S_g| + 159 + n̄sq ≤ #gadgets`, margin 487 at A = 12810) and (T2) the weak-Sidon bound
  (`Σ Sid'_g + 28 + n̄sq ≤ Φ₆ + Φ₁₀ + Φ₁₈`, margin 383 at A = 12810, crude Sid' without the
  admissibility ranks). Both from `check_t4.py`. Each holds on [12810, 16121] by one interval.
* Ladder: `NEED ≤ ΣQ + 1` instead of `NEED ≤ ΣQ` (Lemma 10 only needs this); removes the M3
  exception NEED = 12179, so `RoomOK`/`Dbar` stay unchanged.
* Room grid: 47 intervals on [12810, 16121] (`room_grid.py`), report said 45. Pointwise check
  fails last at 12809 (confirms A0 = 12810). `gc(12809) = 1675` ⇒ n ≤ 6697 for A ≤ 12809 (all r).

## Status update (latest)

All nodes are PROVEN. `M4/Main.lean`: `power_products_ge_6698` (standard axioms). W1 deliverables:
`M4ZQ.lemmaZ_q`, `M4ZQ.lemmaZ_q_m3` (ZSpecW twQ), `M4W.twinCountQ` (TwinCount with the >= 45
twin-pairs premise), `M4W.twinless_W1`. See STATUS.md for details and what remains open.
Compile times: about 7-17 s per module (warm), about 3 min cold.
