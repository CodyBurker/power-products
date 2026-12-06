# M4 status (shared tracker: sections "Levers" = research/m4/levers/, "Structure" = research/m4/structure/)

Labels: EXPERIMENTAL = a construction run + exact verifier passed for every n in the stated range;
ARGUED = paper argument with numerically CHECKED worst-case conditions; LEAN = certified in Lean.

| threshold (general theorem, n >= n0) | value | where |
|---|---|---|
| best Lean-certified | n0 = 8462 (A0 = 16122) | `PowerProducts/M3.lean` `power_products_ge_8462` |
| best mathematically argued (Levers, M3 family) | n0 = 5654 (A0 = 10810): quads + exact swap top + patch split; stage 1 (quads only, room as in Lean) n0 = 6698 | `research/m4/levers/report.md` §0, §2 |
| best experimentally demonstrated (M3 family, Levers) | every n in [5534, 12000] (construct_v3: quads + patch split, exact verifier) | `research/m4/levers/sweep_v3_4800_12000.log` |

## Levers (research/m4/levers/, branch m4/research)

* **Binding constraints (worst case, A descending from 16122):** (T) twin supply fails first
  (below 16122); then the Lean-only ladder domain NEED > 12179 (below 13810); then room (R) (below
  12810, n 6698); then ones (O) (below 9186) and targets (Tg) (below 7362). Details: report §1.
* **Key new lever b1 (zero-sum quads):** twinless squares (g, q_a), (g, q_b), (g, q_c), (g, q_d)
  with q_a + q_b = q_c + q_d cancel on two same-type non-AB pairs (orientations (g, q), (-g, -q)
  as for twins). The remainder per gap family is weak-Sidon, so q_i >= q_1 + ceil(i(i-1)/4)
  (Lean scratch: `research/m4/levers/lean/WeakSidon.lean`, `weak_sidon`, standard axioms).
  (T) then holds for every A >= 6624: it never binds again in this family. ~800 Lean lines.
* **Stages:** (1) b1 + extended certificates: n0 = 6698 (A0 = 12810), room form unchanged;
  (2a) + room with exact swap top A' = m k' (~50 intervals): n0 = 5970;
  (2b) + patch 68 when no gap > 10: n0 = 5654. Floor of the family ~ n 5500 (room: X filler 200 +
  patch + ladder in (Atop, hi] of length ~0.046A).
* **Promising next:** a provable source of X blocks outside the designed region (would remove
  200 integers of the room; floor -> ~ n 4030, then (Tg) at n 3830).
* **Rejected:** D2 half-AB pairs (works, (T) from A = 10326, but same Lean cost as b1 and dominated
  by it); joint bound over gap families; exact per-A twinless counts (= per-n certificates);
  twins across families / near-twins (no worst-case guarantee); per-A |X| and per-A big-gap
  refinements (gain ~300 in A each, need non-monotone per-A data).

## Structure (research/m4/structure/)

(maintained by the other agent)
