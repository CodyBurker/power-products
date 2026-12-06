import PowerProducts.W1.LadW1
import PowerProducts.W1.W1Closed

/-!
# W1 closed: every `n ≥ 5398` has a solution

* `5398 ≤ n < 6698`: W1 with the layout agent's `W1L.layoutW_5398 : LayoutW 5398 10332 457`,
  H3's pool ladder (`ladPickU_33`), Stage 1's `M4W.twinCountQ` and `M4ZQ.lemmaZ_q_m3`, and the
  numeric check `numWU_q` (`TBq ≤ 523` for `A ≤ 12821`; `n < 6698 ⇒ A ≤ 12821`).
* `n ≥ 6698`: `power_products_ge_6698` (PowerProducts.M4).
Origin: `research/m4/structure/lean/W1Final.lean` (branch `m4/structure`, commit 4e49d07).
-/

namespace PowerProducts
namespace W1

theorem layoutW_5398 : LayoutW 5398 10332 457 := W1L.layoutW_5398

/-- **Power Products for every `n ≥ 5398`.** -/
theorem power_products_ge_5398 : ∀ n, 5398 ≤ n → Nonempty (Solution n) := by
  intro n hn
  rcases Nat.lt_or_ge n 6698 with h | h
  · have hTQ : TwinCountQ 10332 M4I.twQ M4W.TBq :=
      fun E L A hi Atop kh B SQ LP SQW R1 _ =>
        M4W.twinCountQ E L A hi Atop kh B SQ LP SQW R1 (Nat.zero_le _)
    have hN : NumWU 10332 12821 221 105 93 M4W.TBq (fun _ => 33) :=
      fun A hA hA1 => numWU_q 33 (by norm_num) A (by omega) hA1
    exact w1_of_partsLUU 5398 6698 10332 12821 221 105 93 M4I.twQ M4W.TBq 33 (by norm_num)
      (by norm_num) layoutW_5398 ladPickU_33 hTQ hN
      (fun n r A hn hr hc => A_le_of_count hn hr hc) M4ZQ.lemmaZ_q_m3 n hn h
  · exact power_products_ge_6698 n h

end W1
end PowerProducts

