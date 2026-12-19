import PowerProducts.Cancel
import PowerProducts.Pairing
import PowerProducts.Twinless
import PowerProducts.TwinlessLag
import PowerProducts.AbsorbAll

/-!
# M4 lever b1: zero-sum quads (generic lemmas)

`research/m4/levers/report.md` §2.1. Everything here is independent of the M3 constants (any gap
family, any list of squares), so that other workstreams can reuse it.

* `NoQuad S`: no four distinct elements of `S` with `a + b = c + d` ("weak Sidon").
* `weak_sidon`: `|S| (|S| − 1) ≤ 4 (M − m)` for `S ⊆ [m, M]` (from
  `research/m4/levers/lean/WeakSidon.lean`).
* `noquad_sum_bound`: `|S| m + sidF |S| ≤ Σ S` for `S ⊆ [m, ∞)`, `sidF k = Σ_{i<k} ⌈i(i+1)/4⌉`.
* `hull_noquad_bound`: hulls `[a, a + q + g] ⊂ [lo, hi]` (ordered, disjoint) with distinct
  `q ≥ g + 1` forming a `NoQuad` set: `lo + k (2g + 2) + sidF k ≤ hi + 1`.
* `quad_extract`: any list splits into quads (four elements with equal `P` and
  `Q a + Q b = Q c + Q d`) and a remainder without such a quad (`NoQuadL`).
* `cancel_quads`: four gadgets of one type with the four squares of a quad (equal min side, max
  sides with `Q_a + Q_b = Q_c + Q_d`) have total defect 0.
-/

namespace PowerProducts
namespace M4Q

/-! ## Weak Sidon sets -/

/-- No four distinct elements with `a + b = c + d`. -/
def NoQuad (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a + b ≠ c + d

theorem NoQuad.mono {S T : Finset ℕ} (h : NoQuad S) (hT : T ⊆ S) : NoQuad T :=
  fun a ha b hb c hc d hd => h a (hT ha) b (hT hb) c (hT hc) d (hT hd)

/-- Pairs `(a, b)`, `a < b`, of elements of `S`. -/
def pairsLT (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2)

/-- Each difference value is taken by at most two pairs. -/
theorem fibre_le_two (S : Finset ℕ) (hS : NoQuad S) (d : ℕ) :
    ((pairsLT S).filter (fun p => p.2 - p.1 = d)).card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hlt
  simp only [pairsLT, Finset.mem_filter, Finset.mem_product] at hx hy hz
  obtain ⟨⟨⟨hx1, hx2⟩, hxl⟩, hxd⟩ := hx
  obtain ⟨⟨⟨hy1, hy2⟩, hyl⟩, hyd⟩ := hy
  obtain ⟨⟨⟨hz1, hz2⟩, hzl⟩, hzd⟩ := hz
  have key : ∀ p ∈ S, ∀ q ∈ S, p < q → q ≠ p + d → p + d ∈ S → q + d ∈ S → False := by
    intro p hp q hq hpq hne hpd hqd
    exact hS p hp (q + d) hqd (p + d) hpd q hq (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have ex : x.2 = x.1 + d := by omega
  have ey : y.2 = y.1 + d := by omega
  have ez : z.2 = z.1 + d := by omega
  have dpos : 0 < d := by omega
  have nx : x.1 ≠ y.1 := fun h => hxy (Prod.ext h (by omega))
  have ny : x.1 ≠ z.1 := fun h => hxz (Prod.ext h (by omega))
  have nz : y.1 ≠ z.1 := fun h => hyz (Prod.ext h (by omega))
  rw [ex] at hx2; rw [ey] at hy2; rw [ez] at hz2
  rcases lt_trichotomy x.1 y.1 with h1 | h1 | h1 <;>
  rcases lt_trichotomy x.1 z.1 with h2 | h2 | h2 <;>
  rcases lt_trichotomy y.1 z.1 with h3 | h3 | h3 <;>
  first
  | omega
  | (by_cases e1 : y.1 = x.1 + d
     · exact key x.1 hx1 z.1 hz1 (by omega) (by omega) hx2 hz2
     · exact key x.1 hx1 y.1 hy1 h1 e1 hx2 hy2)
  | (by_cases e1 : z.1 = x.1 + d
     · exact key x.1 hx1 y.1 hy1 (by omega) (by omega) hx2 hy2
     · exact key x.1 hx1 z.1 hz1 h2 e1 hx2 hz2)
  | (by_cases e1 : x.1 = y.1 + d
     · exact key y.1 hy1 z.1 hz1 (by omega) (by omega) hy2 hz2
     · exact key y.1 hy1 x.1 hx1 (by omega) e1 hy2 hx2)
  | (by_cases e1 : z.1 = y.1 + d
     · exact key y.1 hy1 x.1 hx1 (by omega) (by omega) hy2 hx2
     · exact key y.1 hy1 z.1 hz1 h3 e1 hy2 hz2)
  | (by_cases e1 : x.1 = z.1 + d
     · exact key z.1 hz1 y.1 hy1 (by omega) (by omega) hz2 hy2
     · exact key z.1 hz1 x.1 hx1 (by omega) e1 hz2 hx2)
  | (by_cases e1 : y.1 = z.1 + d
     · exact key z.1 hz1 x.1 hx1 (by omega) (by omega) hz2 hx2
     · exact key z.1 hz1 y.1 hy1 (by omega) e1 hz2 hy2)

/-- `#pairs = C(|S|, 2)`. -/
theorem card_pairsLT (S : Finset ℕ) : 2 * (pairsLT S).card = S.card * (S.card - 1) := by
  have h := Finset.card_powersetCard 2 S
  have e : (pairsLT S).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset ℕ)) ?_ ?_ ?_
    · intro p hp
      simp only [pairsLT, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (by omega)⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> tauto
    · intro p hp q hq hpq
      simp only [pairsLT, Finset.mem_filter] at hp hq
      have h1 : p.1 ∈ ({q.1, q.2} : Finset ℕ) := hpq ▸ by simp
      have h2 : p.2 ∈ ({q.1, q.2} : Finset ℕ) := hpq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      apply Prod.ext <;> omega
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 ht.2
      rcases lt_or_gt_of_ne hab with h | h
      · refine ⟨(a, b), ?_, rfl⟩
        simp only [pairsLT, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ht.1 (by simp), ht.1 (by simp)⟩, h⟩
      · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
        simp only [pairsLT, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ht.1 (by simp), ht.1 (by simp)⟩, h⟩
  rw [e, h, Nat.choose_two_right]
  exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self S.card)

/-- **Weak Sidon bound.** `|S| (|S| - 1) ≤ 4 (M - m)` if all elements lie in `[m, M]`. -/
theorem weak_sidon (S : Finset ℕ) (hS : NoQuad S) (m M : ℕ) (hm : ∀ x ∈ S, m ≤ x)
    (hM : ∀ x ∈ S, x ≤ M) : S.card * (S.card - 1) ≤ 4 * (M - m) := by
  have himg : (pairsLT S).image (fun p => p.2 - p.1) ⊆ Finset.Icc 1 (M - m) := by
    intro d hd
    simp only [Finset.mem_image, pairsLT, Finset.mem_filter, Finset.mem_product] at hd
    obtain ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hd
    have := hm _ h1; have := hM _ h2
    simp only [Finset.mem_Icc]; omega
  have hle := Finset.card_le_mul_card_image (pairsLT S) 2
    (fun d _ => fibre_le_two S hS d)
  have hc := Finset.card_le_card himg
  simp only [Nat.card_Icc] at hc
  have := card_pairsLT S
  omega

/-- `sidF k = Σ_{i<k} ⌈i(i+1)/4⌉`: the least excess of a weak Sidon set of size `k` over its
minimum, summed. -/
def sidF (k : ℕ) : ℕ := ((List.range k).map (fun i => (i * (i + 1) + 3) / 4)).sum

theorem sidF_succ (k : ℕ) : sidF (k + 1) = sidF k + (k * (k + 1) + 3) / 4 := by
  simp [sidF, List.range_succ]

/-- **Sum bound.** A weak Sidon set of `k` elements `≥ m` has sum `≥ k m + sidF k`. -/
theorem noquad_sum_bound : ∀ (k : ℕ) (S : Finset ℕ), S.card = k → NoQuad S → ∀ m,
    (∀ x ∈ S, m ≤ x) → k * m + sidF k ≤ ∑ x ∈ S, x
  | 0 => by intro S _ _ m _; simp [sidF]
  | k + 1 => by
    intro S hS hN m hm
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    have hM : S.max' hne ∈ S := S.max'_mem hne
    have hle : ∀ x ∈ S, x ≤ S.max' hne := fun x hx => S.le_max' x hx
    have hw := weak_sidon S hN m (S.max' hne) hm hle
    rw [hS, Nat.add_sub_cancel] at hw
    have hT : (S.erase (S.max' hne)).card = k := by
      rw [Finset.card_erase_of_mem hM, hS]; rfl
    have ih := noquad_sum_bound k (S.erase (S.max' hne)) hT (hN.mono (Finset.erase_subset _ _)) m
      (fun x hx => hm x (Finset.mem_of_mem_erase hx))
    have hsum := Finset.add_sum_erase S id hM
    simp only [id] at hsum
    rw [← hsum, sidF_succ, Nat.succ_mul]
    have hmM := hm _ hM
    have e : (k + 1) * k = k * (k + 1) := by ring
    rw [e] at hw
    have : (k * (k + 1) + 3) / 4 + m ≤ S.max' hne := by omega
    omega

/-- **Hull form of the weak Sidon bound.** Ordered disjoint hulls `[a, a + q + g] ⊂ [lo, hi]` with
distinct `q ≥ g + 1` forming a weak Sidon set: `lo + k (2g + 2) + sidF k ≤ hi + 1`. -/
theorem hull_noquad_bound (g lo hi : ℕ) (T : List (ℕ × ℕ)) (hlo : lo ≤ hi + 1)
    (hp : T.Pairwise (fun s t => s.1 + s.2 + g < t.1))
    (hin : ∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi)
    (hnd : (T.map Prod.snd).Nodup) (hq : ∀ s ∈ T, g + 1 ≤ s.2)
    (hN : NoQuad (T.map Prod.snd).toFinset) :
    lo + T.length * (2 * g + 2) + sidF T.length ≤ hi + 1 := by
  have hpack := hull_packing g hi T lo hlo hp hin
  rw [sum_map_hull] at hpack
  obtain ⟨hcard, hsum⟩ := snd_toFinset_facts T hnd
  have h1 := noquad_sum_bound T.length _ hcard hN (g + 1) (by
    intro q hqS
    rw [List.mem_toFinset, List.mem_map] at hqS
    obtain ⟨s, hs, rfl⟩ := hqS
    exact hq s hs)
  rw [hsum] at h1
  have : T.length * (2 * g + 2) = T.length * (g + 1) + T.length * (g + 1) := by ring
  omega

/-! ## Quad extraction -/

/-- The elements of a list of quadruples. -/
def flatQ {α : Type*} (Q : List (α × α × α × α)) : List α :=
  Q.flatMap (fun x => [x.1, x.2.1, x.2.2.1, x.2.2.2])

theorem flatQ_len {α : Type*} (Q : List (α × α × α × α)) : (flatQ Q).length = 4 * Q.length := by
  induction Q with
  | nil => simp [flatQ]
  | cons x Q ih => simp only [flatQ, List.flatMap_cons, List.length_append] at ih ⊢; simp; omega

theorem flatQ_cons {α : Type*} (x : α × α × α × α) (Q : List (α × α × α × α)) :
    flatQ (x :: Q) = [x.1, x.2.1, x.2.2.1, x.2.2.2] ++ flatQ Q := rfl

theorem flatQ_append {α : Type*} (Q R : List (α × α × α × α)) :
    flatQ (Q ++ R) = flatQ Q ++ flatQ R := by simp [flatQ]

/-- A zero-sum quad for the labels `P` (all equal) and `Q` (`Q a + Q b = Q c + Q d`). -/
def IsQuad {α : Type*} (P Q : α → ℕ) (x : α × α × α × α) : Prop :=
  P x.2.1 = P x.1 ∧ P x.2.2.1 = P x.1 ∧ P x.2.2.2 = P x.1 ∧
    Q x.1 + Q x.2.1 = Q x.2.2.1 + Q x.2.2.2

/-- No quad among four distinct positions of the list. -/
def NoQuadL {α : Type*} (P Q : α → ℕ) (l : List α) : Prop :=
  ∀ x : α × α × α × α, [x.1, x.2.1, x.2.2.1, x.2.2.2].Subperm l → ¬ IsQuad P Q x

theorem quad_extract_aux {α : Type*} [DecidableEq α] (P Q : α → ℕ) :
    ∀ (n : ℕ) (l : List α), l.length = n → ∃ (Qs : List (α × α × α × α)) (Rm : List α),
      l.Perm (flatQ Qs ++ Rm) ∧ (∀ x ∈ Qs, IsQuad P Q x) ∧ NoQuadL P Q Rm := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hl
  by_cases hex : ∃ x : α × α × α × α, [x.1, x.2.1, x.2.2.1, x.2.2.2].Subperm l ∧ IsQuad P Q x
  · obtain ⟨x, hsub, hx⟩ := hex
    have hp := List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.1 hsub)
    have hlen := hp.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    obtain ⟨Qs, Rm, h1, h2, h3⟩ :=
      ih _ (by omega) (l.diff [x.1, x.2.1, x.2.2.1, x.2.2.2]) rfl
    refine ⟨x :: Qs, Rm, ?_, ?_, h3⟩
    · refine hp.symm.trans ?_
      simp only [flatQ, List.flatMap_cons, List.append_assoc]
      exact List.Perm.append_left _ h1
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact h2 y hy
  · push Not at hex
    exact ⟨[], l, by simp [flatQ], by simp, fun x hx => hex x hx⟩

/-- **Quad extraction.** Every list splits into quads and a remainder without a quad. -/
theorem quad_extract {α : Type*} [DecidableEq α] (P Q : α → ℕ) (l : List α) :
    ∃ (Qs : List (α × α × α × α)) (Rm : List α),
      l.Perm (flatQ Qs ++ Rm) ∧ (∀ x ∈ Qs, IsQuad P Q x) ∧ NoQuadL P Q Rm :=
  quad_extract_aux P Q _ l rfl

/-- A remainder without quads gives weak Sidon label sets: for a list whose elements have
the `Q`-labels of the elements with `P = g` form a `NoQuad` set. -/
theorem noQuad_of_noQuadL {α : Type*} (P Q : α → ℕ) (l : List α)
    (h : NoQuadL P Q l) (g : ℕ) :
    NoQuad ((l.filter (fun x => P x = g)).map Q).toFinset := by
  intro a ha b hb c hc d hd hab hac had hbc hbd hcd hsum
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha hb hc hd
  obtain ⟨xa, ⟨ma, pa⟩, rfl⟩ := ha
  obtain ⟨xb, ⟨mb, pb⟩, rfl⟩ := hb
  obtain ⟨xc, ⟨mc, pc⟩, rfl⟩ := hc
  obtain ⟨xd, ⟨md, pd⟩, rfl⟩ := hd
  have hne : ∀ x y, Q x ≠ Q y → x ≠ y := fun x y h e => h (e ▸ rfl)
  have hl : [xa, xb, xc, xd].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hne _ _ hab, hne _ _ hac, hne _ _ had⟩, ⟨hne _ _ hbc, hne _ _ hbd⟩, hne _ _ hcd⟩
  have hs : [xa, xb, xc, xd].Subperm l := hl.subperm (by
    intro z hz
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption)
  exact h (xa, xb, xc, xd) hs ⟨by simp [pa, pb], by simp [pa, pc], by simp [pa, pd], hsum⟩

/-! ## Cancellation of quads -/

/-- Four gadgets of one type (as two pairs). -/
abbrev G4 := ((Tile × ℕ) × (Tile × ℕ)) × ((Tile × ℕ) × (Tile × ℕ))

/-- The four gadgets of a `G4`. -/
def g4List (p : G4) : List (Tile × ℕ) := [p.1.1, p.1.2, p.2.1, p.2.2]

/-- **Quad cancellation.** Gadgets `(g1, g2, g3, g4)` of one type with the squares `(a, c, b, d)`
of a quad (`ish` first coordinates equal, `Q_a + Q_b = Q_c + Q_d`): orientations
`(+, +)` on `a, b` and `(−, −)` on `c, d`, total defect `0`. -/
theorem cancel_quads :
    ∀ (GQ : List G4) (QQ : List (Quad × Quad × Quad × Quad)),
      GQ.length = QQ.length →
      (∀ p ∈ GQ, GOk p.1.1 ∧ GOk p.1.2 ∧ GOk p.2.1 ∧ GOk p.2.2 ∧
        p.1.2.1.typ = p.1.1.1.typ ∧ p.2.1.1.typ = p.1.1.1.typ ∧ p.2.2.1.typ = p.1.1.1.typ) →
      (∀ x ∈ QQ, IsSq x.1 ∧ IsSq x.2.1 ∧ IsSq x.2.2.1 ∧ IsSq x.2.2.2 ∧
        (ish x.2.1).1 = (ish x.1).1 ∧ (ish x.2.2.1).1 = (ish x.1).1 ∧
        (ish x.2.2.2).1 = (ish x.1).1 ∧
        (ish x.1).2 + (ish x.2.1).2 = (ish x.2.2.1).2 + (ish x.2.2.2).2) →
      ∃ gs : List QG, (∀ g ∈ gs, g.Ok) ∧ (gs.map QG.defZ).sum = 0 ∧
        (gs.flatMap QG.nums).Perm
          (GQ.flatMap (fun p => (g4List p).flatMap (fun g => gadNums g.1 g.2)) ++
            (flatQ QQ).flatMap sqList)
  | [], [], _, _, _ => ⟨[], by simp, by simp, by simp [flatQ]⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | p :: GQ, x :: QQ, hl, hG, hQ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨gs, hok, hsum, hperm⟩ := cancel_quads GQ QQ hl (fun p hp => hG p (by simp [hp]))
      (fun p hp => hQ p (by simp [hp]))
    obtain ⟨⟨h1τ, h1k⟩, ⟨h2τ, h2k⟩, ⟨h3τ, h3k⟩, ⟨h4τ, h4k⟩, t2, t3, t4⟩ := hG p (by simp)
    obtain ⟨qa, qb, qc, qd, e2, e3, e4, es⟩ := hQ x (by simp)
    refine ⟨mkQG p.1.1.1 p.1.1.2 x.1 false true true :: mkQG p.1.2.1 p.1.2.2 x.2.2.1 false false false ::
      mkQG p.2.1.1 p.2.1.2 x.2.1 false true true :: mkQG p.2.2.1 p.2.2.2 x.2.2.2 false false false ::
      gs, ?_, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | rfl | rfl | hy
      · exact mkQG_ok h1τ h1k qa _ _ _
      · exact mkQG_ok h2τ h2k qc _ _ _
      · exact mkQG_ok h3τ h3k qb _ _ _
      · exact mkQG_ok h4τ h4k qd _ _ _
      · exact hok y hy
    · simp only [List.map_cons, List.sum_cons, hsum, add_zero]
      rw [mkQG_defZ' h1τ h1k qa, mkQG_defZ' h2τ h2k qc, mkQG_defZ' h3τ h3k qb,
        mkQG_defZ' h4τ h4k qd, t2, t3, t4, e2, e3, e4]
      have hQ' : (ish x.1).2 = (ish x.2.2.1).2 + (ish x.2.2.2).2 - (ish x.2.1).2 := by linarith
      rw [hQ']
      simp only [sgnZ, ite_true, ite_false, Bool.false_eq_true]
      module
    · rw [List.flatMap_cons, flatQ_cons, List.flatMap_append]
      simp only [List.flatMap_cons, g4List, List.flatMap_nil, List.append_nil] at hperm ⊢
      have e1 := mkQG_nums p.1.1.1 p.1.1.2 x.1 qa false true true
      have e2 := mkQG_nums p.1.2.1 p.1.2.2 x.2.2.1 qc false false false
      have e3 := mkQG_nums p.2.1.1 p.2.1.2 x.2.1 qb false true true
      have e4 := mkQG_nums p.2.2.1 p.2.2.2 x.2.2.2 qd false false false
      refine (e1.append (e2.append (e3.append (e4.append hperm)))).trans ?_
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add]
      abel

end M4Q
end PowerProducts

#print axioms PowerProducts.M4Q.weak_sidon
#print axioms PowerProducts.M4Q.noquad_sum_bound
#print axioms PowerProducts.M4Q.hull_noquad_bound
#print axioms PowerProducts.M4Q.quad_extract
#print axioms PowerProducts.M4Q.noQuad_of_noQuadL
#print axioms PowerProducts.M4Q.cancel_quads
