import PowerProducts.ExpPartitionM3
import PowerProducts.M3Interfaces

/-!
# W1: cells with both neighbours present lie in gap-1 squares (bridge for the pool ladder)

If `c − 1, c, c + 1 ∈ L` and `c` is not a cell of a gap-1 leftover pair, then `c` is a cell of a
square with `p = 1` of the gap pairing. Used to re-cut H3's seed and the uppers out of
`P = SQ.filter (p = 1)`.
-/

namespace PowerProducts
namespace W1

open M3I

theorem sorted_get_lt {L : List ℕ} (hs : L.Pairwise (· < ·)) {j k : ℕ} (hj : j < L.length)
    (hk : k < L.length) (h : j < k) : L[j] < L[k] :=
  List.pairwise_iff_getElem.1 hs j k hj hk h

theorem nb_succ {L : List ℕ} (hs : L.Pairwise (· < ·)) {a b : ℕ} (hp : NbPair L a b) :
    a < b ∧ (∀ y ∈ L, a < y → b ≤ y) ∧ (∀ y ∈ L, y < b → y ≤ a) := by
  obtain ⟨i, h1, h2⟩ := hp
  obtain ⟨hi1, e1⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨hi2, e2⟩ := List.getElem?_eq_some_iff.1 h2
  have hab : a < b := e1 ▸ e2 ▸ sorted_get_lt hs hi1 hi2 (by omega)
  refine ⟨hab, ?_, ?_⟩
  · intro y hy hay
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    by_contra hc
    rcases Nat.lt_or_ge j (2 * i + 1) with h | h
    · rcases Nat.lt_or_ge j (2 * i) with h' | h'
      · have := sorted_get_lt hs hj hi1 h'; omega
      · have : j = 2 * i := by omega
        subst this; omega
    · rcases Nat.lt_or_ge (2 * i + 1) j with h' | h'
      · have := sorted_get_lt hs hi2 hj h'; omega
      · have : j = 2 * i + 1 := by omega
        subst this; omega
  · intro y hy hyb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    by_contra hc
    rcases Nat.lt_or_ge j (2 * i) with h | h
    · have := sorted_get_lt hs hj hi1 h; omega
    · rcases Nat.lt_or_ge (2 * i) j with h' | h'
      · rcases Nat.lt_or_ge (2 * i + 1) j with h'' | h''
        · have := sorted_get_lt hs hi2 hj h''; omega
        · have : j = 2 * i + 1 := by omega
          subst this; omega
      · have : j = 2 * i := by omega
        subst this; omega

/-- A cell of a neighbour pair with both neighbours in `L` forces gap 1. -/
theorem nb_gap_one {L : List ℕ} (hs : L.Pairwise (· < ·)) {a b c : ℕ} (hp : NbPair L a b)
    (h0 : c - 1 ∈ L) (h2 : c + 1 ∈ L) (hc1 : 1 ≤ c) (hc : c = a ∨ c = b) : b = a + 1 := by
  obtain ⟨hab, hup, hdn⟩ := nb_succ hs hp
  rcases hc with rfl | rfl
  · have := hup (c + 1) h2 (by omega); omega
  · have := hdn (c - 1) h0 (by omega); omega

theorem cell_in_P {L : List ℕ} {SQ : List Quad} {LP : List (ℕ × ℕ)} (hs : L.Pairwise (· < ·))
    (hGP : GPInv L SQ LP) {c : ℕ} (h0 : c - 1 ∈ L) (h1 : c ∈ L) (h2 : c + 1 ∈ L) (hc1 : 1 ≤ c)
    (hLP : ∀ p ∈ LP, p.2 = 1 → c ≠ p.1 ∧ c ≠ p.1 + 1) :
    c ∈ (SQ.filter (fun q => sqP q = 1)).flatMap sqList := by
  obtain ⟨hperm, hsq, hlp, -⟩ := hGP
  have hm := hperm.subset h1
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨s, hsS, hcs⟩ := List.mem_flatMap.1 hm
    obtain ⟨a, g, q, rfl, hg, hgq, hp1, hp2⟩ := hsq s hsS
    have hg1 : g = 1 := by
      simp only [sqList, List.mem_cons, List.not_mem_nil, or_false] at hcs
      rcases hcs with h | h | h | h
      · have := nb_gap_one hs hp1 h0 h2 hc1 (Or.inl h); omega
      · have := nb_gap_one hs hp1 h0 h2 hc1 (Or.inr h); omega
      · have := nb_gap_one hs hp2 h0 h2 hc1 (Or.inl h); omega
      · have := nb_gap_one hs hp2 h0 h2 hc1 (Or.inr h); omega
    refine List.mem_flatMap.2 ⟨(a, a + g, a + q, a + q + g), ?_, hcs⟩
    refine List.mem_filter.2 ⟨hsS, ?_⟩
    simp [sqP, hg1]
  · exfalso
    obtain ⟨p, hpL, hcp⟩ := List.mem_flatMap.1 hm
    obtain ⟨hp0, hnb⟩ := hlp p hpL
    simp only [pcells, List.mem_cons, List.not_mem_nil, or_false] at hcp
    have := nb_gap_one hs hnb h0 h2 hc1 hcp
    have h1' : p.2 = 1 := by omega
    have := hLP p hpL h1'
    omega

/-- **Bridge in layout terms.** With `E ⊇ (A, hi] \ {Atop}`: a cell `c` with `A + 1 < c`,
`c + 1 ≤ B`, none of `c − 1, c, c + 1` equal to `Atop`, and not a cell of a gap-1 leftover pair,
lies in `cells(SQ.filter (p = 1))`. -/
theorem cell_in_P_of_GSet {E L : List ℕ} {A hi Atop kh B : ℕ} {SQ : List Quad}
    {LP : List (ℕ × ℕ)} (G : XP.GSet E L A hi Atop kh B SQ LP)
    (hE : ∀ x, A < x → x ≤ hi → x ≠ Atop → x ∈ E) {c : ℕ} (hc : A + 1 < c) (hcB : c + 1 ≤ B)
    (ha0 : c - 1 ≠ Atop) (ha1 : c ≠ Atop) (ha2 : c + 1 ≠ Atop)
    (hLP : ∀ p ∈ LP, p.2 = 1 → c ≠ p.1 ∧ c ≠ p.1 + 1) :
    c ∈ (SQ.filter (fun q => sqP q = 1)).flatMap sqList := by
  have hBhi := G.hBhi
  have mem : ∀ x, A < x → x ≤ B → x ≠ Atop → x ∈ L := fun x h1 h2 h3 =>
    (G.hL x).2 ⟨hE x h1 (by omega) h3, h2⟩
  exact cell_in_P G.hsort G.hGP (mem _ (by omega) (by omega) ha0) (mem _ (by omega) (by omega) ha1)
    (mem _ (by omega) hcB ha2) (by omega) hLP

end W1
end PowerProducts

#print axioms PowerProducts.W1.cell_in_P_of_GSet
