"""Generate a scratch Lean file that evaluates the REAL `PartitionOK` predicate (not my Python
transcription) on A's `designL n`, inside Lean:

  DesignLCheck.lean (binary-final 5e6b87f: Obligations ++ DesignL), minus its #eval/#print lines
  ++ the verbatim text of `Partition`, `Partition.frame`, `partExps`, `partSizes`, `PartitionOK`
     cut out of PartitionPart.lean (asserted to be a substring of Compose.lean as well)
  ++ a Bool function `okB` with a kernel-checked soundness theorem
        okB_sound : okB n P m levels = true -> PartitionOK n P m levels
     and `#eval okB n (designL n) 1 [(count 8, 8), (count 16, 16), (c - 1, 4c)]` at sample n.

`#eval` is evaluation, not proof: the result is TESTED, but the predicate tested is the Lean one.
usage: mk_parteval.py SCRATCHDIR OUT.lean n [n ...]
"""
import sys

d = sys.argv[1].rstrip('/') + '/'
out = sys.argv[2]
ns = sys.argv[3:]
chk = open(d + 'bf_DesignLCheck_5e6b87f.lean').read()
part = open(d + 'bf_PartitionPart.lean').read()
comp = open(d + 'bf_Compose.lean').read()

body = ''.join(l for l in chk.splitlines(True) if not l.startswith('#eval') and not l.startswith('#print'))
a = part.index('/-- A zero-sum partition of the exponents')
b = part.index('/-- Extract groups of prescribed lengths')
excerpt = part[a:b]
assert excerpt in comp, "PartitionOK text differs between PartitionPart.lean and Compose.lean"
assert 'structure PartitionOK' in excerpt and 'parity : Even' in excerpt

tail = r'''
namespace PowerProducts.BinaryObligations
open PowerProducts

''' + excerpt + r'''
end PowerProducts.BinaryObligations

namespace PowerProducts.RefEval
open PowerProducts PowerProducts.BinaryObligations PowerProducts.DesignL

def toP (D : DPartition) : Partition := ⟨D.groups, D.demand, D.junk, D.j, D.e⟩

instance (g : SignedGroup) : Decidable (ZeroSum g) := by unfold ZeroSum; infer_instance

def chainB : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | S, (c, w) :: l => decide (4 < w) && decide (w ≤ S) && chainB (S + c * w) l

theorem chainB_sound : ∀ (S : ℕ) (l : List (ℕ × ℕ)), chainB S l = true → LevelChain S l
  | _, [] => fun _ => trivial
  | S, (c, w) :: l => fun h => by
      simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, chainB_sound _ l h.2⟩

def okList (n : ℕ) (P : Partition) (m : ℕ) (levels : List (ℕ × ℕ)) : List Bool :=
  [decide (∀ k ∈ colKeys n, colStart n P.frame k + (P.demand k).sum = colLen n k),
   decide (start1 n + P.junk.length = colLen n 1),
   decide ((P.groups.map List.length).Perm ((colKeys n).flatMap P.demand)),
   decide (n % 4 = 1 → P.j ∈ colKeys n ∧ 2 * n < 4 * (P.j * P.j) ∧ P.j * P.j ≤ 2 * n),
   decide (∀ g ∈ P.groups, ZeroSum g),
   decide ((partExps n P).Perm (expList n P.j)),
   decide (1 ∈ partSizes n P),
   decide (2 ∈ partSizes n P ∨ 3 ≤ (partSizes n P).count 1),
   decide (m ≤ (partSizes n P).count 4),
   decide ((levels.map Prod.snd).Nodup),
   decide (∀ q ∈ levels, q.1 ≤ (partSizes n P).count q.2),
   chainB (4 * m + 4) levels,
   decide (∀ d ∈ partSizes n P, d ≤ 4 * m + 4 + levelTotal levels),
   decide ((partSizes n P).sum % 2 = 0)]

def okB (n : ℕ) (P : Partition) (m : ℕ) (levels : List (ℕ × ℕ)) : Bool :=
  (okList n P m levels).all id

theorem okB_sound (n : ℕ) (P : Partition) (m : ℕ) (levels : List (ℕ × ℕ))
    (h : okB n P m levels = true) : PartitionOK n P m levels := by
  simp only [okB, okList, List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7, h8, h9, h10, h11, chainB_sound _ _ h12, h13,
    Nat.even_iff.2 h14⟩

/-- levels as intended in HANDOFF.md: m = 1, [(K8, 8), (K16, 16), (c - 1, 4c)], K8 and K16 the
actual counts -/
def lv (n : ℕ) (P : Partition) : List (ℕ × ℕ) :=
  [((partSizes n P).count 8, 8), ((partSizes n P).count 16, 16), (cD n - 1, 4 * cD n)]

def rep (n : ℕ) : String :=
  let P := toP (designL n)
  s!"n={n} okB={okB n P 1 (lv n P)} fields={okList n P 1 (lv n P)} levels={lv n P}"

''' + ''.join(f'#eval rep {n}\n' for n in ns) + r'''
#print axioms okB_sound

end PowerProducts.RefEval
'''
open(out, 'w').write(body + tail)
print("written", out, len(body) + len(tail), "chars; n =", ns)
