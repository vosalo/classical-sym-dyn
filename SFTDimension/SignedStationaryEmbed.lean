import SFTDimension.SignedStationaryBasis
import SFTDimension.SignedRankReps

/-! Concrete rank-changing embeddings of each stationary summand into
the disjoint block. They preserve the actual alphabet order and hence
the canonical periodic orbit names and phase origins. -/
namespace SFTDimension.Signed.StationarySum
open RelationTail Bipartite OrbitCount
variable {d a : Nat}

def leftEmbed (A : Mat d d) (B : Mat a a) : RankEmbed A (sumN A B) where
  vertex := left
  vertexInj := by
    intro x y h
    have e := congrArg (fun z : Fin (d+a) => z.val) h
    exact Fin.ext e
  arrow := arrowL A B
  src := fun _ => rfl
  dst := fun _ => rfl
  inj := arrowL_inj A B
  keep := fun x => decide (x.src.val < d)
  alphabet_map := by
    rw [alphabet_sum,List.filter_append,List.filter_map,List.filter_map]
    simp only [Function.comp_def]
    have hl : (alphabet A).filter (fun x => decide ((arrowL A B x).src.val<d))=alphabet A := by
      apply List.filter_eq_self.mpr
      intro x _
      exact decide_eq_true x.src.isLt
    have hr : (alphabet B).filter (fun x => decide ((arrowR A B x).src.val<d))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro x _
      intro h
      have h := of_decide_eq_true h
      change d+x.src.val<d at h
      omega
    rw [hl,hr]; simp

def rightEmbed (A : Mat d d) (B : Mat a a) : RankEmbed B (sumN A B) where
  vertex := right
  vertexInj := by
    intro x y h
    apply Fin.ext
    have e := congrArg Fin.val h
    change d+x.val=d+y.val at e
    omega
  arrow := arrowR A B
  src := fun _ => rfl
  dst := fun _ => rfl
  inj := arrowR_inj A B
  keep := fun x => decide (d ≤ x.src.val)
  alphabet_map := by
    rw [alphabet_sum,List.filter_append,List.filter_map,List.filter_map]
    simp only [Function.comp_def]
    have hr : (alphabet B).filter (fun x => decide (d≤(arrowR A B x).src.val))=alphabet B := by
      apply List.filter_eq_self.mpr
      intro x _
      apply decide_eq_true
      change d≤d+x.src.val
      omega
    have hl : (alphabet A).filter (fun x => decide (d≤(arrowL A B x).src.val))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro x _
      intro h
      exact (Nat.not_le_of_lt x.src.isLt) (of_decide_eq_true h)
    rw [hl,hr]; simp

#print axioms leftEmbed
#print axioms rightEmbed
end SFTDimension.Signed.StationarySum
