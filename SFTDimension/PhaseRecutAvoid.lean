import SFTDimension.PhaseRecutMatching

/-! Exact avoiding-coordinate comparison for actual candidate caps and
an arbitrary baseline matching that fixes the common named principal
coordinates. This supplies the remaining avoiding premises of the
relative signed comparison theorem. -/
namespace SFTDimension.PhaseSupply
open Rectangle Retiming IsolatedInventory Bipartite PeriodBound
open Periodic PeriodicAction
open PreparedActualExistence CommonHubMatching
open Lean.Grind Semiring Std AnalyticMatrix
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {m n : Nat} {A : Mat m m} {B : Mat n n}
variable {P : PreparedPair A B}
variable {T : Skeleton P K}
variable {p : System (Basis.count T.Q.durations)} {comm : ∀j,Commutes (p j)}
variable (hn : T.h≤T.n) (J : T.Candidate (phaseChoice T p comm))
variable (f : RankTiling.Iso (Rectangle.unit A (Nat.le_refl m)) (lab T.Q.Y.table))
variable (g : RankTiling.Iso (Rectangle.unit B (Nat.le_refl n)) (lab T.Q.right))
variable (base : ∀ k,Index A k→Index B k)
variable (baseInj : ∀ k,Function.Injective (base k))
variable (baseBasis : ∀ k x,base k (Inventory.embedding f (leftNormal T hn) k x)=
    Inventory.embedding g (rightNormal T hn) k x)
variable (actual : System (OrbitCount.count A))
variable (leftDiag : DiagPreserving J.leftCap) (rightDiag : DiagPreserving J.rightCap)

include baseInj baseBasis leftDiag rightDiag in
/-- The literal capped matching relative to the baseline necessarily
has the inverse recut action on avoiding points at every protected
period, including periods with no hub-hitting points. -/
theorem agree_away (k : Nat) (kh : k≤T.h)
    (matched : ∀ x : Index A k,
      Retiming.Same
        (J.leftCap.act (Inventory.code f (OrbitCount.decode A k x).val))
        (J.rightCap.act (J.recut.act (Inventory.code g (OrbitCount.decode B k
          (base k ((actual k).act x))).val)))) :
    ∀ x : Index A k,Avoids (T.Q.Y.hub T.o) (Inventory.code f (OrbitCount.decode A k x).val) →
      (actual k).act x=(Inventory.principalSystem f (leftNormal T hn) (fun j=>reverse (p j)) k).act x := by
  intro x no
  obtain ⟨z,rfl⟩ := (Inventory.embedding_image f (leftNormal T hn) k kh x).mpr no
  have he := matched (Inventory.embedding f (leftNormal T hn) k z)
  rw [Inventory.embedding_spec] at he
  let y := base k ((actual k).act (Inventory.embedding f (leftNormal T hn) k z))
  have til : Tiled (lab T.Q.right) (Inventory.code g (OrbitCount.decode B k y).val) :=
    g.good (tiled _ _)
  have ex := candidate_pullback hn J leftDiag rightDiag z _ til he
  rw [Inventory.principalSystem_inside]
  apply baseInj k
  rw [baseBasis]
  apply OrbitCount.decode_injective B k
  apply Subtype.ext
  apply Inventory.code_inj g
  rw [Inventory.embedding_spec]
  exact ex

include baseInj leftDiag rightDiag in
/-- The local-period version: no baseline hypothesis at longer lengths.
The literal capped matching relative to the baseline necessarily
has the inverse recut action on avoiding points at every protected
period, including periods with no hub-hitting points. -/
theorem agree_away_at (k : Nat) (kh : k≤T.h)
    (basisHere : ∀ x,base k (Inventory.embedding f (leftNormal T hn) k x)=
      Inventory.embedding g (rightNormal T hn) k x)
    (matched : ∀ x : Index A k,
      Retiming.Same
        (J.leftCap.act (Inventory.code f (OrbitCount.decode A k x).val))
        (J.rightCap.act (J.recut.act (Inventory.code g (OrbitCount.decode B k
          (base k ((actual k).act x))).val)))) :
    ∀ x : Index A k,Avoids (T.Q.Y.hub T.o) (Inventory.code f (OrbitCount.decode A k x).val) →
      (actual k).act x=(Inventory.principalSystem f (leftNormal T hn) (fun j=>reverse (p j)) k).act x := by
  intro x no
  obtain ⟨z,rfl⟩ := (Inventory.embedding_image f (leftNormal T hn) k kh x).mpr no
  have he := matched (Inventory.embedding f (leftNormal T hn) k z)
  rw [Inventory.embedding_spec] at he
  let y := base k ((actual k).act (Inventory.embedding f (leftNormal T hn) k z))
  have til : Tiled (lab T.Q.right) (Inventory.code g (OrbitCount.decode B k y).val) :=
    g.good (tiled _ _)
  have ex := candidate_pullback hn J leftDiag rightDiag z _ til he
  rw [Inventory.principalSystem_inside]
  apply baseInj k
  rw [basisHere]
  apply OrbitCount.decode_injective B k
  apply Subtype.ext
  apply Inventory.code_inj g
  rw [Inventory.embedding_spec]
  exact ex

/-- The SG-neutrality theorem takes hub preservation in existential
form. The principal part fixes those periodic coordinates verbatim. -/
theorem principal_hub (k : Nat) (kh : k≤T.h) (x : Index A k)
    (hit : ∃ t,Visit (T.Q.Y.hub T.o) (Inventory.code f (OrbitCount.decode A k x).val) t) :
    (Inventory.principalSystem f (leftNormal T hn) (fun j=>reverse (p j)) k).act x=x := by
  apply Inventory.principalSystem_outside f (leftNormal T hn) _ _ kh
  intro away
  obtain ⟨t,ht⟩:=hit
  exact away t ht

variable (S : Signed.Supply (OrbitCount.count A) (Basis.count T.Q.durations) T.h)
variable (target : System (OrbitCount.count A)) (ht : ∀j,Commutes (target j))

/-- The right-hand recut must use the inverse reduced permutation
because the common weighted names are read from left into right. -/
def inverseReduced : System (Basis.count T.Q.durations) :=
  fun j=>reverse (Signed.reduced (Basis.count T.Q.durations) target j)

include ht in
theorem inverseReduced_commutes (j : Nat) :
    Commutes (inverseReduced (T:=T) target j) :=
  reverse_commutes _ (Signed.part_commutes _ _ (ht j))

include S ht in
theorem inverseReduced_cost (k : Nat) (kp : 0<k) (kh : k≤T.h) :
    sg (Inventory.principalSystem f (leftNormal T hn)
      (fun j=>reverse (inverseReduced (T:=T) target j))) k=sg target k := by
  have he : (fun j=>reverse (inverseReduced (T:=T) target j))=
      Signed.reduced (Basis.count T.Q.durations) target := by
    funext j
    rfl
  rw [he,Inventory.principalSystem_sg f (leftNormal T hn)
    (Signed.reduced (Basis.count T.Q.durations) target)
    (fun j=>Signed.part_commutes _ _ (ht j)) k kp]
  exact Signed.reduced_sg S target kp kh

#print axioms agree_away
#print axioms inverseReduced_cost
end SFTDimension.PhaseSupply
