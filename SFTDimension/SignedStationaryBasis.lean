import SFTDimension.SignedStationarySum

/-! Disjoint positive summands, with old vertices listed first. The
numbered arrows preserve their copy index. -/
namespace SFTDimension.Signed.StationarySum
open RelationTail Bipartite OrbitCount
variable {d e f a b c : Nat}

def sumN (A : Mat d e) (B : Mat a b) : Mat (d+a) (e+b) where
  act x := join (A (first x)) (B (last x))
  add x y i := by
    cases i using Fin.addCases <;> simp only [join_left,join_right,first_sum,last_sum,Mat.add]
  pos x h i := by
    cases i using Fin.addCases with
    | left i=>rw [join_left];exact A.pos _ (fun j=>h _) i
    | right i=>rw [join_right];exact B.pos _ (fun j=>h _) i

theorem integral_sumN (A : Mat d e) (B : Mat a b) :
    integral (sumN A B)=sumZ (integral A) (integral B) := rfl

@[simp] theorem mult_ll (A : Mat d e) (B : Mat a b) (i : Fin d) (j : Fin e) :
    mult (sumN A B) (left i) (left j)=mult A i j := by
  apply Int.ofNat_inj.mp
  rw [mult_cast,mult_cast]
  change join (A (first (unitVec (left (a:=a) i)))) (B (last (unitVec (left (a:=a) i)))) (left j)=_
  rw [join_left,first_unit_left]

@[simp] theorem mult_rr (A : Mat d e) (B : Mat a b) (i : Fin a) (j : Fin b) :
    mult (sumN A B) (right i) (right j)=mult B i j := by
  apply Int.ofNat_inj.mp
  rw [mult_cast,mult_cast]
  change join (A (first (unitVec (right (d:=d) i)))) (B (last (unitVec (right (d:=d) i)))) (right j)=_
  rw [join_right,last_unit_right]

@[simp] theorem mult_lr (A : Mat d e) (B : Mat a b) (i : Fin d) (j : Fin b) :
    mult (sumN A B) (left i) (right j)=0 := by
  apply Int.ofNat_inj.mp
  rw [mult_cast]
  change join (A (first (unitVec (left (a:=a) i)))) (B (last (unitVec (left (a:=a) i)))) (right j)=_
  rw [join_right,last_unit_left,Mat.zero]
  rfl

@[simp] theorem mult_rl (A : Mat d e) (B : Mat a b) (i : Fin a) (j : Fin e) :
    mult (sumN A B) (right i) (left j)=0 := by
  apply Int.ofNat_inj.mp
  rw [mult_cast]
  change join (A (first (unitVec (right (d:=d) i)))) (B (last (unitVec (right (d:=d) i)))) (left j)=_
  rw [join_left,first_unit_right,Mat.zero]
  rfl

def arrowL (A : Mat d e) (B : Mat a b) (x : Arrow A) : Arrow (sumN A B) :=
  ⟨left x.src,left x.dst,x.copy.cast (mult_ll A B x.src x.dst).symm⟩
def arrowR (A : Mat d e) (B : Mat a b) (x : Arrow B) : Arrow (sumN A B) :=
  ⟨right x.src,right x.dst,x.copy.cast (mult_rr A B x.src x.dst).symm⟩

theorem arrowL_inj (A : Mat d e) (B : Mat a b) : Function.Injective (arrowL A B) := by
  intro x y he
  cases x; cases y
  have hs := congrArg (fun z : Arrow (sumN A B)=>z.src.val) he
  have ht := congrArg (fun z : Arrow (sumN A B)=>z.dst.val) he
  have hc := congrArg (fun z : Arrow (sumN A B)=>z.copy.val) he
  simp only [arrowL,Fin.val_castAdd,Fin.val_cast] at hs ht hc
  have e₁ := Fin.ext hs
  have e₂ := Fin.ext ht
  subst_vars
  congr 1
  exact Fin.ext hc

theorem arrowR_inj (A : Mat d e) (B : Mat a b) : Function.Injective (arrowR A B) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ he
  have hs := congrArg (fun z : Arrow (sumN A B)=>z.src.val) he
  have ht := congrArg (fun z : Arrow (sumN A B)=>z.dst.val) he
  have hc := congrArg (fun z : Arrow (sumN A B)=>z.copy.val) he
  simp only [arrowR,Fin.val_natAdd,Fin.val_cast] at hs ht hc
  have e₁ : i=i' := Fin.ext (by omega)
  have e₂ : j=j' := Fin.ext (by omega)
  subst i';subst j'
  congr 1
  exact Fin.ext hc

theorem finRange_append (d a : Nat) :
    List.finRange (d+a)=(List.finRange d).map (left (a:=a))++(List.finRange a).map (right (d:=d)) := by
  apply List.ext_getElem
  · simp
  · intro j h h'
    by_cases small:j<d
    · rw [List.getElem_append_left (by simp;omega),List.getElem_map]
      apply Fin.ext
      simp
    · rw [List.getElem_append_right (by simp;omega),List.getElem_map]
      apply Fin.ext
      simp only [List.getElem_finRange,Fin.val_natAdd,Fin.val_cast,List.length_map,List.length_finRange]
      omega

/-- The arrow alphabet really is the concatenation of the old and
new alphabets, not just a set theoretic disjoint union. -/
theorem alphabet_sum (A : Mat d d) (B : Mat a a) :
    alphabet (sumN A B)=(alphabet A).map (arrowL A B)++(alphabet B).map (arrowR A B) := by
  unfold alphabet
  rw [finRange_append d a,List.flatMap_append,List.flatMap_map,List.flatMap_map,List.map_flatMap,List.map_flatMap]
  congr 1
  · congr 1
    funext i
    rw [List.flatMap_append,List.flatMap_map,List.flatMap_map,List.map_flatMap]
    have nil : (List.finRange a).flatMap (fun j=>(List.finRange (mult (sumN A B) (left i) (right j))).map
      (fun c=> (⟨left i,right j,c⟩ : Arrow (sumN A B))))=[] := by
      simp only [List.flatMap_eq_nil_iff,List.map_eq_nil_iff]
      intro x _
      rw [mult_lr]; rfl
    rw [nil,List.append_nil]
    congr 1
    funext j
    apply List.ext_getElem
    · simp
    · intro k hk hk'
      simp only [List.getElem_map,List.getElem_finRange]
      rfl
  · congr 1
    funext i
    rw [List.flatMap_append,List.flatMap_map,List.flatMap_map,List.map_flatMap]
    have nil : (List.finRange d).flatMap (fun j=>(List.finRange (mult (sumN A B) (right i) (left j))).map
      (fun c=> (⟨right i,left j,c⟩ : Arrow (sumN A B))))=[] := by
      simp only [List.flatMap_eq_nil_iff,List.map_eq_nil_iff]
      intro x _
      rw [mult_rl]; rfl
    rw [nil,List.nil_append]
    congr 1
    funext j
    apply List.ext_getElem
    · simp
    · intro k hk hk'
      simp only [List.getElem_map,List.getElem_finRange]
      rfl

#print axioms alphabet_sum
end SFTDimension.Signed.StationarySum
