import SFTDimension.MarkerBoundary
import SFTDimension.HubReturnObstruction

/-!
Two explicitly elementary-SSE primitive matrices with identical marked
first-return series and identical deletion matrix, but no conjugacy
preserving the chosen hub times. This is a fixed symbolic example,
not an instance from an enumeration.
-/
namespace SFTDimension.MarkerBoundary.Example
open Bipartite HubReturnObstruction
noncomputable section

def v2 (a b : Int) : Vec 2 := fun i => if i=0 then a else b

private theorem cases2 (i : Fin 2) : i=0 ∨ i=1 := by omega

def A : Mat 2 2 where
  act x := v2 (x 0+3*x 1) (x 0+2*x 1)
  add x y i := by rcases cases2 i with h|h <;> subst i <;> simp [v2] <;> omega
  pos x g i := by
    have :=g 0; have :=g 1
    rcases cases2 i with h|h <;> subst i <;> simp [v2] <;> omega

def B : Mat 2 2 where
  act x := v2 (x 0+x 1) (3*x 0+2*x 1)
  add x y i := by rcases cases2 i with h|h <;> subst i <;> simp [v2] <;> omega
  pos x g i := by
    have :=g 0; have :=g 1
    rcases cases2 i with h|h <;> subst i <;> simp [v2] <;> omega

def R : Mat 2 2 where
  act x := v2 (x 1) (x 0+x 1)
  add x y i := by rcases cases2 i with h|h <;> subst i <;> simp [v2] <;> omega
  pos x g i := by
    have :=g 0; have :=g 1
    rcases cases2 i with h|h <;> subst i <;> simp [v2] <;> omega

def S : Mat 2 2 where
  act x := v2 (2*x 0+x 1) (x 0+x 1)
  add x y i := by rcases cases2 i with h|h <;> subst i <;> simp [v2] <;> omega
  pos x g i := by
    have :=g 0; have :=g 1
    rcases cases2 i with h|h <;> subst i <;> simp [v2] <;> omega

theorem rs : R.thenM S = A := by
  apply Mat.ext
  funext x i
  rcases cases2 i with h|h <;> subst i <;>
    simp [Mat.thenM,R,S,A,v2] <;> omega

theorem sr : S.thenM R = B := by
  apply Mat.ext
  funext x i
  rcases cases2 i with h|h <;> subst i <;>
    simp [Mat.thenM,R,S,B,v2] <;> omega

theorem strong : Strong A B := .step R S rs sr

theorem A_primitive : Primitive A := by
  refine ⟨by decide,1,by decide,?_⟩
  intro i j
  rcases cases2 i with h|h <;> subst i <;> rcases cases2 j with h|h <;> subst j <;> decide

theorem B_primitive : Primitive B := by
  refine ⟨by decide,1,by decide,?_⟩
  intro i j
  rcases cases2 i with h|h <;> subst i <;> rcases cases2 j with h|h <;> subst j <;> decide

private theorem three_not_dvd_pow (n : Nat) : ¬ 3 ∣ 2^n := by
  have h : 2^n % 3 = 1 ∨ 2^n % 3 = 2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ,Nat.mul_mod]
      rcases ih with g|g <;> rw [g] <;> decide
  intro z
  have eq := Nat.mod_eq_zero_of_dvd z
  omega

theorem noMarked (F : BlockIso A B) : ¬ Preserves F := by
  intro h
  have d := entrance_dvd (A:=A) (B:=B) (by decide : mult A 0 0=1)
    (by decide : mult B 0 0=1) (by decide : mult B 1 1=mult A 1 1)
    F h (by decide)
  change 3 ∣ 1*2^F.m at d
  rw [Nat.one_mul] at d
  exact three_not_dvd_pow _ d

theorem sameDeletion : deletion A 0 = deletion B 0 := by
  apply Mat.ext
  funext x i
  rw [deletion_act,deletion_act]
  rcases cases2 i with h|h <;> subst i <;> simp [cut,A,B,v2]

def Related (x y : Vec 2) : Prop := x 0=y 0 ∧ y 1=3*x 1
theorem related_step {x y : Vec 2} (h : Related x y) : Related (A x) (B y) := by
  obtain ⟨a,b⟩ := h
  simp [Related,A,B,v2]
  omega

theorem sameAllReturns (n : Nat) :
    A.pow n (unitVec (0:Fin 2)) 0 = B.pow n (unitVec (0:Fin 2)) 0 := by
  have h : Related (A.pow n (unitVec (0:Fin 2))) (B.pow n (unitVec (0:Fin 2))) := by
    induction n with
    | zero => unfold Related; decide
    | succ n ih => rw [Mat.pow_succ,Mat.pow_succ]; exact related_step ih
  exact h.1

def stop (X : Mat 2 2) : Mat 2 2 where
  act x := X (cut 0 x)
  add x y i := by
    have e : cut 0 (fun j => x j+y j) = fun j => cut 0 x j+cut 0 y j := by
      funext j
      by_cases hj : j=0 <;> simp [cut,hj]
    rw [e]
    exact X.add _ _ i
  pos x g i := X.pos _ (by intro j; by_cases hj : j=0 <;> simp [cut,hj,g j]) i

theorem related_stop {x y : Vec 2} (h : Related x y) :
    Related (stop A x) (stop B y) := by
  apply related_step
  have eq := h.2
  simp [Related,cut,eq]

theorem sameFirstReturns (n : Nat) :
    (stop A).pow n (A (unitVec (0:Fin 2))) 0 =
      (stop B).pow n (B (unitVec (0:Fin 2))) 0 := by
  have h : Related ((stop A).pow n (A (unitVec (0:Fin 2))))
      ((stop B).pow n (B (unitVec (0:Fin 2)))) := by
    induction n with
    | zero => unfold Related; decide
    | succ n ih => rw [Mat.pow_succ,Mat.pow_succ]; exact related_stop ih
  exact h.1

end
end SFTDimension.MarkerBoundary.Example
