import SFTDimension.BridgeCharacter

/-! Reverse every elementary factorization and exchange the two blocks
at the endpoints of an upper triangular presentation. -/
namespace SFTDimension.Shear.Watch
open Bipartite Signed VertexRelabel LoopTransfer Bridge BridgeEnds
variable {d e f r : Nat} {A : Mat d d} {B : Mat e e}

def transpose (A : Mat d e) : Mat e d := matrix (fun i j => mult A j i)

theorem mult_transpose (R : Mat d e) (i j) : mult (transpose R) i j = mult R j i :=
  mult_matrix _ i j

theorem transpose_transpose (R : Mat d e) : transpose (transpose R) = R := by
  apply mat_ext; intro i j
  rw [mult_transpose,mult_transpose]

theorem transpose_mul (R : Mat d e) (S : Mat e f) :
    transpose (R.thenM S) = (transpose S).thenM (transpose R) := by
  apply mat_ext; intro i j
  rw [mult_transpose,mul_sum,mul_sum]
  simp only [mult_transpose,Nat.mul_comm]

theorem transpose_id (d : Nat) : transpose (Mat.id d) = Mat.id d := by
  apply mat_ext; intro i j
  rw [mult_transpose]
  simp only [mult,Mat.id,unitVec,eq_comm]

theorem transpose_pow (A : Mat d d) (k : Nat) :
    transpose (A.pow k) = (transpose A).pow k := by
  induction k with
  | zero => exact transpose_id _
  | succ k ih =>
    rw [Mat.pow,transpose_mul,ih]
    exact Mat.ext (funext ((transpose A).pow_turn k))

theorem primitive_transpose (A : Mat d d) : Primitive (transpose A) ↔ Primitive A := by
  have pos (R : Mat d d) (k : Nat) (i j) :
      0 < (transpose R).pow k (unitVec i) j ↔ 0 < R.pow k (unitVec j) i := by
    rw [←transpose_pow,←mult_cast,←mult_cast,mult_transpose]
  exact ⟨fun ⟨d,k,h,c⟩ => ⟨d,k,h,fun i j => (pos A k j i).mp (c j i)⟩,
    fun ⟨d,k,h,c⟩ => ⟨d,k,h,fun i j => (pos A k i j).mpr (c j i)⟩⟩

theorem reverse_strong (h : Strong A B) : Strong (transpose A) (transpose B) := by
  induction h with
  | refl _ => exact .refl _
  | step R S a b =>
    exact .step (transpose S) (transpose R) (by rw [←transpose_mul,a]) (by rw [←transpose_mul,b])
  | trans _ _ u v => exact u.trans v

theorem reverse_iff : Strong (transpose A) (transpose B) ↔ Strong A B := by
  refine ⟨fun h => ?_,reverse_strong⟩
  simpa only [transpose_transpose] using reverse_strong h

def exchange (d e : Nat) : Names (e+d) (d+e) where
  sigma := Fin.addCases (motive := fun _ => Fin (d+e)) (Fin.natAdd d) (Fin.castAdd e)
  rho := Fin.addCases (motive := fun _ => Fin (e+d)) (Fin.natAdd e) (Fin.castAdd d)
  left i := by cases i using Fin.addCases <;> simp
  right i := by cases i using Fin.addCases <;> simp

theorem exchange_upper (P : Mat d d) (X : Mat d e) (H : Mat e e) :
    back (exchange d e) (transpose (upper P X H)) =
      upper (transpose H) (transpose X) (transpose P) := by
  apply mat_ext; intro i j
  rw [read_back,mult_transpose]
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [exchange,Fin.addCases_left,Fin.addCases_right,upper_ll,upper_lr,upper_rl,
      upper_rr,mult_transpose]

theorem transpose_upper (P : Mat d d) (X : Mat d e) (H : Mat e e) :
    Strong (transpose (upper P X H)) (upper (transpose H) (transpose X) (transpose P)) := by
  rw [←exchange_upper]
  exact (backProd _ _).strong.symm

theorem reverse_upper_iff (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f) :
    Strong (upper (transpose H) (transpose X) (transpose P))
      (upper (transpose G) (transpose Y) (transpose Q)) ↔ Strong (upper P X H) (upper Q Y G) := by
  rw [←reverse_iff (A:=upper P X H) (B:=upper Q Y G)]
  have l := transpose_upper P X H
  have r := transpose_upper Q Y G
  exact ⟨fun h => l.trans (h.trans r.symm),fun h => l.symm.trans (h.trans r)⟩

#print axioms primitive_transpose
#print axioms reverse_iff
#print axioms reverse_upper_iff
end SFTDimension.Shear.Watch
