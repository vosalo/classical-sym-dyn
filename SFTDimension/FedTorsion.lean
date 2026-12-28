import SFTDimension.FedClass
import SFTDimension.FedExponent
import SFTDimension.ArithMixMod

/-! Transfer through a torsion connector requires only the residue of the
forward intertwiner. The difference quotient may have both signs. -/
namespace SFTDimension.CycleFire
open Bridge Bipartite ArithMixMod

variable {d r f : Nat} {P : Mat d d} {Q : Mat r r} {G : Mat f f} {Y : Mat r f}
  {A B U V : Mat d r} {z : Nat}

private theorem divided (eq : EqM z A B) :
    ∃ U V : Mat d r, plus A (V.thenM (scaleId r z)) = plus B (U.thenM (scaleId r z)) := by
  let U := Signed.matrix fun i j => mult A i j / z
  let V := Signed.matrix fun i j => mult B i j / z
  refine ⟨U,V,Mat.ext (funext (Mat.by_rows ?_))⟩
  intro i
  funext j
  have t := Nat.mod_add_div (mult A i j) z
  have w := Nat.mod_add_div (mult B i j) z
  rw [eq i j] at t
  have m : mult A i j + z * (mult B i j / z) = mult B i j + z * (mult A i j / z) := by omega
  change A (unitVec i) j + (z : Int) * V (unitVec i) j =
    B (unitVec i) j + (z : Int) * U (unitVec i) j
  rw [←mult_cast,←mult_cast,←mult_cast,←mult_cast]
  simp only [U,V,Signed.mult_matrix,←Int.natCast_mul,←Int.natCast_add,m]

private theorem scale_cross (z : Nat) (Q : Mat r r) (x : Vec r) (i : Fin r) :
    Q (fun j => (z:Int)*x j) i = (z:Int)*Q x i := by
  induction z with
  | zero => simp [Mat.zero]
  | succ z ih =>
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,Mat.add,ih]

private theorem divide_cross (hz : 0 < z)
    (c : P.thenM A = A.thenM Q) (w : P.thenM B = B.thenM Q)
    (u : plus A (V.thenM (scaleId r z)) = plus B (U.thenM (scaleId r z))) :
    plus (P.thenM U) (V.thenM Q) = plus (P.thenM V) (U.thenM Q) := by
  apply Mat.ext
  funext x j
  have s := congrArg (fun M => Q (M x) j) u
  have t := congrArg (fun M => M (P x) j) u
  have ca := congrArg (fun M => M x j) c
  have cb := congrArg (fun M => M x j) w
  apply Int.eq_of_mul_eq_mul_left (by omega : (z:Int) ≠ 0)
  simp only [plus,Mat.thenM,scaleId,Mat.add,scale_cross,Int.mul_add] at s t ca cb ⊢
  omega

theorem split_intertwiner (hz : 0 < z)
    (c : P.thenM A = A.thenM Q) (w : P.thenM B = B.thenM Q)
    (eq : EqM z A B) : ∃ U V : Mat d r,
    plus A (V.thenM (scaleId r z)) = plus B (U.thenM (scaleId r z)) ∧
    plus (P.thenM U) (V.thenM Q) = plus (P.thenM V) (U.thenM Q) := by
  obtain ⟨U,V,b⟩ := divided eq
  exact ⟨U,V,b,divide_cross hz c w b⟩

theorem torsion_transfer (hz : 0 < z) (v : Same Q G ((scaleId r z).thenM Y) (Bridge.zero r f))
    (c : P.thenM A = A.thenM Q) (w : P.thenM B = B.thenM Q)
    (eq : ArithMixMod.EqM z A B) : Same P G (A.thenM Y) (B.thenM Y) := by
  obtain ⟨U,V,b,cross⟩ := split_intertwiner hz c w eq
  obtain ⟨R,S,h⟩ := v
  refine ⟨plus (U.thenM R) (V.thenM S),plus (U.thenM S) (V.thenM R),Mat.ext ?_⟩
  funext x j
  have y := congrArg (fun M => Y (M x) j) b
  have a₁ := congrArg (fun M => R (M x) j) cross
  have a₂ := congrArg (fun M => S (M x) j) cross
  have u₁ := congrArg (fun M => M (U x) j) h
  have u₂ := congrArg (fun M => M (V x) j) h
  simp only [plus,zero,Mat.thenM,Mat.add] at y a₁ a₂ u₁ u₂ ⊢
  omega

#print axioms torsion_transfer
end SFTDimension.CycleFire
