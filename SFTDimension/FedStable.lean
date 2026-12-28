import SFTDimension.FedOrder
import SFTDimension.FedBranch
import SFTDimension.ClockChartLift
import SFTDimension.LagBound

namespace SFTDimension.CycleFire
open Lean.Grind Semiring ClockTrace OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.CoordinateClearance Signed
open Bridge Bipartite
variable {d e k m : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}


private theorem repeat_end (T : End d) :
    ∃ (k : Nat) (R : End d), T*R = R*T ∧ T^k*R*T = T^k := by
  obtain ⟨k,z,h⟩ := centralizer_regular T (clock T)
  refine ⟨k+1,z.val*T^k,?_,?_⟩
  · rw [←mul_assoc,show T*z.val = z.val*T from z.property,mul_assoc,End.pow_comm_self,mul_assoc]
  · have eq : (clock T ^ (k+1)).val = T^(k+1) := by
      suffices ∀ i : Nat, (clock T ^ i).val = T^i from this _
      intro i
      induction i with
      | zero => rw [pow_zero,pow_zero]; rfl
      | succ i ih =>
        rw [pow_succ,pow_succ]
        change (clock T^i).val * T = _
        rw [ih]
    rw [←mul_assoc, mul_assoc (T^(k+1)*z.val),←pow_succ,←eq]
    exact congrArg Subtype.val h

private theorem scaled_end (q : Nat) :
    End.integralMap (integral (scaleId d q)) = End.scalar (q:Rat) := by
  apply End.eq_basis
  intro i j
  unfold End.entry
  rw [←End.cast_basis, End.integral_eval]
  change ((↑q * unitVec i j : Int) : Rat) = (q:Rat) * (unitVec i j : Rat)
  rw [Rat.intCast_mul,Rat.intCast_natCast]

private theorem lift_end (P : Mat d d) :
    ∃ (k q : Nat) (J : ZMat d d), 0 < q ∧ (∀ x, P (J x) = J (P x)) ∧
      ∀ x, P.pow k (J (P x)) = P.pow k (scaleId d q x) := by
  let T := End.integralMap (integral P)
  obtain ⟨k,R,r,c⟩ := repeat_end T
  obtain ⟨q,hq,b⟩ := Frame.ordinary_clear R
  let S : End d := End.scalar (q:Rat)
  have w : (End.encoding d).IntEntry (S * R) := by
    apply (integral_basis_iff _).mpr
    intro i
    exact b _ ⟨unitVec i,(End.cast_basis i).symm⟩
  obtain ⟨J,g⟩ := w
  change End.integralMap J = S*R at g
  have move (U : End d) : U*S = S*U := by
    apply End.ext; funext x
    exact U.lin.mul _ _
  refine ⟨k,q,J,hq,?_,?_⟩
  · have eq : J.mul (integral P) = (integral P).mul J := by
      apply End.integralMap_inj
      rw [End.integral_comp,End.integral_comp,g]
      change T*(S*R) = S*R*T
      rw [←mul_assoc,move,mul_assoc,r,mul_assoc]
    exact fun x => congrArg (fun M => M x) eq
  · have eq : ((integral P).mul J).mul ((integral P).iter k) =
        (integral (scaleId d q)).mul ((integral P).iter k) := by
      apply End.integralMap_inj
      rw [End.integral_comp,End.integral_comp,End.integral_comp,g,End.integral_power,scaled_end]
      change T^k*(S*R*T) = T^k*S
      rw [←mul_assoc,←mul_assoc,move,mul_assoc,mul_assoc,←mul_assoc (T^k),c]
    rw [ZMat.iter_integral] at eq
    exact fun x => congrArg (fun M => M x) eq


private theorem splitZ (J : ZMat d d) :
    ∃ A B : Mat d d, ∀ x i, J x i = A x i + -(B x i) := by
  let A := matrix fun i j => (J.entry i j).toNat
  let B := matrix fun i j => (-(J.entry i j)).toNat
  refine ⟨A,B,?_⟩
  intro x
  induction x using vec_ind with
  | hz => simp
  | he i =>
    intro j
    rw [←mult_cast,←mult_cast]
    change J.entry i j = _
    simp only [A,B,mult_matrix]
    omega
  | ha x y a b =>
    intro i
    rw [J.add,A.add,B.add,a,b]
    omega
  | hn x a =>
    intro i
    rw [J.neg,A.neg,B.neg,a]
    omega

private theorem scaleLinear (A : Mat d d) (z : Nat) (x : Vec d) :
    A (scaleId d z x) = scaleId d z (A x) :=
  Little.linear A _ _

private theorem back_step (le : d ≤ m)
    (h : finiteOrder P ((P.pow (m+1)).thenM X) H = true) :
    finiteOrder P ((P.pow m).thenM X) H = true := by
  obtain ⟨k,q,hJ,hq,c,t⟩ := lift_end P
  obtain ⟨z,hz,U,V,w⟩ := finiteOrder_iff.mp h
  have eq (x : Vec d) : P.pow m (P (hJ x)) = P.pow m (scaleId d q x) := by
    let y := fun i => hJ (P x) i + -(scaleId d q x i)
    have kill : P.pow k y = fun _ => 0 := by
      funext i
      unfold y
      rw [Mat.add,Mat.neg,t,Int.add_right_neg]
    have late : P.pow m y = fun _ => 0 := LagBound.kernel_at kill (.inl le)
    funext j
    have e := congrFun late j
    rw [c]
    unfold y at e
    rw [Mat.add,Mat.neg] at e
    omega
  obtain ⟨A,B,b⟩ := splitZ hJ
  refine finiteOrder_iff.mpr ⟨z*q,Nat.mul_pos hz hq,plus (A.thenM U) (B.thenM V),
    plus (A.thenM V) (B.thenM U), Mat.ext ?_⟩
  funext x j
  have ee : P.pow (m+1) (scaleId d z (hJ x)) = P.pow m (scaleId d (z*q) x) := by
    rw [scaleLinear,Mat.pow_succ,←P.pow_turn,eq,←scaleLinear]
    congr 1
    funext i
    simp only [scaleId, Int.natCast_mul, Int.mul_assoc]
  have res := congrArg (fun M => M (hJ x) j) w
  have signed (W : Mat d e) (x : Vec d) : W (hJ x) = fun j => W (A x) j + -(W (B x) j) := by
    funext l
    rw [funext (b x), Mat.add,Mat.neg]
  simp only [plus,Mat.thenM,Bridge.zero,ee,c] at res ⊢
  rw [signed U, signed V,signed U,signed V] at res
  simp only [Mat.add,Mat.neg] at res ⊢
  omega

theorem finite_later (le : k ≤ m)
    (h : finiteOrder P ((P.pow k).thenM X) H = true) :
    finiteOrder P ((P.pow m).thenM X) H = true := by
  obtain ⟨z,hz,w⟩ := finiteOrder_iff.mp h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
  have c : P.thenM (P.pow u) = (P.pow u).thenM P := Mat.ext (funext (P.pow_turn u))
  refine finiteOrder_iff.mpr ⟨z,hz,?_⟩
  have a : (scaleId d z).thenM ((P.pow (k+u)).thenM X) =
      (P.pow u).thenM ((scaleId d z).thenM ((P.pow k).thenM X)) := by
    apply Mat.ext
    funext x
    simp only [Mat.thenM,Nat.add_comm k u,Mat.pow_add,scaleLinear]
  unfold Torsion
  rw [a]
  exact Same.left w c

theorem stabilize_torsion
    (h : finiteOrder P ((P.pow k).thenM X) H = true) :
    finiteOrder P ((P.pow d).thenM X) H = true := by
  induction k with
  | zero => exact finite_later (Nat.zero_le _) h
  | succ k ih =>
    by_cases c : d ≤ k
    · exact ih (back_step c h)
    exact finite_later (by omega) h

#print axioms stabilize_torsion
end SFTDimension.CycleFire
