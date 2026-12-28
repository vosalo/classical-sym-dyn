import SFTDimension.RotorCalibrationOrder

/-! Simultaneous high-jet balancing of an arbitrary comparison by
actual periodic rotor digits and a purely dummy word. No cyclic order
lower bound is needed. The left rotor word is relatively trivial; its
right word accounts for the complete defect of the comparison. -/
namespace SFTDimension.Signed.Countdown.RotationStage.Family
open LayerSymbol LayerSymbol.Laws LayerSymbol.Poly RelativeFiniteCover RelativeRankDescent
variable {d n : Nat}

def dummyRead (T : Triple (Fin d)) (N : Nat) (v : Digits n) : W (Fin d) :=
  rightRead (fun _=>T) N v

def balancedL (Ts : Nat→Triple (Fin d)) (T : Triple (Fin d)) (N : Nat)
    (u : W (Fin d)) (v w : Digits N) : W (Fin d) :=
  (dummyRead T N w)⁻¹ * (leftRead Ts N v*u)

def balancedR (Ts : Nat→Triple (Fin d)) (T : Triple (Fin d)) (N : Nat)
    (u : W (Fin d)) (v w : Digits N) : W (Fin d) :=
  (dummyRead T N w)⁻¹ * (rightRead Ts N v*u)

theorem same_class (Ts : Nat→Triple (Fin d)) {N : Nat}
    {u w : W (Fin d)} {v : Digits N} (rel : Rel N false (u*w⁻¹) (rightRead Ts N v)) :
    Rel N false (leftRead Ts N v*u) (rightRead Ts N v*w) := by
  have t : Rel N false u (rightRead Ts N v*w) :=
    (Rel.exactEq (x:=u) (y:=(u*w⁻¹)*w) (fun x=>by rw [act_mul,act_mul,rev_act])).join
      (.mul rel (.r _))
  exact (Rel.mul (left_rel Ts N v) t).join (.exactEq fun _=>rfl)

theorem normalize_both (T : Triple (Fin d)) (Ts : Nat→Triple (Fin d)) {N : Nat}
    {u w : W (Fin d)} (hu : Jet N u) (hw : Jet N w) :
    ∃ v z : Digits N, Rel N false (u*w⁻¹) (rightRead Ts N v) ∧
      Rel N false (balancedL Ts T N u v z) 1 ∧
      Rel N false (balancedR Ts T N w v z) 1 := by
  obtain ⟨v,x,_⟩:=cancel_high T Ts (hu.mul hw.inv) (Nat.le_refl N)
  have t:=same_class Ts x
  have hi := (right_jet T Ts N v).mul hw
  obtain ⟨z,hz⟩ := cover (rotorFamily T (fun _=>T) N) hi N (Nat.le_refl N)
  rw [read_def T (fun _=>T) N] at hz
  have r : Rel N false (balancedR Ts T N w v z) 1 := by
    apply (Rel.mul (.r _) hz).join
    exact .exactEq (rev_act _)
  have l : Rel N false (balancedL Ts T N u v z) 1 :=
    (Rel.mul (.r _) t).join r
  exact ⟨v,z,x,l,r⟩

#print axioms normalize_both
end SFTDimension.Signed.Countdown.RotationStage.Family
