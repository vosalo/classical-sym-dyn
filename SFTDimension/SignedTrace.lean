import SFTDimension.SignedDecision
import SFTDimension.NegativeTests

namespace SFTDimension.Signed
variable {d e : Nat}

def trZ (X : ZMat d d) := ((List.finRange d).map (fun i => X.entry i i)).sum

private theorem comm_sum {α β} (x : List α) (y : List β) (f : α → β → Int) :
    (x.map (fun i => (y.map (f i)).sum)).sum =
    (y.map (fun j => (x.map (fun i => f i j)).sum)).sum := by
  induction x with
  | nil =>
    induction y with
    | nil => rfl
    | cons j ys ih =>
      simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Int.zero_add] at *
      exact ih
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction y with
    | nil => simp
    | cons j y ih =>
      simp only [List.map_cons,List.sum_cons] at *
      omega

theorem trZ_swap (R : ZMat d e) (S : ZMat e d) :
    trZ (R.mul S) = trZ (S.mul R) := by
  simp only [trZ,ZMat.formula]
  rw [comm_sum (List.finRange d) (List.finRange e)
    (fun i k => R.entry i k * S.entry k i)]
  simp only [Int.mul_comm]

theorem trZ_flip (R : ZMat d e) (S : ZMat e d) (n : Nat) :
    trZ ((R.mul S).iter (n+1)) = trZ ((S.mul R).iter (n+1)) := by
  have move (t : Nat) : ((R.mul S).iter t).mul R = R.mul ((S.mul R).iter t) := by
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg (fun M => (M.mul S).mul R) ih
  change trZ ((((R.mul S).iter n).mul R).mul S) = _
  rw [move,trZ_swap]
  apply congrArg trZ
  exact ZMat.ext (funext fun x => (S.mul R).turn n x)

theorem Walk.traces {X : ZMat d d} {Y : ZMat e e} {R : ZMat d e} {k : Nat}
    (w : Walk X Y R k) (t : Nat) :
    trZ (X.iter (t+1)) = trZ (Y.iter (t+1)) := by
  induction w with
  | nil => rfl
  | edge R S h g => rw [← h,← g,trZ_flip]
  | back R S h g => rw [← h,← g,trZ_flip]
  | comp _ _ ih jh => exact ih.trans jh

theorem trZ_integral (A : Mat d d) : trZ (integral A) = (MissingPeriod.trace A : Int) := by
  simp only [trZ,MissingPeriod.trace,integral_entry]
  induction List.finRange d <;> simp_all

theorem same_counts {A : Mat d d} {B : Mat e e} (U : Iso A B) :
    OrbitCount.count A = OrbitCount.count B := by
  obtain ⟨_,_,_,⟨w⟩⟩ := lift_iso U
  apply funext
  apply NegativeTests.orbit_iff.mp
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have t := w.traces n
    rw [ZMat.iter_integral,ZMat.iter_integral,trZ_integral,trZ_integral] at t
    exact Int.ofNat_inj.mp t

end SFTDimension.Signed

