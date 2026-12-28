import SFTDimension.SignedRelationStrip
import SFTDimension.SignedRankReps

/-! Algebraic extension of an arbitrary signed walk by a stationary
summand. In a backward step the appended product is the stationary
matrix itself, with one inverse-time tick; thus the induced normalized
dimension action on the added summand is identity. Cost preservation
requires a separate periodic-basis argument, not assumed here. -/
namespace SFTDimension.Signed.StationarySum
open RelationTail Bipartite
variable {d e f a b c : Nat}

def sumZ (A : ZMat d e) (B : ZMat a b) : ZMat (d+a) (e+b) where
  act x := join (A (first x)) (B (last x))
  add x y i := by
    cases i using Fin.addCases <;> simp only [join_left,join_right,first_sum,last_sum,ZMat.add]

theorem sumZ_mul (A : ZMat d e) (B : ZMat a b) (C : ZMat e f) (D : ZMat b c) :
    (sumZ A B).mul (sumZ C D)=sumZ (A.mul C) (B.mul D) := by
  apply ZMat.ext
  funext x
  change join (C (first (join (A (first x)) (B (last x)))))
    (D (last (join (A (first x)) (B (last x)))))=_
  rw [first_join,last_join]
  rfl

theorem sumZ_id (d a : Nat) :
    sumZ (integral (Mat.id d)) (integral (Mat.id a))=integral (Mat.id (d+a)) := by
  apply ZMat.ext
  funext x
  exact join_first_last x

def powerZ (C : ZMat a a) (n : Nat) : ZMat a a :=
  match n with
  | 0=>integral (Mat.id a)
  | n+1=>(powerZ C n).mul C

theorem power_act (C : ZMat a a) (n : Nat) (x : Vec a) : powerZ C n x=C.iter n x := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change C (powerZ C n x)=C (C.iter n x)
    rw [ih]

theorem power_add (C : ZMat a a) (k l : Nat) :
    (powerZ C k).mul (powerZ C l)=powerZ C (k+l) := by
  apply ZMat.ext
  funext x
  change powerZ C l (powerZ C k x)=_
  rw [power_act,power_act,power_act]
  exact (Transport.iter_add C k l x).symm

def castProduct {d e k : Nat} {A : ZMat d d} {B : ZMat e e} {P Q : ZMat d e}
    (eq : P=Q) (w : Walk A B P k) : Walk A B Q k := eq ▸ w

noncomputable def extend {A : ZMat d d} {B : ZMat e e} {P : ZMat d e} {k : Nat}
    (w : Walk A B P k) (C : ZMat a a) :
    Walk (sumZ A C) (sumZ B C) (sumZ P (powerZ C k)) k := by
  induction w with
  | nil A=>exact castProduct (sumZ_id _ _).symm (.nil _)
  | edge R S rs sr =>
    exact .edge (sumZ R (integral (Mat.id a))) (sumZ S C)
      (by rw [sumZ_mul,rs];rfl) (by rw [sumZ_mul,sr];rfl)
  | back R S rs sr =>
    exact .back (sumZ R (integral (Mat.id a))) (sumZ S C)
      (by rw [sumZ_mul,rs];rfl) (by rw [sumZ_mul,sr];rfl)
  | @comp d e f k l A B D R S p q ih jh =>
    exact castProduct (by rw [sumZ_mul,power_add]) (.comp ih jh)

theorem sumZ_power (A : ZMat d d) (B : ZMat a a) (k : Nat) :
    powerZ (sumZ A B) k=sumZ (powerZ A k) (powerZ B k) := by
  induction k with
  | zero=>exact (sumZ_id _ _).symm
  | succ n ih=>
    change (powerZ (sumZ A B) n).mul (sumZ A B)=sumZ ((powerZ A n).mul A) ((powerZ B n).mul B)
    rw [ih,sumZ_mul]

/-- Every further stationary stage identifies the appended product with
the pure delay factor. No hidden shift appears on the original or added
coordinates. -/
theorem appended_action {A : ZMat d d} {B : ZMat e e} {P : ZMat d e} {k : Nat}
    (_w : Walk A B P k) (C : ZMat a a) (x : Vec (d+a)) :
    last (sumZ P (powerZ C k) x)=C.iter k (last x) := by
  change last (join (P (first x)) (powerZ C k (last x)))=_
  rw [last_join,power_act]

#print axioms extend
#print axioms appended_action
end SFTDimension.Signed.StationarySum
