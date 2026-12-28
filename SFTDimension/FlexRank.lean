import SFTDimension.FlexChart

namespace SFTDimension.ClockTrace.Flex
open Lean.Grind Semiring OrderGraph.RationalCoordinate
open OrderGraph.Normalization (plus scale finite_linear_surj)
variable {n : Nat} {T : Setup n}

/-- An injection into a smaller rational vector space would yield a
nonsurjective injective endomorphism by zero padding. -/
theorem rank_le {m l : Nat} (F : VecQ m → VecQ l) (inj : Function.Injective F)
    (add : ∀ x y, F (plus x y)=plus (F x) (F y))
    (mul : ∀ a x, F (scale a x)=scale a (F x)) : m ≤ l := by
  by_cases e : l<m
  · let G : VecQ m → VecQ m := fun x i => if h : i.val<l then F x ⟨i.val,h⟩ else 0
    have lin : OrderGraph.Normalization.Linear G := by
      constructor
      · intro x y; funext i; simp only [G,add,plus]; split <;> first | rfl | simp | grind
      · intro a x; funext i; simp only [G,mul,scale]; split <;> simp
    have gi : Function.Injective G := by
      intro x y h
      apply inj
      funext i
      simpa only [G,dif_pos i.isLt] using congrFun h ⟨i.val,Nat.lt_trans i.isLt e⟩
    obtain ⟨x,h⟩ := finite_linear_surj m G lin gi (fun _=>1)
    have h' := congrFun h ⟨l,e⟩
    simp [G] at h'
  · omega

namespace Ideal
variable (D E : Ideal T)

def transfer (a : RingQ T) (x : VecQ D.rank) := E.project (a*D.readQ x)

theorem transfer_eq (a : RingQ T) (h : E.e*a=a) (x : VecQ D.rank) :
    E.readQ (D.transfer E a x)=a*D.readQ x := by
  rw [transfer,E.project_eq,←mul_assoc,h]

theorem rank_le_of (a b : RingQ T) (h : E.e*a=a) (k : b*a=D.e) : D.rank ≤ E.rank := by
  apply rank_le (D.transfer E a)
  · intro x y eq
    have t := congrArg (fun z=>b*E.readQ z) eq
    dsimp only at t
    rw [D.transfer_eq E a h,D.transfer_eq E a h,←mul_assoc,k,D.supported,
      ←mul_assoc,k,D.supported] at t
    exact D.injQ t
  · intro x y; apply E.injQ
    rw [E.addQ,D.transfer_eq E a h,D.transfer_eq E a h,D.transfer_eq E a h,D.addQ,left_distrib]
  · intro c x; apply E.injQ
    rw [E.scaleQ,D.transfer_eq E a h,D.transfer_eq E a h,D.scaleQ,←mul_assoc,
      ←(scalars T).central,mul_assoc]

theorem same_rank (p : CornerLift.Pair D.e E.e) : D.rank=E.rank :=
  Nat.le_antisymm (D.rank_le_of E p.x p.y p.sx.l p.yx) (E.rank_le_of D p.y p.x p.sy.l p.xy)

end Ideal
end SFTDimension.ClockTrace.Flex
