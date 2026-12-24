import SFTDimension.Representation
import SFTDimension.Whitehead

/-!
A concrete free resolution. Store a polynomial y by its running partial
evaluations x, i.e. x₀ = y₀ and xₙ₊₁ = xₙ A + yₙ₊₁. Thus Tail A is
the free polynomial module in unusual coordinates. Multiplication by
1 − tA in these coordinates is discrete differencing. Its image is
exactly the eventually zero sequences.
-/
namespace SFTDimension.PresentationModel
open Whitehead Lean.Grind AddCommMonoid AddCommGroup
variable {d : Nat} {A : Mat d d}

@[ext] theorem ext {x y : Tail A} (h : ∀ n, x.atN n = y.atN n) : x = y := by
  cases x; cases y; congr; exact funext h

instance tg (A : Mat d d) : AddCommGroup (Tail A) where
  zero := ⟨fun _ _ => 0,0,by simp⟩
  add := Tail.plus
  neg := Tail.minus
  sub x y := x.plus y.minus
  add_zero _ := ext (fun _ => funext (fun _ => Int.add_zero _))
  add_comm _ _ := ext (fun _ => funext (fun _ => Int.add_comm _ _))
  add_assoc _ _ _ := ext (fun _ => funext (fun _ => Int.add_assoc _ _ _))
  neg_add_cancel _ := ext (fun _ => funext (fun _ => Int.add_left_neg _))
  sub_eq_add_neg _ _ := rfl

instance dg (A : Mat d d) : AddCommGroup (Dim A) where
  zero := (0 : Dim A)
  add := (· + ·)
  neg := Neg.neg
  sub x y := x + -y
  add_zero x := by
    obtain ⟨n,v,rfl⟩ := Dim.stage_surj x
    rw [← Dim.stage_zero (A := A) n,← Dim.stage_add]
    simp only [Int.add_zero]
  add_comm x y := by
    obtain ⟨n,v,w,rfl,rfl⟩ := Dim.same_stage x y
    rw [← Dim.stage_add,← Dim.stage_add]
    simp only [Int.add_comm]
  add_assoc x y z := by
    refine Quotient.inductionOn x (fun a : Tail A => ?_)
    refine Quotient.inductionOn y (fun b : Tail A => ?_)
    refine Quotient.inductionOn z (fun c : Tail A => ?_)
    exact congrArg Dim.mk (add_assoc a b c)
  neg_add_cancel x := by
    obtain ⟨n,v,rfl⟩ := Dim.stage_surj x
    rw [← Dim.stage_neg,← Dim.stage_add]
    simp only [Int.add_left_neg,Dim.stage_zero]
  sub_eq_add_neg _ _ := rfl

def push (x : Tail A) : Tail A where
  atN
    | 0 => fun _ => 0
    | n+1 => x.atN n
  law := by
    obtain ⟨k,h⟩ := x.law
    refine ⟨k+1, ?_⟩
    rintro (_|n) hn
    · omega
    · exact h n (by omega)

def free (A : Mat d d) : Space where
  carrier := Tail A
  t := push
  t_add x y := by
    apply ext
    rintro (_|n)
    · exact funext (fun _ => rfl)
    · rfl

def limit (A : Mat d d) : Space where
  carrier := Dim A
  t := Dim.delay
  t_add x y := by
    obtain ⟨n,v,w,rfl,rfl⟩ := Dim.same_stage x y
    rw [← Dim.stage_add,Dim.delay_stage,Dim.stage_add,Dim.delay_stage,Dim.delay_stage]

def quotient (A : Mat d d) : Hom (free A) (limit A) where
  fn := Dim.mk
  add _ _ := rfl
  time x := by
    apply Dim.eq_mk.mpr
    refine ⟨1,?_⟩
    rintro (_|n) hn
    · omega
    · rfl

def shiftA (A : Mat d d) : Hom (free A) (free A) where
  fn := Tail.map A (fun _ => rfl)
  add x y := ext (fun n => funext (A.add (x.atN n) (y.atN n)))
  time x := by
    apply ext
    rintro (_|n)
    · exact A.zero
    · rfl

def delta (A : Mat d d) : Hom (free A) (free A) :=
  (Hom.ident _).plus (((free A).tMap.comp (shiftA A)).minus)

def coef (x : Tail A) (n : Nat) : Vec d := (delta A x).atN n
theorem coef_zero (x : Tail A) : coef x 0 = x.atN 0 :=
  funext (fun _ => Int.add_zero _)
theorem coef_succ (x : Tail A) (n i) :
    coef x (n+1) i = x.atN (n+1) i + -A (x.atN n) i := rfl

theorem finite (x : Tail A) : ∃ k, ∀ n ≥ k, coef x n = fun _ => 0 := by
  obtain ⟨k,h⟩ := x.law
  refine ⟨k+1,?_⟩
  rintro (_|n) hn
  · omega
  · funext i
    rw [coef_succ,h n (by omega),Int.add_right_neg]

theorem inj (A : Mat d d) : Function.Injective (delta A) := by
  intro x y he
  apply ext
  have hh (n) : coef x n = coef y n := congrArg (fun z : Tail A => z.atN n) he
  intro n
  induction n with
  | zero => rw [← coef_zero,← coef_zero,hh]
  | succ n ih =>
    funext i
    have e := congrFun (hh (n+1)) i
    rw [coef_succ,coef_succ,ih] at e
    omega

def partials (A : Mat d d) (y : Nat → Vec d) : Nat → Vec d
  | 0 => y 0
  | n+1 => fun i => A (partials A y n) i + y (n+1) i

theorem solve (y : Nat → Vec d) (k : Nat) (hy : ∀ n ≥ k, y n = fun _ => 0) :
    ∃ x : Tail A, ∀ n, coef x n = y n := by
  have h (n) (hn : n ≥ k) : partials A y (n+1) = A (partials A y n) := by
    rw [partials,hy _ (by omega)]
    simp only [Int.add_zero]
  let x : Tail A := ⟨partials A y,k,h⟩
  refine ⟨x,?_⟩
  rintro (_|n)
  · rw [coef_zero]; rfl
  · funext i
    rw [coef_succ]
    change partials A y (n+1) i + -A (partials A y n) i = _
    rw [partials]
    dsimp; omega

def presentation (A : Mat d d) : Presentation (free A) (limit A) where
  F := delta A
  π := quotient A
  inj := inj A
  onto y := by
    obtain ⟨n,v,h⟩ := Dim.stage_surj y
    exact ⟨Tail.start A n v,h⟩
  exactAt x := by
    have hzero : (0 : Dim A) = Dim.mk (0 : Tail A) := by
      apply Dim.eq_mk.mpr
      exact ⟨0,fun n _ => (A.pow (n-0)).zero⟩
    change Dim.mk x = (0 : Dim A) ↔ _
    rw [hzero,Dim.eq_mk]
    constructor
    · rintro ⟨k,h⟩
      obtain ⟨z,g⟩ := solve (A := A) x.atN k h
      exact ⟨z,ext g⟩
    · rintro ⟨z,rfl⟩
      exact finite z
  normalized x := by
    refine ⟨-shiftA A x,?_⟩
    change x + -((free A).t (shiftA A x)) - x = (free A).t (-shiftA A x)
    rw [Space.t_neg,sub_eq_add_neg,add_comm x,add_assoc,add_neg_cancel,add_zero]

def orderedAuto (U : Iso A A) : Auto (limit A) where
  f := ⟨U.act,U.forward.add,U.forward.delay_eq⟩
  g := ⟨U.inv,U.backward.add,U.backward.delay_eq⟩
  left := U.left
  right := U.right

end SFTDimension.PresentationModel
