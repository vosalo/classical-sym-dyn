import SFTDimension.TupleBasis

/-!
Integral coordinates on finitely supported sequences satisfying a linear
recurrence. The entire sequence determines the coordinate uniquely, even
when neither of the matrices in the recurrence is injective.
-/
namespace SFTDimension.Signed
variable {d k t : Nat} {A N : ZMat d d}

structure NilTower (A N : ZMat d d) (k t : Nat) where
  m : Nat
  P : Nat → ZMat m d
  inj : ∀ x y, (∀ i, P i x = P i y) → x = y
  sp : ∀ v : Nat → Vec d,
    ((∀ i, t ≤ i → v i = fun _ => 0) ∧ ∀ i, A.iter k (v (i+1)) = N (v i)) ↔
      ∃ z, ∀ i, P i z = v i

namespace NilTower
variable (U : NilTower A N k t)

theorem zero (i : Nat) (hi : t ≤ i) (x : Vec U.m) : U.P i x = fun _ => 0 :=
  ((U.sp (fun j => U.P j x)).mpr ⟨x,fun _ => rfl⟩).1 i hi

theorem link (i : Nat) (x : Vec U.m) : A.iter k (U.P (i+1) x) = N (U.P i x) :=
  ((U.sp (fun j => U.P j x)).mpr ⟨x,fun _ => rfl⟩).2 i

theorem lift {s : Nat} (F : Nat → ZMat s d)
    (zero : ∀ i, t ≤ i → ∀ x, F i x = fun _ => 0)
    (link : ∀ i x, A.iter k (F (i+1) x) = N (F i x)) :
    ∃ W : ZMat s U.m, ∀ i x, U.P i (W x) = F i x := by
  have cover (x : Vec s) : ∃ z, ∀ i, U.P i z = F i x :=
    (U.sp (fun i => F i x)).mp ⟨fun i h => zero i h x,fun i => link i x⟩
  let c := fun x => Classical.choose (cover x)
  have hc (x i) : U.P i (c x) = F i x := Classical.choose_spec (cover x) i
  refine ⟨⟨c,?_⟩,fun i x => hc x i⟩
  intro x y j
  have eq : c (fun a => x a + y a) = fun a => c x a + c y a := by
    apply U.inj
    intro i
    rw [hc,funext ((U.P i).add _ _),hc,hc,funext ((F i).add _ _)]
  exact congrFun eq j

private def fill (x : Fin t → Vec d) (i : Nat) : Vec d :=
  if h : i < t then x ⟨i,h⟩ else fun _ => 0

private theorem fill_add (x y : Fin t → Vec d) (i : Nat) :
    fill (fun r j => x r j + y r j) i = fun j => fill x i j + fill y i j := by
  by_cases h : i < t <;> simp [fill,h]

private theorem fill_neg (x : Fin t → Vec d) (i : Nat) :
    fill (fun r j => -x r j) i = fun j => -fill x i j := by
  by_cases h : i < t <;> simp [fill,h]

theorem nonempty (A N : ZMat d d) (k t : Nat) : Nonempty (NilTower A N k t) := by
  let H := fun x : Fin t → Vec d => ∀ i, A.iter k (fill x (i+1)) = N (fill x i)
  have hz : H (fun _ _ => 0) := by
    intro i
    simp [fill]
  have add : ∀ {x y}, H x → H y → H (fun r j => x r j + y r j) := by
    intro x y hx hy i
    rw [fill_add,fill_add,funext ((A.iter k).add _ _),funext (N.add _ _),hx i,hy i]
  have neg : ∀ {x}, H x → H (fun r j => -x r j) := by
    intro x hx i
    rw [fill_neg,fill_neg,funext ((A.iter k).neg _),funext (N.neg _),hx i]
  obtain ⟨m,Q,inj,sp⟩ := tuple_basis H hz add neg
  let P (i : Nat) : ZMat m d :=
    if h : i < t then Q ⟨i,h⟩ else ⟨fun _ _ => 0,by simp⟩
  have inside (i : Fin t) : P i.val = Q i := by simp [P,i.isLt]
  have outside (i : Nat) (hi : t ≤ i) (x) : P i x = fun _ => 0 := by
    simp [P,Nat.not_lt_of_ge hi]
  refine ⟨⟨m,P,?_,?_⟩⟩
  · intro x y he
    apply inj
    intro i
    rw [← inside i,he]
  · intro v
    constructor
    · rintro ⟨v0,vh⟩
      let x : Fin t → Vec d := fun i => v i.val
      have ex (i : Nat) : fill x i = v i := by
        unfold fill
        split
        · rfl
        next h => exact (v0 i (Nat.le_of_not_gt h)).symm
      have hx : H x := by intro i; rw [ex,ex,vh]
      obtain ⟨z,hz⟩ := (sp x).mp hx
      refine ⟨z,fun i => ?_⟩
      by_cases h : i < t
      · exact (congrArg (fun M : ZMat m d => M z) (inside ⟨i,h⟩)).trans (hz _)
      · have ge := Nat.le_of_not_gt h
        rw [outside i ge,v0 i ge]
    · rintro ⟨z,hv⟩
      rw [← funext hv]
      have hx := (sp (fun i => Q i z)).mpr ⟨z,fun _ => rfl⟩
      have ex (i : Nat) : fill (fun j => Q j z) i = P i z := by
        by_cases h : i < t <;> simp [fill,P,h]
      refine ⟨fun i hi => outside i hi z,fun i => ?_⟩
      dsimp only
      rw [← ex,← ex]
      exact hx i

end NilTower
end SFTDimension.Signed
