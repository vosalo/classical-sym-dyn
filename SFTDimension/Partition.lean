import SFTDimension.Dynamics

namespace SFTDimension.Williams
open Bipartite
noncomputable section
open Classical

/-- A finite partition observed at each integer time. Every name occurs. -/
structure Part (X : Type) where
  size : Nat
  obs : X → Int → Fin size
  onto : ∀ i, ∃ x t, obs x t = i

variable {X : Type}

def Part.Markov (P : Part X) : Prop :=
  ∀ x y i j, P.obs x i = P.obs y j →
    ∃ z, (∀ t : Int, t ≤ 0 → P.obs z t = P.obs x (i+t)) ∧
         (∀ t : Int, 0 ≤ t → P.obs z t = P.obs y (j+t))

def Part.rel (P : Part X) (i j : Fin P.size) : Prop :=
  ∃ x t, P.obs x t = i ∧ P.obs x (t+1) = j

def inc {d e : Nat} (R : Fin d → Fin e → Prop) : Mat d e :=
  Mat.fromRows (fun i j => if R i j then 1 else 0)
    (by intro i j; dsimp; split <;> simp)

theorem mult_inc {d e : Nat} (R : Fin d → Fin e → Prop) (i j) :
    mult (inc R) i j = if R i j then 1 else 0 := by
  rw [inc,mult,Mat.fromRows_unit]; split <;> rfl

def Part.mat (P : Part X) := inc P.rel

def Split (P Q : Part X) {Y : Type} (f : X → Int → Y) (s : Int) : Prop :=
  ∀ x y i j, Q.obs x i = Q.obs y j ↔
    P.obs x i = P.obs y j ∧ f x (i+s) = f y (j+s)

def Known (P : Part X) {Y : Type} (f : X → Int → Y) : Prop :=
  ∀ x y i j, P.obs x i = P.obs y j → f x i = f y j

end
end SFTDimension.Williams

