import SFTDimension.NamedTraversal
import SFTDimension.InactiveBasis

/-!
Congruent factor-by-factor signed shadow paths have exactly the
same protected cost, even when the intermediate (signed) adjacency
matrices differ. This is the interface needed by weighted signed
long-root simulations: the source and destination may have signed
high coefficients, but all elementary factors have nonnegative
congruent shadows.
-/
namespace SFTDimension.Signed
open Periodic PeriodicAction

inductive Walk.Shadow (J : Nat) :
    {d e k : Nat} → {A : ZMat d d} → {B : ZMat e e} → {P : ZMat d e} →
    {A' : ZMat d d} → {B' : ZMat e e} → {P' : ZMat d e} →
    Walk A B P k → Walk A' B' P' k → Prop where
  | nil {d} (A A' : ZMat d d) :
      Shadow J (.nil A) (.nil A')
  | edge {d e : Nat} {R R' : ZMat d e} {S S' : ZMat e d}
      (hR : Cong J R R') (hS : Cong J S S') :
      Shadow J (.edge R S rfl rfl) (.edge R' S' rfl rfl)
  | back {d e : Nat} {R R' : ZMat d e} {S S' : ZMat e d}
      (hR : Cong J R R') (hS : Cong J S S') :
      Shadow J (.back R S rfl rfl) (.back R' S' rfl rfl)
  | comp {d e f k l : Nat}
      {A : ZMat d d} {B : ZMat e e} {C : ZMat f f} {P : ZMat d e} {Q : ZMat e f}
      {A' : ZMat d d} {B' : ZMat e e} {C' : ZMat f f} {P' : ZMat d e} {Q' : ZMat e f}
      {p : Walk A B P k} {q : Walk B C Q l} {p' : Walk A' B' P' k} {q' : Walk B' C' Q' l}
      (h : Shadow J p p') (g : Shadow J q q') :
      Shadow J (p.comp q) (p'.comp q')

theorem Walk.Shadow.cost_eq {J d e k n : Nat}
    {A : ZMat d d} {B : ZMat e e} {P : ZMat d e}
    {A' : ZMat d d} {B' : ZMat e e} {P' : ZMat d e}
    {p : Walk A B P k} {p' : Walk A' B' P' k}
    (h : Shadow J p p') (bound : n≤J) : p.value n=p'.value n := by
  induction h with
  | nil=>rfl
  | edge hR hS=>exact cost_congr hR hS bound
  | back hR hS=>simp only [Walk.value,cost_congr hR hS bound]
  | comp h g ih ig=>simp only [Walk.value,ih,ig]

/-- If the supplied nonnegative shadow is already tracked by a
genuine conjugacy, the signed path has its exact finite SG.
This consumes a factorized shadow, not merely endpoint
congruence, and says nothing about realizing the signed map. -/
theorem Walk.Shadow.actual_cost {J d e k n : Nat}
    {A : ZMat d d} {B : ZMat e e} {P : ZMat d e}
    {A' : Mat d d} {B' : Mat e e} {P' : Mat d e}
    {p : Walk A B P k} {p' : Walk (integral A') (integral B') (integral P') k}
    (h : Shadow J p p') (U : Iso A' B') (rep : Represents U.act P' k)
    (F : BlockIso A' B') (track : Tracks U.act F.act)
    (hn : 0<n) (bound : n≤J) :
    p.value n=sg (action F) n := by
  rw [h.cost_eq bound,←chi_read U p' rep hn,←track.readout hn]

#print axioms Walk.Shadow.cost_eq
#print axioms Walk.Shadow.actual_cost
end SFTDimension.Signed
