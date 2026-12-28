import SFTDimension.WheelDecide
import SFTDimension.WheelSigned

/-! Marked realization on cyclic extensions, including all irreducible
periods. The section tests are ordinary, executable definitions. -/
namespace SFTDimension.Shear
open Bipartite Components Signed Signed.Effective
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e p : Nat} {A : Mat d d} {B : Mat e e}

theorem Wheel.sufficient : Wheel.Sufficient := fun c t => Wheel.slice_up c t

theorem layered_of_clock (c : Layers A p) (x : Aperiodic c.base) : layered A := by
  obtain ⟨t,z⟩ := tower_down (prune A).recurrent c (prune A).chain
  exact ⟨p,t,x.across z⟩

theorem irreducible_layered (x : Irreducible A) : layered A := by
  let h := Combine.cyclic x
  let c : Layers A h.period := ⟨h.positive,h.color,h.small,h.advances⟩
  apply layered_of_clock c
  apply (recurrent_wait_iff _).mp
  intro i r
  obtain ⟨_,hi,_⟩ := MultiBridgeImage.reach_of_mask r
  obtain ⟨k,g⟩ := late_loop h i
  refine ⟨k,fun j le => (c.section (of_decide_eq_true hi) j).mpr ?_⟩
  rw [Cyclic.Reach,CycleFire.pow_mul,Nat.mul_comm]
  exact g j le

theorem wheelRealizes_iff (x : layered A) (v : Data A B) :
    wheelRealizes v = true ↔ ∃ F : BlockIso A B, canonical F = v.iso.act :=
  wheelRealizes_of_lift Wheel.sufficient x v

theorem wheelRange (x : layered A) (u : Iso A B) :
    (∃ F : BlockIso A B, canonical F = u.act) ↔
      ∃ v : Data A B, u.act = v.iso.act ∧ wheelRealizes v = true :=
  wheelRange_of_lift Wheel.sufficient x u

theorem irreducible_range (x : Irreducible A) (u : Iso A B) :
    (∃ F : BlockIso A B, canonical F = u.act) ↔
      ∃ v : Data A B, u.act = v.iso.act ∧ wheelRealizes v = true :=
  wheelRange (irreducible_layered x) u

theorem wheelMarked_spec (P : RawMatrixDecision.Rect d d)
    (Q : RawMatrixDecision.Rect e e) (R : RawMatrixDecision.Rect d e)
    (S : RawMatrixDecision.Rect e d) (k l : Nat) :
    match wheelMarked P Q R S k l with
    | none => ¬ (layered (matrix P) ∧ SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l))
    | some b => layered (matrix P) ∧
        ∃ a : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l),
        (b = true ↔ ∃ F : BlockIso (matrix P) (matrix Q), canonical F = a.iso.act) ∧
        (b = true ↔ ∃ N, ∀ i j, N ≤ i → N ≤ j →
          PairedProduct (matrix P) (matrix Q) ((matrix R).thenM ((matrix Q).pow i))
            ((matrix S).thenM ((matrix P).pow j)) (k+l+i+j)) :=
  wheelMarked_of_lift Wheel.sufficient P Q R S k l

def Generous (A : Mat d d) := ∃ p, ∃ c : Layers A p,
    Aperiodic c.base ∧ ∀ C : Component c.base, Supplied C.matrix

theorem wheel_supplied (x : Generous A) (v : Data A B) :
    Attains A B (integral v.P) := by
  obtain ⟨p,c,u,h⟩ := x
  let w : Data A (prune B).M :=
    ⟨_,_,v.k+v.l,(prune B).lag,BridgeTransport.compose_se v.h (prune B).pair.se⟩
  have a := Wheel.pad c.pos w.h
  obtain ⟨t,f,b⟩ := color_across c (prune B).recurrent a (Nat.dvd_mul_left _ _)
  let s : Data c.base t.base := ⟨_,_,w.k+w.l+1,0,slice_se c t a f b (Nat.succ_pos _)⟩
  exact Attains.cancel_right (prune B).pair.forget v.h.forward
    (Wheel.slice_up c t f w.h.forward (fork_all_supplied u h s))

theorem wheel_every_map (x : Generous A) (u : Iso A B) :
    ∃ F : BlockIso A B, canonical F = u.act := by
  obtain ⟨R,S,k,l,a,z⟩ := present u
  rw [z,realizes_iff_path]
  exact (attain_path (map_rep R a.forward k) a.forward).mp (wheel_supplied x ⟨R,S,k,l,a⟩)

theorem wheel_ordinary_iff (x : Generous A) :
    (∃ R S n, SE A B R S n) ↔ Strong A B := by
  constructor
  · rintro ⟨R,S,n,a⟩
    obtain ⟨_,_,u,_⟩ := (wheel_supplied x ⟨R,S,n,0,a⟩).2
    exact u.strong
  · intro u
    obtain ⟨R,q⟩ := u.product
    exact ⟨R,BridgeProducts.shift_equivalence q⟩

#print axioms wheelMarked_spec
#print axioms irreducible_range
#print axioms wheel_every_map
#print axioms wheel_ordinary_iff
end SFTDimension.Shear
