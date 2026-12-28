import SFTDimension.WheelDown

/-! A finite-presentation decision procedure for the canonical
dimension image on cyclic extensions of aperiodic component orders.
The mathematical return-to-original implication is isolated in
Wheel.Sufficient. The program itself uses only the input data. -/
namespace SFTDimension.Shear
open Bipartite Components Signed Signed.Effective
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e p q : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

namespace Wheel
def Sufficient : Prop :=
  ∀ {d e p : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} (c : Layers A p) (t : Layers B p),
    (∀ i j, 0 < mult R i j → t.color j = c.color i) →
    (∀ x, R (A x) = B (R x)) →
    Attains c.base t.base (integral (c.slice t R)) → Attains A B (integral R)

/-- An advance in the reverse rectangle keeps the forward rectangle
literal. A strictly positive return lag handles the padded zero rows. -/
def extendReverse (A : Mat d d) (S : Mat e d) (q p : Nat) :=
  S.thenM (A.pow ((q+1)*p-q))

theorem pad (hp : 0 < p) (h : SE A B R S q) :
    SE A B R (extendReverse A S q p) ((q+1)*p) := by
  let k := (q+1)*p-q
  have eq : q+k = (q+1)*p := Nat.add_sub_of_le (Nat.le_trans (Nat.le_succ q)
    (Nat.le_mul_of_pos_right (q+1) hp))
  refine ⟨h.forward,?_,?_,?_⟩
  · intro y
    change A.pow k (S (B y)) = A (A.pow k (S y))
    rw [h.backward,Mat.pow_turn]
  · intro x
    change A.pow k (S (R x)) = _
    rw [h.rs,←A.pow_add,eq]
  · intro y
    change R (A.pow k (S y)) = _
    rw [Dim.commute_pow R h.forward,h.sr,←B.pow_add,eq]

def trial (v : Data A B) (c : Layers A p) (t : Layers B p) :=
  if f : ∀ i j, 0 < mult v.P i j → t.color j = c.color i then
    if b : ∀ j i, 0 < mult (extendReverse A v.Q (v.k+v.l) p) j i → c.color i = t.color j then
      realizes ⟨_,_,v.k+v.l+1,0,slice_se c t (pad c.pos v.h) f b (Nat.succ_pos _)⟩
    else false
  else false

theorem read_trial (up : Sufficient) (v : Data A B) (c : Layers A p) (t : Layers B p)
    (x : Aperiodic c.base) (h : trial v c t = true) : Attains A B (integral v.P) := by
  unfold trial at h
  split at h
  next f =>
    split at h
    next b =>
      let w : Data c.base t.base := ⟨_,_,v.k+v.l+1,0,slice_se c t (pad c.pos v.h) f b (Nat.succ_pos _)⟩
      change realizes w = true at h
      rw [realizes_iff x,realizes_iff_path,
        ←attain_path (V:=w.iso.act) (map_rep w.P w.h.forward w.k) w.h.forward] at h
      exact up c t f v.h.forward h
    next => contradiction
  next => contradiction

theorem make_trial (y : ∀ j, Reach B j j) (v : Data A B) (c : Layers A p)
    (x : Aperiodic c.base) (a : Attains A B (integral v.P)) :
    ∃ t : Layers B p, trial v c t = true := by
  obtain ⟨t,f,b⟩ := color_across c y (pad c.pos v.h) (Nat.dvd_mul_left _ _)
  let w : Data c.base t.base := ⟨_,_,v.k+v.l+1,0,slice_se c t (pad c.pos v.h) f b (Nat.succ_pos _)⟩
  refine ⟨t,?_⟩
  rw [trial,dif_pos f,dif_pos b]
  change realizes w = true
  rw [realizes_iff x,realizes_iff_path,
    ←attain_path (V:=w.iso.act) (map_rep w.P w.h.forward w.k) w.h.forward]
  exact slice_down c t y f a

def run (v : Data A B) :=
  (choices A).any fun c =>
    hasWait (prune c.2.base).M && (clocks B c.1).any (trial v c.2)

theorem run_of_lift (up : Sufficient) (x : Layered A) (a : ∀ i, Reach A i i)
    (b : ∀ j, Reach B j j) (v : Data A B) :
    run v = true ↔ Attains A B (integral v.P) := by
  rw [run,List.any_eq_true]
  constructor
  · rintro ⟨⟨p,c⟩,_,h⟩
    rw [Bool.and_eq_true,List.any_eq_true] at h
    obtain ⟨z,t,_,g⟩ := h
    exact read_trial up v c t ((prune_components _).mp z) g
  · intro h
    obtain ⟨⟨p,c⟩,m,z⟩ := List.any_eq_true.mp ((layerTest_iff a).mpr x)
    obtain ⟨t,g⟩ := make_trial b v c ((prune_components _).mp z) h
    exact ⟨⟨p,c⟩,m,by rw [Bool.and_eq_true,List.any_eq_true]; exact ⟨z,t,mem_clocks _,g⟩⟩
end Wheel

def wheelRealizes (v : Data A B) := Wheel.run (shrink v)

theorem wheelRealizes_of_lift (up : Wheel.Sufficient) (x : layered A) (v : Data A B) :
    wheelRealizes v = true ↔ ∃ F : BlockIso A B, canonical F = v.iso.act := by
  rw [wheelRealizes,Wheel.run_of_lift up x (prune A).recurrent (prune B).recurrent,
    realizes_iff_path,←attain_path (V:=v.iso.act) (map_rep v.P v.h.forward v.k) v.h.forward]
  exact rebase (reverse_product (prune A).pair) (prune B).pair.forget v.h.forward

theorem wheelRange_of_lift (up : Wheel.Sufficient) (x : layered A) (u : Iso A B) :
    (∃ F : BlockIso A B, canonical F = u.act) ↔
      ∃ v : Data A B, u.act = v.iso.act ∧ wheelRealizes v = true := by
  constructor
  · intro h
    obtain ⟨R,S,k,l,a,e⟩ := present u
    refine ⟨⟨R,S,k,l,a⟩,e,(wheelRealizes_of_lift up x _).mpr ?_⟩
    rw [e] at h; exact h
  · rintro ⟨v,e,h⟩
    rw [e]; exact (wheelRealizes_of_lift up x v).mp h

variable (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e)
  (R : RawMatrixDecision.Rect d e) (S : RawMatrixDecision.Rect e d) (k l : Nat)

def wheelMarked : Option Bool :=
  if layerTest (prune (matrix P)).M then
    if h : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l) then some (wheelRealizes ⟨_,_,k,l,h⟩)
    else none
  else none

theorem wheelMarked_of_lift (up : Wheel.Sufficient) (P : RawMatrixDecision.Rect d d)
    (Q : RawMatrixDecision.Rect e e) (R : RawMatrixDecision.Rect d e)
    (S : RawMatrixDecision.Rect e d) (k l : Nat) :
    match wheelMarked P Q R S k l with
    | none => ¬ (layered (matrix P) ∧ SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l))
    | some b => layered (matrix P) ∧
        ∃ a : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l),
        (b = true ↔ ∃ F : BlockIso (matrix P) (matrix Q), canonical F = a.iso.act) ∧
        (b = true ↔ ∃ N, ∀ i j, N ≤ i → N ≤ j →
          PairedProduct (matrix P) (matrix Q) ((matrix R).thenM ((matrix Q).pow i))
            ((matrix S).thenM ((matrix P).pow j)) (k+l+i+j)) := by
  unfold wheelMarked
  by_cases x : layerTest (prune (matrix P)).M = true
  · rw [if_pos x]
    have p : layered (matrix P) := layer_of_test x
    by_cases u : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l)
    · rw [dif_pos u]
      refine ⟨p,u,wheelRealizes_of_lift up p _,?_⟩
      rw [wheelRealizes_of_lift up p,realizes_iff_path]
      exact PairedProduct.eventual u
    · rw [dif_neg u]; exact fun m => u m.2
  · rw [if_neg x]; exact fun m => x ((layerTest_iff (prune _).recurrent).mpr m.1)

#print axioms wheelMarked
#print axioms wheelMarked_of_lift
#print axioms wheelRange_of_lift
end SFTDimension.Shear
