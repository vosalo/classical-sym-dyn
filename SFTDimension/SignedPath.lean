import SFTDimension.SignedTriangle
import SFTDimension.Williams

/-!
A finite signed path records its exact row product and its inverse-time
delay. It has a computable cost row. Any genuine positive traversal gives
such a signed path with the *same* dimension action and actual periodic
action, including backward edges. This supplies a necessary test, without
claiming that every isomorphism admits such a path, or that different
paths for the same isomorphism have the same cost.
-/

namespace SFTDimension.Signed
open Periodic PeriodicAction Bipartite OrbitCount Dim

inductive Walk : {d e : Nat} → ZMat d d → ZMat e e → ZMat d e → Nat → Type where
  | nil {d} (A : ZMat d d) : Walk A A (integral (Mat.id d)) 0
  | edge {d e} {A : ZMat d d} {B : ZMat e e} (R : ZMat d e) (S : ZMat e d)
      (rs : R.mul S = A) (sr : S.mul R = B) : Walk A B R 0
  | back {d e} {A : ZMat d d} {B : ZMat e e} (R : ZMat d e) (S : ZMat e d)
      (rs : R.mul S = A) (sr : S.mul R = B) : Walk B A S 1
  | comp {d e f k l} {A : ZMat d d} {B : ZMat e e} {C : ZMat f f}
      {R : ZMat d e} {S : ZMat e f} (p : Walk A B R k) (q : Walk B C S l) :
      Walk A C (R.mul S) (k+l)

variable {d e f k l n : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}
variable {u : Dim A → Dim B} {F : BlockIso A B}

namespace Walk
variable {X : ZMat d d} {Y : ZMat e e} {Z : ZMat f f} {P : ZMat d e} {Q : ZMat e f}

def value : {d e k : Nat} → {X : ZMat d d} → {Y : ZMat e e} →
    {P : ZMat d e} → Walk X Y P k → Nat → Nat
  | _,_,_,_,_,_,.nil _,_ => 0
  | _,_,_,_,_,_,.edge R S _ _,j => cost R S j
  | _,_,_,_,_,_,.back R S _ _,j => (j - cost R S j) % j
  | _,_,_,_,_,_,.comp p q,j => (p.value j + q.value j) % j

theorem bound (p : Walk X Y P k) (hn : 0 < n) : p.value n < n := by
  cases p with
  | nil => exact hn
  | edge => rw [value]; exact cost_bound _ _ hn
  | back => rw [value]; exact Nat.mod_lt _ hn
  | comp => rw [value]; exact Nat.mod_lt _ hn

theorem intertwines (p : Walk X Y P k) (x : Vec d) : P (X x) = Y (P x) := by
  induction p with
  | nil => rfl
  | edge R S h g => subst_vars; rfl
  | back R S h g => subst_vars; rfl
  | @comp d e f k l A B C R S p q ih jh =>
    change S (R (A x)) = C (S (R x))
    rw [ih,jh]

def row (p : Walk X Y P k) (N : Nat) : List Nat :=
  (List.range N).map (fun i => if i < 2 then 0 else p.value i)

theorem row_spec (p : Walk X Y P k) {N : Nat} (hn : 2 ≤ n) (hN : n < N) :
    Decision.Table.digit (p.row N) n = p.value n := by
  simp [row,Decision.Table.digit,List.getElem?_range hN,Nat.not_lt.mpr hn]

/-- Refining a forward edge across a genuine signed RS triangle
preserves the weighted path value, with exact product and delay. -/
theorem refine_edge (R : ZMat d e) (S : ZMat e f) (W : ZMat f d) (hn : 0 < n) :
    (Walk.edge (R.mul S) W rfl rfl).value n =
      ((Walk.edge R (S.mul W) rfl rfl).comp (Walk.edge S (W.mul R) rfl rfl)).value n :=
  triangle R S W hn

end Walk

private theorem flip_residue {x y n : Nat} (hx : x < n) (hy : y < n)
    (e : (x+y)%n = 0) : (n-x)%n = y := by
  by_cases sm : x + y < n
  · rw [Nat.mod_eq_of_lt sm] at e
    rw [show x=0 by omega,show y=0 by omega,Nat.sub_zero,Nat.mod_self]
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt sm),Nat.mod_eq_of_lt (by omega)] at e
  rw [show n-x=y by omega,Nat.mod_eq_of_lt hy]

theorem slide_cost {R : Mat d e} {S : Mat e d} (h : SE A B R S 1) (hn : 0 < n) :
    cost (integral R) (integral S) n = sg (action (PeriodicAction.slide h)) n := by
  have a : R.thenM S = A := Mat.ext (funext h.rs)
  have b : S.thenM R = B := Mat.ext (funext h.sr)
  subst A; subst B
  exact cost_integral R S hn

theorem traversal (p : Traversal A B u F) :
    ∃ (R : Mat d e) (k : Nat) (w : Walk (integral A) (integral B) (integral R) k),
      Represents u R k ∧ ∀ n, 0 < n → w.value n = sg (action F) n := by
  induction p with
  | nil A =>
    refine ⟨Mat.id _,0,.nil _,fun _ _ => rfl,fun n hn => ?_⟩
    exact (sg_ident A n hn).symm
  | @edge d e A B R S h =>
    refine ⟨R,0,.edge (integral R) (integral S) (congrArg integral (show R.thenM S = A from Mat.ext (funext h.rs)))
      (congrArg integral (show S.thenM R = B from Mat.ext (funext h.sr))),map_rep R h.forward 0,fun _ hn => ?_⟩
    exact slide_cost h hn
  | @back d e A B R S h =>
    refine ⟨S,1,.back (integral R) (integral S) (congrArg integral (show R.thenM S = A from Mat.ext (funext h.rs)))
      (congrArg integral (show S.thenM R = B from Mat.ext (funext h.sr))),map_rep S h.backward 1,fun n hn => ?_⟩
    rw [Walk.value,slide_cost h hn]
    exact flip_residue (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (sg_flip _ n hn)
  | append p q ih jh =>
    obtain ⟨R,k,w,hr,hw⟩ := ih
    obtain ⟨S,l,z,hs,hz⟩ := jh
    refine ⟨R.thenM S,k+l,w.comp z,hr.comp hs,fun n hn => ?_⟩
    rw [Walk.value,hw _ hn,hz _ hn,sg_then _ _ n hn]

theorem necessary (p : Path A B u) :
    ∃ (R : Mat d e) (k : Nat) (w : Walk (integral A) (integral B) (integral R) k),
      Represents u R k ∧ PeriodicMatch (count A) w.value := by
  obtain ⟨G,t⟩ := path_iff_traversal.mp p
  obtain ⟨R,k,w,hr,hw⟩ := traversal t
  exact ⟨R,k,w,hr,action G,commutes G,fun n hn => (hw n (by omega)).symm⟩

/-- An executable test on any individual signed path with the given
source. Only the finite list of orbit counts of A is needed. -/
def passes {R : ZMat d e} (w : Walk (integral A) (integral B) R k) : Bool :=
  let t := table A []
  t.test (w.row t.N)

theorem finite_necessary (p : Path A B u) :
    ∃ (R : Mat d e) (k : Nat) (w : Walk (integral A) (integral B) (integral R) k),
      Represents u R k ∧ passes w = true := by
  obtain ⟨R,k,w,hr,hm⟩ := necessary p
  refine ⟨R,k,w,hr,Decision.Table.test_of_feasible (stored []) ?_
    (Decision.feasible_of_match hm)⟩
  exact fun _ hn hN _ => w.row_spec hn hN

theorem conjugacy_necessary (a : Primitive A) (b : Primitive B)
    (p : Topology.Conjugate A B) :
    ∃ (U : Iso A B) (R : Mat d e) (k : Nat)
        (w : Walk (integral A) (integral B) (integral R) k),
      Represents U.act R k ∧ passes w = true := by
  obtain ⟨U,hu⟩ := strong_iff_path.mp ((Williams.conjugate_iff a b).mp p)
  exact ⟨U,finite_necessary hu⟩

end SFTDimension.Signed
