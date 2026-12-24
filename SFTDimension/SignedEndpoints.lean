import SFTDimension.SignedTrace
import SFTDimension.RetimingEndpoint

/-!
The orbit labels from the two raw preparations need not agree. Conjugate
the proposed periodic action into the two charts, perform the source
recutting and then return to the original orbit coordinates. The induced
label comparison has the given signed costs at every short period. No
extension across the two middle graphs is assumed in this calculation.
-/

namespace SFTDimension.Signed
open Periodic PeriodicAction OrbitCount Rectangle Rectangle.Retiming
open Rectangle.Retiming.Supply


variable {r : Nat → Nat}

def changeBasis (a b p : System r) : System r :=
  fun i => composePerm (composePerm (a i) (p i)) (reverse (b i))

def original (a b q : System r) : System r :=
  fun i => composePerm (composePerm (reverse (a i)) (q i)) (b i)

theorem change_commutes {a b p : System r}
    (u : ∀ i, Commutes (a i)) (v : ∀ i, Commutes (b i)) (w : ∀ i, Commutes (p i)) :
    ∀ i, Commutes (changeBasis a b p i) :=
  fun i => composePerm_commutes _ _ (composePerm_commutes _ _ (u i) (w i))
    (reverse_commutes _ (v i))

theorem double_change (a b p : System r) :
    original a b (changeBasis a b p) = p := by
  funext i
  have act : (original a b (changeBasis a b p) i).act = (p i).act := by
    funext x
    simp [original,changeBasis,composePerm,reverse,(a i).right,(b i).right]
  have undo : (original a b (changeBasis a b p) i).undo = (p i).undo := by
    funext x
    simp [original,changeBasis,composePerm,reverse,(a i).right,(b i).right]
  have ext' (x y : Perm (Points (r i) i)) (ac : x.act = y.act) (un : x.undo = y.undo) :
      x = y := by
    cases x; cases y; simp only at ac un; subst_vars; rfl
  exact ext' _ _ act undo

theorem restore_sg {a b p : System r}
    (u : ∀ i, Commutes (a i)) (v : ∀ i, Commutes (b i)) (w : ∀ i, Commutes (p i))
    {l : Nat → Nat} {m i : Nat} (s : Rectangle.Retiming.Signed.Supply r l m)
    (hi : 0 < i) (hm : i ≤ m) :
    sg (original a b (Rectangle.Retiming.Signed.completed l (changeBasis a b p))) i = sg p i := by
  let q := changeBasis a b p
  have hq := change_commutes u v w
  have norm (z : System r) (hz : ∀ t, Commutes (z t)) :
      sg (original a b z) i =
        ((sg (fun t => reverse (a t)) i + sg z i) % i + sg b i) % i := by
    have hu := fun t => reverse_commutes _ (u t)
    unfold original
    rw [sg_comp _ b (fun t => composePerm_commutes _ _ (hu t) (hz t)) v _ hi,
      sg_comp _ z hu hz _ hi]
  rw [norm (Rectangle.Retiming.Signed.completed l q) (fun t => Rectangle.Retiming.Signed.full_commutes _ _ (hq t)),
    Rectangle.Retiming.Signed.sg_eq s q hi hm, ← norm q hq]
  exact congrArg (fun z => sg z i) (double_change a b p)

variable {d e f E m n : Nat} {A : Mat d d} {B : Mat e e} {u : d ≤ f} {v : e ≤ f}
  {X Y : Counts f} {o : Fin f} {D : Fin f → Nat}

/-- The final labels on both sides are compared by matching equal slots.
This only specifies the short periodic part of the future middle map. -/
def chartAction (t : Representative A B) (a : System (count A)) (b : System (count B))
    (D : Fin f → Nat) (q : System (count A)) :=
  original a (pullSystem (same_counts t.iso) b)
    (Rectangle.Retiming.Signed.completed (Basis.count D) q)

theorem endpoints (t : Representative A B) (h : Feasible (count A) t.path.value)
    (I : Input A u X o D E m n) (J : Input B v Y o D E m n)
    (a : I.Chart) (b : J.Chart) :
    ∃ (q : System (count A)) (P Q : Counts f) (g : Conj X P) (j : Conj Y Q),
      Input.Pair I J a b q P Q g j ∧
      (∀ i, Commutes (q i)) ∧
      ∀ i, 2 ≤ i → i ≤ m → sg (chartAction t a.π b.π D q) i = t.path.value i := by
  obtain ⟨p,hp,costs⟩ :=
    (periodicMatch_iff _ _ (fun i (_hi : 2 ≤ i) => t.path.bound (by omega))).mpr h
  let β := pullSystem (same_counts t.iso) b.π
  have hb : ∀ i, Commutes (β i) := pullSystem_commutes _ _ b.commute
  have hq := change_commutes a.commute hb hp
  obtain ⟨P,Q,g,j,pair⟩ := I.pair J a b _ hq
  refine ⟨_,P,Q,g,j,pair,hq,fun i hi hm => ?_⟩
  exact (restore_sg a.commute hb hp I.enough (by omega) hm).trans (costs i hi)

