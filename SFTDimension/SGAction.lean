import SFTDimension.SGComposition
import SFTDimension.PeriodicAction

/-!
Sign–gyration for actual block isomorphisms, with the orbit bases fixed by
OrbitCount at each endpoint. The middle basis is the same on both legs.
Transport changes only the type of the orbit labels, retaining the numerical
coordinates of every point. No hypothesis about dimension maps is needed.
-/

namespace SFTDimension.PeriodicAction
open OrbitCount Periodic

variable {a b : Nat → Nat} {d e r : Nat} {A : Mat d d} {B : Mat e e} {C : Mat r r}

theorem reindex_trans {k l m n : Nat} (h : k = l) (g : l = m) (x : Points k n) :
    reindex g (reindex h x) = reindex (h.trans g) x := by
  cases h
  cases g
  rfl

/-- View the second leg over the orbit counts of the original source. -/
def pullSystem (h : a = b) (p : System b) : System a := h.symm ▸ p

theorem pullSystem_act (h : a = b) (p : System b) (n : Nat) (x : Points (a n) n) :
    (pullSystem h p n).act x =
      reindex (congrFun h n).symm ((p n).act (reindex (congrFun h n) x)) := by
  cases h
  rfl

theorem pullSystem_commutes (h : a = b) (p : System b) (hp : ∀ i, Commutes (p i)) :
    ∀ i, Commutes (pullSystem h p i) := by
  cases h
  exact hp

theorem pullSystem_sg (h : a = b) (p : System b) (n : Nat) :
    sg (pullSystem h p) n = sg p n := by
  cases h
  rfl

private theorem perm_ext {α : Type} {p q : Perm α}
    (h : ∀ x, p.act x = q.act x) : p = q := by
  have e := funext h
  have u : p.undo = q.undo := by
    funext x
    calc
      p.undo x = p.undo (p.act (q.undo x)) := by rw [e, q.right]
      _ = q.undo x := p.left _
  cases p
  cases q
  simp only at e u
  cases e
  cases u
  rfl

/-- Radii and other presentation data do not affect the periodic action. -/
theorem action_ext (F G : BlockIso A B) (h : ∀ x, F.act x = G.act x) :
    action F = action G := by
  funext n
  apply perm_ext
  intro x
  have eq : image F n x = image G n x := by
    apply decode_injective B n
    apply Subtype.ext
    rw [decode_image, decode_image, h]
  change reindex _ (image F n x) = reindex _ (image G n x)
  rw [eq]

theorem action_then (F : BlockIso A B) (G : BlockIso B C) :
    action (F.thenIso G) = fun n =>
      composePerm (action F n) (pullSystem (funext (count_eq F)) (action G) n) := by
  funext n
  apply perm_ext
  intro x
  change reindex _ (image (F.thenIso G) n x) =
    (pullSystem (funext (count_eq F)) (action G) n).act ((action F n).act x)
  rw [image_then, pullSystem_act]
  have middle : reindex (count_eq F n) ((action F n).act x) = image F n x :=
    reindex_back (count_eq F n).symm _
  rw [middle]
  change reindex _ (image G n (image F n x)) =
    reindex _ (reindex (count_eq G n).symm (image G n (image F n x)))
  rw [reindex_trans]

/-- Additivity for different source, intermediate and target shifts. -/
theorem sg_then (F : BlockIso A B) (G : BlockIso B C) (n : Nat) (hn : 0 < n) :
    sg (action (F.thenIso G)) n = (sg (action F) n + sg (action G) n) % n := by
  rw [action_then, sg_comp _ _ (commutes F)
    (pullSystem_commutes _ _ (commutes G)) n hn, pullSystem_sg]

/-- An idempotent additive residue is zero. -/
private theorem residue_zero {n x : Nat} (hx : x < n) (e : x = (x + x) % n) :
    x = 0 := by
  by_cases h : x + x < n
  · rw [Nat.mod_eq_of_lt h] at e
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt (by omega)] at e
    omega

theorem sg_ident (A : Mat d d) (n : Nat) (hn : 0 < n) :
    sg (action (.ident A)) n = 0 := by
  have e := sg_then (.ident A) (.ident A) n hn
  rw [action_ext _ (.ident A) (fun _ => rfl)] at e
  exact residue_zero (Nat.mod_lt _ hn) e

theorem sg_flip (F : BlockIso A B) (n : Nat) (hn : 0 < n) :
    (sg (action F) n + sg (action F.flip) n) % n = 0 := by
  rw [← sg_then F F.flip n hn, action_ext _ (.ident A) F.left, sg_ident A n hn]

end SFTDimension.PeriodicAction
