import SFTDimension.ShearParse

/-! Marked comparison after independently chosen changes of vertex names. -/
namespace SFTDimension.Shear
open Bridge Bipartite LoopTransfer VertexRelabel Signed Signed.Effective BridgeTransport
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e f g : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f} {D : Mat g g}

theorem rebase {P : Mat f d} {Q : Mat e g} {R : Mat d e}
    (p : Product C A P) (q : Product B D Q) (w : ∀ x, R (A x) = B (R x)) :
    Attains C D (integral ((P.thenM R).thenM Q)) ↔ Attains A B (integral R) := by
  constructor
  · intro h
    apply Attains.cancel_left p w
    apply Attains.cancel_right q _ h
    intro x
    have e := (Attains.of_product p).1 x
    change P (C x) = A (P x) at e
    change R (P (C x)) = B (R (P x))
    rw [e,w]
  · intro h
    exact ((Attains.of_product p).comp h).comp (Attains.of_product q)

def Form.inward (a : Form A) := duplication a.q
def Form.outward (a : Form A) := A.thenM (duplication (flipped a.q))

theorem Form.se (a : Form A) : SE a.s.mat A a.inward a.outward 1 := by
  apply elementary_of_factors
  · exact a.eq.symm
  · change A.thenM ((duplication (flipped a.q)).thenM (duplication (flipped (flipped a.q)))) = _
    rw [cancelNames]; rfl

def compareData (a : Form A) (b : Form B) (v : Data A B) : Data a.s.mat b.s.mat :=
  ⟨_,_,1+(v.k+v.l),1,compose_se (compose_se a.se v.h) b.se.flip⟩

def assess (a : Form A) (b : Form B) (v : Data A B) : Bool :=
  (a.s.compare b.s a.h b.h).test (compareData a b v)

theorem Outcome.attains_iff (o : Outcome A B) (v : Data A B) :
    o.test v = true ↔ Attains A B (integral v.P) := by
  cases o with
  | inl s => exact s.correct _ (s.forced v)
  | inr h => exact (h.down v).elim

theorem assess_iff (a : Form A) (b : Form B) (v : Data A B) :
    assess a b v = true ↔ ∃ F : BlockIso A B, canonical F = v.iso.act := by
  rw [assess,Outcome.attains_iff,realizes_iff_path,←attain_path (V:=v.iso.act) (map_rep v.P v.h.forward v.k) v.h.forward]
  exact rebase (.edge a.se) (.edge b.se.flip) v.h.forward

variable (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e)
  (R : RawMatrixDecision.Rect d e) (S : RawMatrixDecision.Rect e d) (k l : Nat)

def rawMarked : Option Bool :=
  match arrange (matrix P), arrange (matrix Q) with
  | some a, some b =>
    if h : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l) then some (assess a b ⟨_,_,k,l,h⟩)
    else none
  | _, _ => none

theorem rawMarked_spec :
    match rawMarked P Q R S k l with
    | none => ¬ (Ordered (matrix P) ∧ Ordered (matrix Q) ∧
        SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l))
    | some b => Ordered (matrix P) ∧ Ordered (matrix Q) ∧
        ∃ a : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l),
        (b = true ↔ ∃ F : BlockIso (matrix P) (matrix Q), canonical F = a.iso.act) ∧
        (b = true ↔ ∃ N, ∀ i j, N ≤ i → N ≤ j →
          PairedProduct (matrix P) (matrix Q) ((matrix R).thenM ((matrix Q).pow i))
            ((matrix S).thenM ((matrix P).pow j)) (k+l+i+j)) := by
  unfold rawMarked
  cases a : arrange (matrix P) with
  | none => exact fun m => Bool.noConfusion (show false = true by
      have := (arrange_iff _).mpr m.1; rw [a] at this; exact this)
  | some x =>
    cases b : arrange (matrix Q) with
    | none => exact fun m => Bool.noConfusion (show false = true by
        have := (arrange_iff _).mpr m.2.1; rw [b] at this; exact this)
    | some y =>
      dsimp only
      by_cases u : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l)
      · rw [dif_pos u]
        refine ⟨x.perm,y.perm,u,assess_iff _ _ _,?_⟩
        rw [assess_iff,realizes_iff_path]
        exact PairedProduct.eventual u
      · rw [dif_neg u]; exact fun m => u m.2.2

#print axioms rawMarked
#print axioms rawMarked_spec
end SFTDimension.Shear
