import SFTDimension.RecurBase
import SFTDimension.RecurDiagonal
import SFTDimension.RecurSource

/-! Marked realization on arbitrary finite presentations. -/
namespace SFTDimension.Shear.Recur
open Bridge Signed Signed.Effective BridgeGrowth Components
open MultiBridgeImage BridgeTransport BridgeEnds Bipartite VertexRelabel LoopTransfer
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem can_split (pos : 0 < d) (x : ∀ i, Reach A i i)
    (y : ∀ j, Reach B j j) (v : Data A B) : (select v).isSome = true := by
  obtain ⟨m,n,r,f,a,b,P,X,H,Q,Y,G,w,l,t,p,_,u,z,c,s⟩ :=
    split_both (split_irr pos x) y v
  rw [u] at c
  rw [z] at s
  exact select_some ⟨m,n,r,f,a,b,P,X,H,Q,Y,G,l,t,p,c,s⟩

theorem rec_back {m} (a : Names m d) (x : ∀ i, Reach A i i) :
    ∀ i, Reach (back a A) i i := by
  intro i
  obtain ⟨n,hn,w⟩ := (x (a.sigma i)).pow
  apply positive_power_reach hn
  rw [pow_back,read_back]; exact w

def dec : (k : Nat) → ∀ {d e} {A : Mat d d} {B : Mat e e}, d ≤ k →
    (∀ i, Reach A i i) → (∀ j, Reach B j j) → (v : Data A B) →
    Decidable (Attains A B (integral v.P))
  | _, 0, _, _, _, _, _, y, v => isTrue (empty_attains y v)
  | 0, _+1, _, _, _, le, _, _, _ => by omega
  | k+1, d+1, _, _, _, le, x, y, v => by
    let s := (select v).get (can_split (Nat.succ_pos d) x y v)
    have l := rec_back s.a x
    have r := rec_back s.b y
    rw [s.left] at l
    rw [s.right] at r
    have lt : s.n ≤ k := by
      have := names_le s.a
      have := s.p.1
      omega
    letI := irrDec s.p s.srcData
    letI := dec k lt (tail_recurrent l) (tail_recurrent r) s.dstData
    exact decidable_of_iff _ (s.attains_iff.trans (diagonal_iff s.p r s.upper_se)).symm

namespace Total
def marked (v : Data A B) : Bool :=
  @decide _ (dec _ (Nat.le_refl _) (prune A).recurrent (prune B).recurrent (shrink v))

theorem marked_iff (v : Data A B) :
    marked v = true ↔ ∃ F : BlockIso A B, canonical F = v.iso.act := by
  letI := dec _ (Nat.le_refl _) (prune A).recurrent (prune B).recurrent (shrink v)
  rw [marked,decide_eq_true_iff,realizes_iff_path,
    ←attain_path (V:=v.iso.act) (map_rep v.P v.h.forward v.k) v.h.forward]
  exact rebase (reverse_product (prune A).pair) (prune B).pair.forget v.h.forward

theorem canonical_range (u : Iso A B) :
    (∃ F : BlockIso A B, canonical F = u.act) ↔
      ∃ v : Data A B, u.act = v.iso.act ∧ marked v = true := by
  constructor
  · intro h
    obtain ⟨R,S,k,l,a,e⟩ := present u
    refine ⟨⟨R,S,k,l,a⟩,e,(marked_iff _).mpr ?_⟩
    rw [e] at h; exact h
  · rintro ⟨v,e,h⟩
    rw [e]; exact (marked_iff v).mp h

variable (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e)
  (R : RawMatrixDecision.Rect d e) (S : RawMatrixDecision.Rect e d) (k l : Nat)

def rawMarked : Option Bool :=
  if h : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l) then some (marked ⟨_,_,k,l,h⟩)
  else none

theorem rawMarked_spec :
    match rawMarked P Q R S k l with
    | none => ¬ SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l)
    | some b =>
        ∃ a : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l),
        (b = true ↔ ∃ F : BlockIso (matrix P) (matrix Q), canonical F = a.iso.act) ∧
        (b = true ↔ ∃ N, ∀ i j, N ≤ i → N ≤ j →
          PairedProduct (matrix P) (matrix Q) ((matrix R).thenM ((matrix Q).pow i))
            ((matrix S).thenM ((matrix P).pow j)) (k+l+i+j)) := by
  unfold rawMarked
  by_cases u : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l)
  · rw [dif_pos u]
    refine ⟨u,marked_iff _,?_⟩
    rw [marked_iff,realizes_iff_path]
    exact PairedProduct.eventual u
  · rw [dif_neg u]; exact u

#print axioms rawMarked_spec
#print axioms canonical_range
end Total
end SFTDimension.Shear.Recur
