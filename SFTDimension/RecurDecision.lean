import SFTDimension.RecurMenu
namespace SFTDimension.Shear.Recur
open Bridge Signed Signed.Effective BridgeTransport Components
open MultiBridgeImage Bipartite LoopTransfer VertexRelabel BridgeGrowth
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def compare (A : Mat d d) (B : Mat e e) :=
  (all (prune A).M (prune B).M).any Sheet.run

theorem compare_iff (x : Domain A) : compare A B = true ↔ Strong A B := by
  rw [compare,run_iff (all_cover x (prune B).recurrent)]
  have l := (prune A).chain
  have r := (prune B).chain
  exact ⟨fun h => l.trans (h.trans r.symm),fun h => l.symm.trans (h.trans r)⟩

def marked (v : Data A B) :=
  (all (prune A).M (prune B).M).any (Sheet.check (shrink v))

theorem marked_iff (x : Domain A) (v : Data A B) :
    marked v = true ↔ ∃ F : BlockIso A B, canonical F = v.iso.act := by
  rw [marked,check_iff (all_cover x (prune B).recurrent),realizes_iff_path,
    ←attain_path (V:=v.iso.act) (map_rep v.P v.h.forward v.k) v.h.forward]
  exact rebase (reverse_product (prune A).pair) (prune B).pair.forget v.h.forward

theorem canonical_range (x : Domain A) (u : Iso A B) :
    (∃ F : BlockIso A B, canonical F = u.act) ↔
      ∃ v : Data A B, u.act = v.iso.act ∧ marked v = true := by
  constructor
  · intro h
    obtain ⟨R,S,k,l,a,e⟩ := present u
    refine ⟨⟨R,S,k,l,a⟩,e,(marked_iff x _).mpr ?_⟩
    rw [e] at h; exact h
  · rintro ⟨v,e,h⟩
    rw [e]; exact (marked_iff x v).mp h

variable (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e)
  (R : RawMatrixDecision.Rect d e) (S : RawMatrixDecision.Rect e d) (k l : Nat)

def rawMarked : Option Bool :=
  if guard (matrix P) then
    if h : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l) then some (marked ⟨_,_,k,l,h⟩)
    else none
  else none

theorem rawMarked_spec :
    match rawMarked P Q R S k l with
    | none => ¬ (Domain (matrix P) ∧ SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l))
    | some b => Domain (matrix P) ∧
        ∃ a : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l),
        (b = true ↔ ∃ F : BlockIso (matrix P) (matrix Q), canonical F = a.iso.act) ∧
        (b = true ↔ ∃ N, ∀ i j, N ≤ i → N ≤ j →
          PairedProduct (matrix P) (matrix Q) ((matrix R).thenM ((matrix Q).pow i))
            ((matrix S).thenM ((matrix P).pow j)) (k+l+i+j)) := by
  unfold rawMarked
  by_cases x : guard (matrix P) = true
  · rw [if_pos x]
    have p := guard_iff.mp x
    by_cases u : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l)
    · rw [dif_pos u]
      refine ⟨p,u,marked_iff p _,?_⟩
      rw [marked_iff p,realizes_iff_path]
      exact PairedProduct.eventual u
    · rw [dif_neg u]; exact fun m => u m.2
  · rw [if_neg x]; exact fun m => x (guard_iff.mpr m.1)

def direct (A : Mat d d) (B : Mat e e) : Option Bool :=
  if guard A then some (compare A B) else if guard B then some (compare B A) else none

theorem direct_spec (A : Mat d d) (B : Mat e e) :
    match direct A B with
    | none => ¬ Domain A ∧ ¬ Domain B
    | some b => (Domain A ∨ Domain B) ∧ (b = true ↔ Strong A B) := by
  unfold direct
  by_cases h : guard A = true
  · rw [if_pos h]; exact ⟨.inl (guard_iff.mp h),compare_iff (guard_iff.mp h)⟩
  rw [if_neg h]
  by_cases t : guard B = true
  · rw [if_pos t]
    exact ⟨.inr (guard_iff.mp t),(compare_iff (guard_iff.mp t)).trans ⟨Strong.symm,Strong.symm⟩⟩
  rw [if_neg t]; exact ⟨mt guard_iff.mpr h,mt guard_iff.mpr t⟩

def CoveredSide (A : Mat d d) := Domain A ∨ Domain (Watch.transpose A)
def mixed (A : Mat d d) (B : Mat e e) :=
  match direct A B with
  | some b => some b
  | none => direct (Watch.transpose A) (Watch.transpose B)

theorem mixed_spec (A : Mat d d) (B : Mat e e) :
    match mixed A B with
    | none => ¬ CoveredSide A ∧ ¬ CoveredSide B
    | some b => (CoveredSide A ∨ CoveredSide B) ∧ (b = true ↔ Strong A B) := by
  have h := direct_spec A B
  unfold mixed
  cases t : direct A B <;> rw [t] at h
  case some => exact ⟨h.1.imp Or.inl Or.inl,h.2⟩
  dsimp only
  have g := direct_spec (Watch.transpose A) (Watch.transpose B)
  cases v : direct (Watch.transpose A) (Watch.transpose B) <;> rw [v] at g
  · exact ⟨fun a => a.elim h.1 g.1,fun a => a.elim h.2 g.2⟩
  · exact ⟨g.1.imp Or.inr Or.inr,g.2.trans Watch.reverse_iff⟩

theorem extends_watch (x : Watch.CoveredSide A) : CoveredSide A := x.imp watch watch

theorem irreducible_shape (x : Irreducible A) : Shape A :=
  of_watch_shape (Watch.irreducible_shape x)

theorem over_irreducible (X : Mat d e) (p : Primitive A) (g : Irreducible B) :
    Domain (upper A X B) := of_shape (.step p (irreducible_shape g))

theorem two_sources {f : Nat} {C : Mat f f} (X : Mat d (e+f)) (Y : Mat e f)
    (p : Primitive A) (q : Primitive B) (g : Irreducible C) :
    Domain (upper A X (upper B Y C)) :=
  of_shape (.step p (.step q (irreducible_shape g)))

#print axioms compare_iff
#print axioms canonical_range
#print axioms rawMarked_spec
#print axioms mixed_spec
end SFTDimension.Shear.Recur
