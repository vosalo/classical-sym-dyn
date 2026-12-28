import SFTDimension.WatchCompare
import SFTDimension.WatchAlign
import SFTDimension.WatchReverse
import SFTDimension.BridgeTail
import SFTDimension.PhaseFinal

namespace SFTDimension.Shear.Watch
open Bridge Signed Signed.Effective BridgeTransport Components
open MultiBridgeImage Bipartite LoopTransfer VertexRelabel BridgeGrowth
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem found (x : Domain A) (h : Ordinary A B) :
    (find (prune A).M (prune B).M).isSome = true := by
  obtain ⟨a,s⟩ := x
  have o : Ordinary (back a (prune A).M) (prune B).M :=
    Ordinary.trans ⟨_,_,_,rename_zero a _⟩ (ordinary_prune.mpr h)
  obtain ⟨b,t⟩ := paired s (prune B).recurrent o
  exact find_iff.mpr ⟨a,b,t⟩

theorem compare_iff (x : Domain A) : compare A B = true ↔ Strong A B := by
  by_cases g : (find (prune A).M (prune B).M).isSome = true
  · exact found_compare g
  · constructor
    · unfold compare
      split
      · intro h; contradiction
      next h => rw [h] at g; simp at g
    · exact fun h => (g (found x (of_strong (n:=1) (by decide) h).ordinary)).elim

theorem marked_iff (x : Domain A) (v : Data A B) :
    marked v = true ↔ ∃ F : BlockIso A B, canonical F = v.iso.act :=
  found_marked (found x ⟨_,_,_,v.h⟩) v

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

def CoveredSide (A : Mat d d) := Domain A ∨ Domain (transpose A)
def mixed (A : Mat d d) (B : Mat e e) :=
  match direct A B with
  | some b => some b
  | none => direct (transpose A) (transpose B)

theorem mixed_spec (A : Mat d d) (B : Mat e e) :
    match mixed A B with
    | none => ¬ CoveredSide A ∧ ¬ CoveredSide B
    | some b => (CoveredSide A ∨ CoveredSide B) ∧ (b = true ↔ Strong A B) := by
  have h := direct_spec A B
  unfold mixed
  cases t : direct A B <;> rw [t] at h
  case some => exact ⟨h.1.imp Or.inl Or.inl,h.2⟩
  dsimp only
  have g := direct_spec (transpose A) (transpose B)
  cases v : direct (transpose A) (transpose B) <;> rw [v] at g
  · exact ⟨fun a => a.elim h.1 g.1,fun a => a.elim h.2 g.2⟩
  · exact ⟨g.1.imp Or.inr Or.inr,g.2.trans reverse_iff⟩

theorem of_shape (s : Shape false A A) : Domain A := by
  let t := (parse d false A A).get ((parse_iff d (Nat.le_refl d)).mpr s)
  have recA := Criterion.recurrent t.c.pos t.c.left
  have g : Formed A := by
    let a : Names d d := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
    have eq : back a A = A := by apply mat_ext; intro i j; rw [read_back]; rfl
    exact ⟨a,by rw [eq]; exact s⟩
  unfold Domain
  rw [prune]
  split
  · exact g
  next v h =>
    have u : ¬ Reach A v v :=
      of_decide_eq_true (List.find?_some (p:=fun i => decide (¬ Reach A i i)) h)
    exact (u (recA v)).elim

theorem irreducible_shape (x : Irreducible A) : Shape false A A := by
  let h := Combine.cyclic x
  let c : Layers A h.period := ⟨h.positive,h.color,h.small,h.advances⟩
  have w : Wait (A.pow h.period) := by
    intro i
    obtain ⟨k,g⟩ := late_loop h i
    refine ⟨k,fun j le => ?_⟩
    rw [CycleFire.pow_mul,Nat.mul_comm]
    exact g j le
  exact .stop c (Nat.le_succ_of_le (layer_bound (fun i => x.2 i i) x.1 c)) w w

theorem over_tail {X : Mat d e} (p : Primitive A)
    (r : Rooted A X B) (s : Shape false B B) : Shape false (upper A X B) (upper A X B) := by
  exact .step p p r r s

theorem over_irreducible {X : Mat d e} (p : Primitive A)
    (r : Rooted A X B) (g : Irreducible B) : Domain (upper A X B) :=
  of_shape (over_tail p r (irreducible_shape g))

end SFTDimension.Shear.Watch
