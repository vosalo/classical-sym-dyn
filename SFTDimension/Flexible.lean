import SFTDimension.Outsplit
import SFTDimension.Timing

/-!
## Endpoint recodings in the unmarked decision reduction

Fixed-vertex rectangular moves preserve the number of loops of duration one
at each vertex. To compare the original presentations we allow independent
preparations at the two ends. All moves have explicit local inverses.
The central comparison still requests a rectangle chain.
-/

namespace SFTDimension
namespace Rectangle
open Bipartite
variable {d e D : Nat} {A : Mat d d} {B : Mat e e}

/-- Only specified moves are allowed. There is no constructor accepting
an arbitrary existence proof of topological conjugacy. -/
inductive Move {D : Nat} : {α β : Type} → (α → Edge D) → (β → Edge D) → Prop
  | refl {α} (E : α → Edge D) : Move E E
  | rename {α β} {E : α → Edge D} {F : β → Edge D}
      (f : α → β) (g : β → α) (l : ∀ x, g (f x) = x)
      (r : ∀ y, f (g y) = y) (eq : ∀ x, F (f x) = E x) : Move E F
  | rect {X Y : Counts D} : Chain X Y → Move (lab X) (lab Y)
  | split {α β} {E : α → Edge D} {F : β → Edge D} : Outsplit E F → Move E F
  | time {α} {E F : α → Edge D} : Timing E F → Move E F
  | reverse {α β} {E : α → Edge D} {F : β → Edge D} {m n : Nat} :
      Bounded E m → Bounded F n → Move E F → Move (op E) (op F)
  | back {α β} {E : α → Edge D} {F : β → Edge D} : Move E F → Move F E
  | trans {α β γ} {E : α → Edge D} {F : β → Edge D} {G : γ → Edge D} :
      Move E F → Move F G → Move E G

theorem Move.sound {α β} {E : α → Edge D} {F : β → Edge D}
    (p : Move E F) : Nonempty (TilingIso E F) := by
  induction p with
  | refl E => exact ⟨.ident E⟩
  | rename f g l r eq => exact ⟨.rename f g l r eq⟩
  | rect h => exact h.conj
  | split h => exact ⟨h.iso⟩
  | time h => exact ⟨h.iso⟩
  | reverse a b _ ih =>
    obtain ⟨f⟩ := ih
    exact ⟨f.reverse a b⟩
  | back _ ih =>
    obtain ⟨f⟩ := ih
    exact ⟨f.flip⟩
  | trans _ _ ih jh =>
    obtain ⟨f⟩ := ih
    obtain ⟨g⟩ := jh
    exact ⟨f.thenIso g⟩

theorem Move.pad (A : Mat d d) (u : d ≤ D) : Move (unit A u) (lab (pad A D)) := by
  refine Move.rename (E:=unit A u) (F:=lab (Rectangle.pad A D)) (tag u) untag (fun _ => rfl) ?_ (fun _ => rfl)
  intro z
  apply Letter.ext
  · exact Edge.ext rfl rfl (on_board z).2.2.symm
  · rfl

def Prepared (A : Mat d d) (B : Mat e e) : Prop :=
  ∃ D, ∃ u : d ≤ D, ∃ v : e ≤ D, ∃ X Y : Counts D,
    Move (unit A u) (lab X) ∧ Move (unit B v) (lab Y) ∧ Chain X Y

theorem Prepared.block (w : Prepared A B) : Nonempty (BlockIso A B) := by
  obtain ⟨_,_,_,_,_,src,dst,c⟩ := w
  obtain ⟨f⟩ := (src.trans ((Move.rect c).trans dst.back)).sound
  exact ⟨toBlock f⟩

theorem Prepared.old (u : d ≤ D) (v : e ≤ D) (c : Chain (pad A D) (pad B D)) :
    Prepared A B :=
  ⟨D,u,v,_,_,Move.pad A u,Move.pad B v,c⟩

end Rectangle

namespace PreparedDecision
open Decision Relative FiniteImage Bipartite Unmarked
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- The output of successful comparison uses the prepared presentations. -/
structure Comparison (A : Mat d d) (B : Mat e e) (a c : Nat → Nat) where
  T : Tower
  m : Nat
  k : Nat
  gap : 2*m+2 < k
  delta : T.B k
  isolated : Plan a m → T.B k
  signed : T.Reads m delta c
  auxiliary : ∀ p, T.Reads m (isolated p) (Periodic.sg p.action)
  graph : ∀ p, T.down m k (by have := gap; omega) delta =
      T.down m k (by have := gap; omega) (isolated p) →
      Rectangle.Prepared A B


theorem Comparison.conjugate {a c : Nat → Nat} (C : Comparison A B a c) (feas : Feasible a c) :
    Topology.Conjugate A B := by
  obtain ⟨r,h⟩ := C.T.onto C.k C.delta
  let p := selected a c C.m C.m
  have pass : check a c C.m = true := (feasible_iff_all_checks _ _).mp feas _
  have eq : C.T.down C.m C.k (by have := C.gap; omega) C.delta =
      C.T.down C.m C.k (by have := C.gap; omega) (C.isolated p) := by
    apply C.T.compare _ C.signed (C.auxiliary p)
    intro i hi hu
    have hc : c i < i := by
      rw [C.signed r h i hi hu]
      exact r.lt _ (by omega)
    symm
    apply Eq.trans (b := Periodic.sg (Periodic.build a c (signs a c C.m)) i)
    · apply sg_congr (by omega)
      intro j hj hj'
      unfold Plan.action
      rw [if_pos ⟨hj,by omega⟩]
      rfl
    · exact Periodic.build_sg _ _ _ (signs_allowed _ _ _) hi hc
        ((check_spec _ _ _).mp pass i hi hu)
  exact Topology.block_iff.mp (C.graph p eq).block

variable {χ : Iso A B → Nat → Nat} {cs : List Coset}

/-- Conditional correctness for a finite input list. The arithmetic list,
the necessity theorem and the positive construction are still required. -/
theorem correct (ha : Primitive A) (hb : Primitive B)
    (arith : Arithmetic χ cs) (nec : Necessity (OrbitCount.count A) χ)
    (build : ∀ U, Feasible (OrbitCount.count A) (χ U) →
      Nonempty (Comparison A B (OrbitCount.count A) (χ U))) :
    test A B cs = true ↔ Topology.Conjugate A B := by
  refine ⟨fun yes => ?_,necessary ha hb arith nec⟩
  by_cases sm : tiny A = true
  · rw [test,if_pos sm] at yes
    exact Topology.of_strong ((single hb sm).mp yes)
  obtain ⟨U,feas⟩ := (arithmetic_iff ha sm arith).mp yes
  obtain ⟨C⟩ := build U feas
  exact C.conjugate feas

end PreparedDecision
end SFTDimension
