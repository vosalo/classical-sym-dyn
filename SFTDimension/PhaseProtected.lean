import SFTDimension.UnitPhase
import SFTDimension.ProtectedSupply
import SFTDimension.Topology
import SFTDimension.AllSFT

/-! Transport the supplied weighted codes to finite adjacency matrices.
The periodic point is fixed pointwise at unit time, with its names and
phase; no appeal to equality of period counts is used. -/
namespace SFTDimension.UnitPhase
open Rectangle Rectangle.Positive Supply
open Rectangle.Retiming (FiniteTable)
noncomputable section
open Classical
variable {d : Nat} {A B : Counts d}

theorem finite_bound (h : Poly A) : ∃ L : Nat, ∀ e, L < e.extra → A e=0 := by
  obtain ⟨L,hL⟩ := h
  exact ⟨L,fun e he => hL e (by omega)⟩

theorem starts_injective {α : Type} {E : α → Edge d} :
    Function.Injective (starts (E:=E)) := by
  intro x y he
  calc
    x = fromStarts (starts_tiled x) := (from_starts x).symm
    _ = fromStarts (starts_tiled y) := by
      generalize starts_tiled x = h₁
      generalize starts_tiled y = h₂
      revert h₁ h₂
      rw [he]
      intro h₁ h₂
      rfl
    _ = y := from_starts y

theorem Names.starts_injective {α : Type} {E : α → Edge d} (N : Names E) :
    Function.Injective (starts ∘ N.toSeq) := by
  intro x y he
  exact (N.point_seq x).symm.trans ((congrArg N.toPoint (UnitPhase.starts_injective he)).trans (N.point_seq y))

theorem starts_periodic (N : Names (@Letter.edge d A)) (x : Point N.graph)
    (p : Nat) (h : x.shift p = x) : PeriodicStarts p (starts (N.toSeq x)) := by
  intro i a
  have he := congrArg (fun z : Point N.graph => z.word i) h
  change x.word ((p:Int)+i)=x.word i at he
  unfold starts Names.toSeq
  dsimp only
  rw [Int.add_comm i,he]

/-- On the explicit finite phase incidence graph, the lifted map
fixes exactly the points whose named starts it fixes. -/
theorem liftBlock_fixed_iff (N : Names (@Letter.edge d A)) (f : Conj A A)
    (x : Point N.graph) :
    liftBlock N N f x=x ↔ f.act (starts (N.toSeq x)) = starts (N.toSeq x) := by
  have eq : starts (N.toSeq (liftBlock N N f x)) = f.act (starts (N.toSeq x)) := by
    change starts (N.toSeq (N.toPoint (lift f (N.toSeq x)))) = _
    rw [N.seq_point,lift_starts]
  constructor
  · intro h
    rw [←eq,h]
  · intro h
    exact N.starts_injective (eq.trans h)

/-- The finite weighted graph's actual supplied code is a conjugacy
between two explicitly constructed ordinary edge shifts. -/
def tableIso (L K : Nat) (a : ∀ e, L<e.extra → A e=0) (b : ∀ e, K<e.extra → B e=0)
    (f : Conj A B) : BlockIso (finiteNames A L a).graph (finiteNames B K b).graph :=
  blockIso _ _ f L K (letter_bound a) (letter_bound b)

theorem table_strong (L K : Nat) (a : ∀ e, L<e.extra → A e=0) (b : ∀ e, K<e.extra → B e=0)
    (f : Conj A B) : Strong (finiteNames A L a).graph (finiteNames B K b).graph :=
  AllSFT.block_iff.mp ⟨tableIso L K a b f⟩

/-- A buffered long loop produces a specific block automorphism of a
finite adjacency matrix fixing every point of period at most w. The
dimension action still has to be identified. -/
theorem route_fixed {w : Nat} {F : Family} {s : Fin d} {e : Fin d → Nat}
    (h : LongRoute F w s e A A) (f : FiniteTable A) (ready : F.Ready s e A)
    (L : Nat) (bound : ∀ j, L < j.extra → A j=0) :
    ∃ (q : Nat) (prep : Conj A (F.prepared s e q A))
      (U : List (Edge d)) (g : Conj (F.prepared s e q A) (F.prepared s e q A))
      (final : Conj A A),
      U.Perm (F.program s e q (List.finRange d)) ∧ ExpansionCode U prep ∧
      h.Code q g ∧ Protects w g ∧ final = (prep.thenIso g).thenIso prep.flip ∧
      ∀ p : Nat, 0<p → p≤w → ∀ x : Point (finiteNames A L bound).graph,
        x.shift p=x → (tableIso L L bound bound final).act x=x := by
  obtain ⟨q,prep,U,g,final,perm,cp,cg,hg,eq,fix,_⟩ := h.periodic_loop_code f ready
  refine ⟨q,prep,U,g,final,perm,cp,cg,hg,eq,?_⟩
  intro p pos le x hp
  apply (liftBlock_fixed_iff _ _ _).mpr
  exact fix p _ (starts_tiled _) (starts_periodic _ x p hp) pos le

end
end SFTDimension.UnitPhase
