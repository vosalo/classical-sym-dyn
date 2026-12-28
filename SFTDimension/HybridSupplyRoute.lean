import SFTDimension.ShiftedPositiveRoute
import SFTDimension.SeedScaledFieldLegality

/-! Concatenate low absolutely buffered and high seed-relatively buffered
signed routes before preparing either. The joining signed table need not
itself be positive, nor even satisfy the low absolute buffer. -/
namespace SFTDimension.Rectangle.Positive
open SFTDimension.Supply Retiming
variable {d : Nat} {s : Fin d} {F : Family} {e : Fin d → Nat} {X Y Z : Counts d}

/-- The terminal table is left unchecked until the next part of the route. -/
inductive MixedPrefix (F : Family) (s : Fin d) (e : Fin d → Nat) : Counts d → Counts d → Prop
  | done {X} : MixedPrefix F s e X X
  | step {X Y Z} (buf : Buffered F s e X ∨ RelativeBuffered F s e X)
      (move : Step s X Y) (tail : MixedPrefix F s e Y Z) : MixedPrefix F s e X Z

theorem MixedPrefix.poly (h : MixedPrefix F s e X Y) (f : Poly X) : Poly Y := by
  induction h with
  | done => exact f
  | step _ move _ ih => exact ih (move.poly f)

/-- A terminal eventual preparation can be extended backward along an
arbitrary finite mixed prefix using exactly the same supply program. -/
theorem MixedPrefix.transport (h : MixedPrefix F s e X Y) (f : Poly X)
    (finish : ∃ n : Nat, ∀ q ≥ n, Good (F.prepared s e q Y) ∧
      Chain (F.prepared s e q Y) (F.prepared s e q Z)) :
    ∃ n : Nat, ∀ q ≥ n, Good (F.prepared s e q X) ∧
      Chain (F.prepared s e q X) (F.prepared s e q Z) := by
  induction h with
  | done => exact finish
  | @step U V W buf move _ ih =>
    have hb : ∃ n : Nat, ∀ q ≥ n, Good (F.prepared s e q U) := by
      cases buf with
      | inl a => exact a.absorb f
      | inr a => exact a.absorb f
    obtain ⟨n,u⟩ := hb
    obtain ⟨m,v⟩ := ih (move.poly f) finish
    refine ⟨n+m, fun q hq => ?_⟩
    have a := u q (by omega)
    obtain ⟨b,c⟩ := v q (by omega)
    exact ⟨a,(move.transport f a b).trans c⟩

/-- A low mixed prefix followed by a relative route yields a time-one
chain, with readiness needed only at its two true endpoints. -/
theorem MixedPrefix.relative_chain (h : MixedPrefix F s e X Y)
    (k : RelativeRoute F s e Y Z) (f : FiniteTable X)
    (a : F.Ready s e X) (b : F.Ready s e Z) : Chain X Z := by
  have p := poly_of_good a.good f
  obtain ⟨n,u⟩ := h.transport p (k.transport (h.poly p))
  exact (Chain.step (F.legal s e n a)).trans
    ((u n (Nat.le_refl _)).2.trans (.back (.step (F.legal s e n b))))

#print axioms MixedPrefix.relative_chain
end SFTDimension.Rectangle.Positive

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open Rectangle Rectangle.Positive
variable {d h : Nat} {s : Fin d} {A B : M Int d} {l : List (M Int d)}
    {F : Supply.Family} {e : Fin d→Nat}

theorem MatrixRoute.mixedPrefix (p : MatrixRoute s h A B l) (hh : 0<h)
    (id : ∀ i j,A i j 0=I i j 0)
    (buffer : ∀ X∈l, Buffered F s e (read_presentation X) ∨
      RelativeBuffered F s e (read_presentation X)) :
    MixedPrefix F s e (read_presentation A) (read_presentation B) := by
  induction p with
  | nil => exact .done
  | cons m _ ih =>
    exact .step (buffer _ List.mem_cons_self) (m.to_graph hh id)
      (ih (fun i j=>(m.early i j 0 hh).symm.trans (id i j))
        (fun X h=>buffer X (List.mem_cons_of_mem _ h)))

#print axioms MatrixRoute.mixedPrefix
end SFTDimension.HubChart

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open Rectangle Rectangle.Positive RankFreeCapNorm RankFreeDiscountNorm
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h C : Nat}

/-- The high route is measured from the real target, not its signed
starting table. One common stopping time serves both halves. -/
theorem MatrixRoute.low_high_conjugate (J : Layout d) {R Q : Counts d}
    {A : M Int d} {l t : List (M Int d)} {i j a b : Nat}
    {Pmat : Mat i i} {Nmat : Mat j j} {u : i≤d} {v : j≤d}
    (src : Move (Rectangle.unit Pmat u) (lab (J.old R)))
    (dst : Move (Rectangle.unit Nmat v) (lab (J.old Q)))
    (low : MatrixRoute J.s a (sub I (adjacency (J.table R))) A l)
    (high : MatrixRoute J.s b A (sub I (adjacency (J.table Q))) t)
    (ha : 0<a) (hb : 0<b) (r : J.Reserves R) (q : J.Reserves Q)
    (lowClose : ∀ Z∈l, J.Close R (read_presentation Z))
    (w : Fin d→Nat) (offset : ∀i,J.seed i≤w i+C)
    (localBound : ∀j,J.F.threshold 1 0 (J.duration j)<h)
    (late : ∀ Z∈t,SourceDelayed w (h+C) (sub Z (sub I (adjacency (J.table Q)))))
    (cap : ∀ Z∈t,Discount (supplyFieldWeight (K:=K) J) ((supplyFieldWeight (K:=K) J)^C) w
      (transM (castMatrix (K:=K) (sub Z (sub I (adjacency (J.table Q))))))) :
    Topology.Conjugate Pmat Nmat := by
  have same {A B : M Int d} {a : Nat} {l : List (M Int d)} (p : MatrixRoute J.s a A B l) :
      ∀ Z∈l,SupplierRow J.s A Z := by
    induction p with
    | nil => simp
    | cons m _ ih =>
      intro Z hz
      rcases List.mem_cons.mp hz with rfl|u
      · rfl
      · exact m.same.trans (ih _ u)
  have lowPrefix := low.mixedPrefix ha (identity_zero (J.table R)) (fun Z hz=>Or.inl
    (r.buffered (lowClose Z hz) (fun j hj=>by
      rw [←read_table (J.table R)]
      unfold read_presentation
      rw [hj,same low Z hz])))
  have idA : ∀ i j,A i j 0=I i j 0 := by
    intro i j
    have e : ∀ {A B : M Int d} {l : List (M Int d)}, MatrixRoute J.s a A B l →
        A i j 0=B i j 0 := by
      intro X Y l p
      induction p with
      | nil => rfl
      | cons m _ ih => exact (m.early i j 0 ha).trans ih
    exact (e low).symm.trans (identity_zero (J.table R) i j)
  have highRoute := high.relative hb idA
    (by rw [read_table]; exact relative_self q.ready q.table_finite)
    (fun Z hz=>relative_of_scaled_field_cap J q (high.same.symm.trans (same high Z hz))
      (sourceDelay_seed_of_offset J w offset _ (late Z hz)) localBound
      (discount_field_seed_of_offset J w offset (cap Z hz)))
  rw [read_table] at lowPrefix highRoute
  have p := lowPrefix.relative_chain highRoute r.table_finite r.ready q.ready
  have g := r.move.trans ((Move.rect p).trans q.move.back)
  obtain ⟨f⟩ := (src.trans (g.trans dst.back)).sound
  exact Topology.block_iff.mp ⟨toBlock f⟩

#print axioms MatrixRoute.low_high_conjugate
end SFTDimension.HubChart
