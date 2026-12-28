import SFTDimension.ShiftedPhysicalLegality
import SFTDimension.SeedScaledChart

/-! A bounded offset between physical seed lengths and analytic weights
costs only a constant extra delay and constant discount factor. In
particular, zero-weight hubs and protected marks need not have seed 0. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open Rectangle Rectangle.Positive RankFreeCapNorm RankFreeDiscountNorm
open IntegralRounding (power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {d h C : Nat}

theorem sourceDelay_seed_of_offset (J : Layout d) (w : Fin d→Nat)
    (offset : ∀ i,J.seed i≤w i+C) (E : M Int d)
    (late : SourceDelayed w (h+C) E) : SourceDelayed J.seed h E := by
  intro i j n hn
  exact late i j n (by have := offset j; dsimp only at hn ⊢; omega)

theorem discount_seed_of_offset (J : Layout d) (w : Fin d→Nat)
    (offset : ∀i,J.seed i≤w i+C) {E : M Rat d}
    (cap : Discount (supplyWeight J) ((supplyWeight J)^C) w E) :
    EntryCaps (supplyWeight J) (fun i=>(supplyWeight J)^(J.seed i)) E := by
  let r := supplyWeight J
  have rp : 0≤r := Rat.le_of_lt (supplyWeight_pos J)
  have r1 : r≤1 := Rat.le_of_lt (supplyWeight_lt J)
  refine ⟨fun i=>power_nonneg rp _,?_⟩
  intro n i j
  have t := cap n i j
  change mass r (E i j) n≤r^C*r^(w j) at t
  rw [←pow_add,Nat.add_comm C] at t
  exact Rat.le_trans t (AnalyticSpareBounds.pow_antitone rp r1 (offset j))

/-- The signed path is still compared at time one. The delay of the
path itself is independent of the analytic offset. -/
theorem MatrixRoute.offset_shifted_chain (J : Layout d) {R Q : Counts d}
    {l : List (M Int d)} {a : Nat}
    (route : MatrixRoute J.s a (sub I (adjacency (J.table R)))
        (sub I (adjacency (J.table Q))) l)
    (ha : 0<a) (r : J.Reserves R) (q : J.Reserves Q)
    (w : Fin d→Nat) (offset : ∀ i,J.seed i≤w i+C)
    (localBound : ∀j,J.F.threshold 1 0 (J.duration j)<h)
    (late : ∀ Z∈l,SourceDelayed w (h+C) (sub Z (sub I (adjacency (J.table R)))))
    (cap : ∀ Z∈l,Discount (supplyWeight J) ((supplyWeight J)^C) w
      (transM (castMatrix (K:=Rat) (sub Z (sub I (adjacency (J.table R))))))) :
    Chain (J.table R) (J.table Q) := by
  have same {A B : M Int d} {l : List (M Int d)} (p : MatrixRoute J.s a A B l) :
      ∀ Z∈l,SupplierRow J.s A Z := by
    induction p with
    | nil => simp
    | cons m _ ih =>
      intro Z hz
      rcases List.mem_cons.mp hz with rfl|u
      · rfl
      · exact m.same.trans (ih _ u)
  have p := route.relative ha (identity_zero (J.table R))
    (by rw [read_table]; exact relative_self q.ready q.table_finite)
    (fun Z hz=>relative_of_scaled_cap J r (same route Z hz)
      (sourceDelay_seed_of_offset J w offset _ (late Z hz)) localBound
      (discount_seed_of_offset J w offset (cap Z hz)))
  rw [read_table,read_table] at p
  exact p.chain r.table_finite r.ready q.ready

theorem MatrixRoute.offset_shifted_conjugate (J : Layout d) {R Q : Counts d}
    {l : List (M Int d)} {i j a : Nat} {M : Mat i i} {N : Mat j j} {u : i≤d} {v : j≤d}
    (src : Move (Rectangle.unit M u) (lab (J.old R)))
    (dst : Move (Rectangle.unit N v) (lab (J.old Q)))
    (route : MatrixRoute J.s a (sub I (adjacency (J.table R)))
        (sub I (adjacency (J.table Q))) l)
    (ha : 0<a) (r : J.Reserves R) (q : J.Reserves Q)
    (w : Fin d→Nat) (offset : ∀i,J.seed i≤w i+C)
    (localBound : ∀j,J.F.threshold 1 0 (J.duration j)<h)
    (late : ∀Z∈l,SourceDelayed w (h+C) (sub Z (sub I (adjacency (J.table R)))))
    (cap : ∀Z∈l,Discount (supplyWeight J) ((supplyWeight J)^C) w
      (transM (castMatrix (K:=Rat) (sub Z (sub I (adjacency (J.table R))))))) :
    Topology.Conjugate M N := by
  have p := route.offset_shifted_chain J ha r q w offset localBound late cap
  have g := r.move.trans ((Move.rect p).trans q.move.back)
  obtain ⟨f⟩ := (src.trans (g.trans dst.back)).sound
  exact Topology.block_iff.mp ⟨toBlock f⟩

#print axioms MatrixRoute.offset_shifted_conjugate
end SFTDimension.HubChart
