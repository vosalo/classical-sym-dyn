import SFTDimension.SeedScaledPhysicalLegality
import SFTDimension.RectFieldCompletion

/-! No rational-root hypothesis. Relative shifted reserve inequalities
are verified by clearing positive integer denominators in any ordered
coefficient field. The graphs and every move remain integral. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open Rectangle Rectangle.Positive RankFreeCapNorm RankFreeDiscountNorm AnalyticSpareBounds
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h C : Nat}

theorem shifted_coefficient_field (J : Layout d) {E : M K d}
    (cap : EntryCaps (supplyFieldWeight J) (fun i=>(supplyFieldWeight (K:=K) J)^(J.seed i)) (transM E))
    (i j : Fin d) (n : Nat) (hn : J.seed i≤n) :
    magnitude (E i j n)*(supplyFieldWeight (K:=K) J)^(n-J.seed i)≤1 := by
  let r := supplyFieldWeight (K:=K) J
  have rp : 0<r := supplyFieldWeight_pos J
  have wt : weight r (E i j) n≤mass r (E i j) (n+1) := by
    have pos := mass_nonneg (Preorder.le_of_lt rp) (E i j) n
    unfold mass at *
    rw [last]
    grind
  have cb := cap.2 (n+1) j i
  change mass r (E i j) (n+1)≤r^(J.seed i) at cb
  have w := IsPreorder.le_trans _ _ _ wt cb
  change magnitude (E i j n)*r^n≤r^(J.seed i) at w
  have pow : r^n=r^(n-J.seed i)*r^(J.seed i) := by
    rw [←pow_add,show n-J.seed i+J.seed i=n by omega]
  rw [pow,←mul_assoc] at w
  apply Classical.byContradiction
  intro bad
  have gt : 1<magnitude (E i j n)*r^(n-J.seed i) := by grind
  have t := OrderedRing.mul_lt_mul_of_pos_right gt (pos_pow rp (J.seed i))
  rw [one_mul] at t
  grind

theorem relative_of_scaled_field_cap (J : Layout d) {R : Counts d} {A : M Int d}
    (res : J.Reserves R)
    (fixed : SupplierRow J.s (sub I (adjacency (J.table R))) A)
    (late : SourceDelayed J.seed h (sub A (sub I (adjacency (J.table R)))))
    (localBound : ∀ j, J.F.threshold 1 0 (J.duration j)<h)
    (size : EntryCaps (supplyFieldWeight J) (fun i=>(supplyFieldWeight (K:=K) J)^(J.seed i))
      (transM (castMatrix (K:=K) (sub A (sub I (adjacency (J.table R))))))) :
    RelativeBuffered J.F J.s J.seed (read_presentation A) := by
  refine ⟨_,res.ready,res.table_finite,?_,?_⟩
  · intro j hj
    rw [←read_table (J.table R)]
    unfold read_presentation
    rw [hj,fixed]
  intro j loss
  let n := j.extra+1
  have hn : h+J.seed j.src≤n := by
    apply Nat.le_of_not_gt
    intro t
    have e := late j.dst j.src n (by dsimp only; omega)
    change sub A (sub I (adjacency (J.table R))) j.src j.dst (j.extra+1)=0 at e
    rw [sub_coeff,read_table] at e
    omega
  refine ⟨1,J.duration j.dst,res.exit j.dst,by have := localBound j.dst; omega,?_⟩
  let k := j.extra-J.seed j.src+1
  have k_eq : n-J.seed j.src=k := by
    have hb := localBound j.dst
    omega
  have wt := shifted_coefficient_field J size j.src j.dst n (by omega)
  change magnitude (((sub A (sub I (adjacency (J.table R)))) j.src j.dst (j.extra+1):Int):K)*
    (supplyFieldWeight (K:=K) J)^(n-J.seed j.src)≤1 at wt
  rw [sub_coeff,read_table,k_eq] at wt
  have m : (0:K)≤((J.table R j-read_presentation A j:Int):K) :=
    OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  rw [magnitude,if_pos m] at wt
  have up : (0:K)<(J.F.u:K) := by simpa only [Semiring.natCast_zero] using
    (OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 J.F.u (Nat.lt_trans J.F.pos J.F.rate))
  have uq := power_nonneg (Preorder.le_of_lt up) k
  have wt' := OrderedRing.mul_le_mul_of_nonneg_right wt uq
  have eq : supplyFieldWeight (K:=K) J ^ k * (J.F.u:K)^k = (J.F.v:K)^k := by
    rw [←CommSemiring.mul_pow]
    unfold supplyFieldWeight
    rw [Field.div_mul_cancel (show (J.F.u:K)≠0 by grind)]
  rw [mul_assoc,eq,one_mul] at wt'
  rw [CommSemiring.mul_comm] at wt'
  simp only [Nat.one_mul]
  apply OrderedRing.le_of_intCast_le_intCast (R:=K)
  rw [Ring.intCast_mul]
  simpa only [k,Ring.intCast_pow, Ring.intCast_natCast, Semiring.natCast_pow] using wt'

theorem discount_field_seed_of_offset (J : Layout d) (w : Fin d→Nat)
    (offset : ∀i,J.seed i≤w i+C) {E : M K d}
    (cap : Discount (supplyFieldWeight J) ((supplyFieldWeight (K:=K) J)^C) w E) :
    EntryCaps (supplyFieldWeight J) (fun i=>(supplyFieldWeight (K:=K) J)^(J.seed i)) E := by
  let r := supplyFieldWeight (K:=K) J
  have rp : 0≤r := Preorder.le_of_lt (supplyFieldWeight_pos J)
  have r1 : r≤1 := Preorder.le_of_lt (supplyFieldWeight_lt J)
  refine ⟨fun i=>power_nonneg rp _,?_⟩
  intro n i j
  have t := cap n i j
  change mass r (E i j) n≤r^C*r^(w j) at t
  rw [←pow_add,Nat.add_comm C] at t
  exact IsPreorder.le_trans _ _ _ t (pow_antitone rp r1 (offset j))

theorem MatrixRoute.offset_field_shifted_chain (J : Layout d) {R Q : Counts d}
    {l : List (M Int d)} {a : Nat}
    (route : MatrixRoute J.s a (sub I (adjacency (J.table R)))
        (sub I (adjacency (J.table Q))) l)
    (ha : 0<a) (r : J.Reserves R) (q : J.Reserves Q)
    (w : Fin d→Nat) (offset : ∀ i,J.seed i≤w i+C)
    (localBound : ∀j,J.F.threshold 1 0 (J.duration j)<h)
    (late : ∀ Z∈l,SourceDelayed w (h+C) (sub Z (sub I (adjacency (J.table R)))))
    (cap : ∀ Z∈l,Discount (supplyFieldWeight (K:=K) J) ((supplyFieldWeight (K:=K) J)^C) w
      (transM (castMatrix (K:=K) (sub Z (sub I (adjacency (J.table R))))))) :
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
    (fun Z hz=>relative_of_scaled_field_cap J r (same route Z hz)
      (sourceDelay_seed_of_offset J w offset _ (late Z hz)) localBound
      (discount_field_seed_of_offset J w offset (cap Z hz)))
  rw [read_table,read_table] at p
  exact p.chain r.table_finite r.ready q.ready

theorem MatrixRoute.offset_field_shifted_conjugate (J : Layout d) {R Q : Counts d}
    {l : List (M Int d)} {i j a : Nat} {M : Mat i i} {N : Mat j j} {u : i≤d} {v : j≤d}
    (src : Move (Rectangle.unit M u) (lab (J.old R)))
    (dst : Move (Rectangle.unit N v) (lab (J.old Q)))
    (route : MatrixRoute J.s a (sub I (adjacency (J.table R)))
        (sub I (adjacency (J.table Q))) l)
    (ha : 0<a) (r : J.Reserves R) (q : J.Reserves Q)
    (w : Fin d→Nat) (offset : ∀i,J.seed i≤w i+C)
    (localBound : ∀j,J.F.threshold 1 0 (J.duration j)<h)
    (late : ∀Z∈l,SourceDelayed w (h+C) (sub Z (sub I (adjacency (J.table R)))))
    (cap : ∀Z∈l,Discount (supplyFieldWeight (K:=K) J) ((supplyFieldWeight (K:=K) J)^C) w
      (transM (castMatrix (K:=K) (sub Z (sub I (adjacency (J.table R))))))) :
    Topology.Conjugate M N := by
  have p := route.offset_field_shifted_chain J ha r q w offset localBound late cap
  have g := r.move.trans ((Move.rect p).trans q.move.back)
  obtain ⟨f⟩ := (src.trans (g.trans dst.back)).sound
  exact Topology.block_iff.mp ⟨toBlock f⟩

#print axioms MatrixRoute.offset_field_shifted_conjugate
#print axioms relative_of_scaled_field_cap
end SFTDimension.HubChart
