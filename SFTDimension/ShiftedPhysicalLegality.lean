import SFTDimension.ShiftedPositiveRoute
import SFTDimension.WeightedPhysicalFiltration
import SFTDimension.RankFreeCapNorm

/-! Relative column caps pay for actual shifted supply. This replaces
the incompatible absolute-threshold plus source-filtered condition. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick magnitude)
open AnalyticSpareBounds Rectangle Rectangle.Positive RankFreeCapNorm
attribute [local instance] Semiring.natCast Ring.intCast
variable {d h : Nat}

theorem shifted_coefficient (J : Layout d) {E : M Rat d}
    (cap : EntryCaps (supplyWeight J) (fun i=>(supplyWeight J)^(J.seed i)) (transM E))
    (i j : Fin d) (n : Nat) (hn : J.seed i≤n) :
    magnitude (E i j n)*(supplyWeight J)^(n-J.seed i)≤1 := by
  let r := supplyWeight J
  have rp : 0<r := supplyWeight_pos J
  have wt : weight r (E i j) n≤mass r (E i j) (n+1) := by
    have pos := mass_nonneg (Rat.le_of_lt rp) (E i j) n
    unfold mass at *
    rw [last]
    grind
  have cb := cap.2 (n+1) j i
  change mass r (E i j) (n+1)≤r^(J.seed i) at cb
  have w := Rat.le_trans wt cb
  change magnitude (E i j n)*r^n≤r^(J.seed i) at w
  have pow : r^n=r^(n-J.seed i)*r^(J.seed i) := by
    rw [←pow_add,show n-J.seed i+J.seed i=n by omega]
  rw [pow,←Rat.mul_assoc] at w
  have ww : magnitude (E i j n)*r^(n-J.seed i)*r^(J.seed i)≤1*r^(J.seed i) := by simpa only [Rat.one_mul] using w
  exact Rat.le_of_mul_le_mul_right ww (Rat.pow_pos rp)

/-- The extra threshold is now independent of the source seed. The
cap shape is stronger than an aggregate small matrix row norm. -/
theorem relative_of_scaled_cap (J : Layout d) {R : Counts d} {A : M Int d}
    (res : J.Reserves R)
    (fixed : SupplierRow J.s (sub I (adjacency (J.table R))) A)
    (late : SourceDelayed J.seed h (sub A (sub I (adjacency (J.table R)))))
    (localBound : ∀ j, J.F.threshold 1 0 (J.duration j)<h)
    (size : EntryCaps (supplyWeight J) (fun i=>(supplyWeight J)^(J.seed i))
      (transM (castMatrix (K:=Rat) (sub A (sub I (adjacency (J.table R))))))) :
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
  have wt := shifted_coefficient J size j.src j.dst n (by omega)
  change magnitude (((sub A (sub I (adjacency (J.table R)))) j.src j.dst (j.extra+1):Int):Rat)*
    (supplyWeight J)^(n-J.seed j.src)≤1 at wt
  rw [sub_coeff,read_table,k_eq] at wt
  have m : (0:Rat)≤((J.table R j-read_presentation A j:Int):Rat) := Rat.intCast_nonneg.mpr (by omega)
  rw [magnitude,if_pos m] at wt
  have up : (0:Rat)<(J.F.u:Rat) := Rat.natCast_pos.mpr (Nat.lt_trans J.F.pos J.F.rate)
  have uq := Rat.pow_pos up (n:=k)
  have wt' := Rat.mul_le_mul_of_nonneg_right wt (Rat.le_of_lt uq)
  have eq : supplyWeight J ^ k * (J.F.u:Rat)^k = (J.F.v:Rat)^k := by
    unfold supplyWeight
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,pow_succ]
      calc
        _ = (((J.F.v:Rat)/(J.F.u:Rat))^k*(J.F.u:Rat)^k) * (((J.F.v:Rat)/(J.F.u:Rat))*(J.F.u:Rat)) := by
          let a := ((J.F.v:Rat)/(J.F.u:Rat))^k
          let b := ((J.F.v:Rat)/(J.F.u:Rat))
          let c := (J.F.u:Rat)^k
          let d := (J.F.u:Rat)
          change (a*b)*(c*d)=(a*c)*(b*d)
          rw [Rat.mul_assoc a b,←Rat.mul_assoc b c d,Rat.mul_comm b c,Rat.mul_assoc c b d,←Rat.mul_assoc a c]
        _ = _ := by rw [ih,Rat.div_mul_cancel (Rat.ne_of_gt up)]
  rw [Rat.mul_assoc,eq,Rat.one_mul] at wt'
  rw [Rat.mul_comm] at wt'
  simp only [Nat.one_mul]
  apply Rat.intCast_le_intCast.mp
  rw [Rat.intCast_mul]
  simpa only [k,Rat.intCast_natCast,Rat.intCast_pow,Rat.natCast_pow] using wt'

#print axioms relative_of_scaled_cap
end SFTDimension.HubChart

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open Rectangle Rectangle.Positive RankFreeCapNorm
variable {d h : Nat}

/-- Actual positive graph chain from an exact, polynomial signed route
whose prefixes have seed-discounted errors relative to its start. -/
theorem MatrixRoute.shifted_chain (J : Layout d) {R Q : Counts d}
    {l : List (M Int d)}
    (route : MatrixRoute J.s h (sub I (adjacency (J.table R)))
      (sub I (adjacency (J.table Q))) l)
    (hh : 0<h) (a : J.Reserves R) (b : J.Reserves Q)
    (localBound : ∀j,J.F.threshold 1 0 (J.duration j)<h)
    (late : ∀Z∈l,SourceDelayed J.seed h (sub Z (sub I (adjacency (J.table R)))))
    (cap : ∀ Z∈l,EntryCaps (supplyWeight J) (fun i=>(supplyWeight J)^(J.seed i))
      (transM (castMatrix (K:=Rat) (sub Z (sub I (adjacency (J.table R))))))) :
    Chain (J.table R) (J.table Q) := by
  have same {A B : M Int d} {l : List (M Int d)} (p : MatrixRoute J.s h A B l) :
      ∀ Z∈l,SupplierRow J.s A Z := by
    induction p with
    | nil => simp
    | cons m _ ih =>
      intro Z hz
      rcases List.mem_cons.mp hz with rfl|u
      · rfl
      · exact m.same.trans (ih _ u)
  have p := route.relative hh (identity_zero (J.table R))
    (by rw [read_table]; exact relative_self b.ready b.table_finite)
    (fun Z hz=>relative_of_scaled_cap J a (same route Z hz) (late Z hz) localBound (cap Z hz))
  rw [read_table,read_table] at p
  exact p.chain a.table_finite a.ready b.ready

#print axioms MatrixRoute.shifted_chain
end SFTDimension.HubChart

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open Rectangle Rectangle.Positive RankFreeCapNorm
variable {d h : Nat}

/-- The conclusion concerns time-one conjugacy of the actual shifts,
not their powers or a full-shift stabilization. -/
theorem MatrixRoute.shifted_conjugate (J : Layout d) {R Q : Counts d}
    {l : List (M Int d)} {i j : Nat} {M : Mat i i} {N : Mat j j} {u : i≤d} {v : j≤d}
    (src : Move (Rectangle.unit M u) (lab (J.old R)))
    (dst : Move (Rectangle.unit N v) (lab (J.old Q)))
    (route : MatrixRoute J.s h (sub I (adjacency (J.table R)))
      (sub I (adjacency (J.table Q))) l)
    (hh : 0<h) (a : J.Reserves R) (b : J.Reserves Q)
    (localBound : ∀j,J.F.threshold 1 0 (J.duration j)<h)
    (late : ∀Z∈l,SourceDelayed J.seed h (sub Z (sub I (adjacency (J.table R)))))
    (cap : ∀ Z∈l,EntryCaps (supplyWeight J) (fun i=>(supplyWeight J)^(J.seed i))
      (transM (castMatrix (K:=Rat) (sub Z (sub I (adjacency (J.table R))))))) :
    Topology.Conjugate M N := by
  have p := route.shifted_chain J hh a b localBound late cap
  have g := a.move.trans ((Move.rect p).trans b.move.back)
  obtain ⟨f⟩ := (src.trans (g.trans dst.back)).sound
  exact Topology.block_iff.mp ⟨toBlock f⟩

#print axioms MatrixRoute.shifted_conjugate
end SFTDimension.HubChart
