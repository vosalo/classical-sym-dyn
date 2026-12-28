import SFTDimension.RectPhysicalLocalClose
import SFTDimension.WeightedPerronLift

/-! Local reserve thresholds may depend on the source vertex. The
column-analytic norm (equivalently row norm after reflection) controls
each coefficient loss, with no row-count or rank penalty. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick magnitude)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open AsymmetricGridRounding WeightFilteredAlgebra WeightedPerronLift
attribute [local instance] Semiring.natCast Ring.intCast
variable {d h : Nat}

def SourceDelayed {K : Type} [CommRing K] (w : Fin d→Nat) (h : Nat) (A : M K d) : Prop :=
  WM (fun _=>0) w h (fun i j=>A j i)

def SourceFiltered {K : Type} [CommRing K] (w : Fin d→Nat) (A : M K d) : Prop :=
  WA w (fun i j=>A j i)

def ColumnBound {K : Type} [CommRing K] [LE K] [DecidableLE K] (r b : K) (A : M K d) : Prop :=
  NormBound r b (fun i j=>A j i)

theorem close_of_weighted_column_norm (J : Layout d) {R : Counts d} {A : M Int d}
    (w : Fin d→Nat)
    (late : SourceDelayed w h (sub A (sub I (adjacency (J.table R)))))
    (localBound : ∀ i : Edge d, J.bound 1 i < h+w i.src)
    (size : ColumnBound (supplyWeight J) 1
      (castMatrix (K:=Rat) (sub A (sub I (adjacency (J.table R)))))) :
    J.Close R (read_presentation A) := by
  intro i loss
  let n := i.extra+1
  have hn : h+w i.src≤n := by
    apply Nat.le_of_not_gt
    intro t
    have e := late i.dst i.src n (by dsimp only; omega)
    change sub A (sub I (adjacency (J.table R))) i.src i.dst (i.extra+1)=0 at e
    rw [sub_coeff,read_table] at e
    omega
  refine ⟨1,by have := localBound i; omega,?_⟩
  have rp : 0≤supplyWeight J := Rat.le_of_lt (supplyWeight_pos J)
  have wt := AnalyticJointError.weighted_coefficient (r:=⟨supplyWeight J,rp⟩) size i.dst i.src n
  change magnitude (((sub A (sub I (adjacency (J.table R)))) i.src i.dst (i.extra+1) : Int) : Rat)*
    (supplyWeight J)^(i.extra+1) ≤ 1 at wt
  rw [sub_coeff,read_table] at wt
  have m : (0:Rat) ≤ ((J.table R i - read_presentation A i : Int) : Rat) :=
    Rat.intCast_nonneg.mpr (by omega)
  rw [magnitude,if_pos m] at wt
  have up : (0:Rat)<(J.F.u:Rat) := Rat.natCast_pos.mpr (Nat.lt_trans J.F.pos J.F.rate)
  have uq := Rat.pow_pos up (n:=i.extra+1)
  have wt' := Rat.mul_le_mul_of_nonneg_right wt (Rat.le_of_lt uq)
  have eq : supplyWeight J ^ (i.extra+1) * (J.F.u : Rat)^(i.extra+1) =
      (J.F.v : Rat)^(i.extra+1) := by
    generalize i.extra+1=k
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
  have wz : (((J.table R i-read_presentation A i:Int):Rat)*((J.F.v:Rat)^(i.extra+1))) ≤ (J.F.u:Rat)^(i.extra+1) := wt'
  rw [Rat.mul_comm] at wz
  simp only [Nat.one_mul]
  apply Rat.intCast_le_intCast.mp
  rw [Rat.intCast_mul]
  simpa only [Rat.intCast_natCast, Rat.natCast_pow] using wz

#print axioms close_of_weighted_column_norm
end SFTDimension.HubChart
