import SFTDimension.PaidPrincipalDiagonal
import SFTDimension.WeightedRadius
import SFTDimension.PaidSupplierPair

/-! Preparation at a strictly larger radius can subsequently be used
at the physical supplier radius, without changing any graph or name. -/
namespace SFTDimension.PaidRadiusTransfer
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open RankFreeColumnBounds RankFreeCapNorm WeightFilteredAlgebra
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open Rectangle CoreSchedule MarkedBorder PrepaidPorts.Board
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d : Nat} {s r b : K}

theorem mass_radius (rp : 0≤r) (rs : r≤s) (x : Nat→K) (n : Nat) :
    mass r x n≤mass s x n := by
  apply sum_mono
  intro i
  exact OrderedRing.mul_le_mul_of_nonneg_left (pow_mono_nonneg rp rs _) (mag_nonneg _)

theorem norm_radius (rp : 0≤r) (rs : r≤s) {A : M K d} (h : NormBound s b A) :
    NormBound r b A := by
  intro n i
  exact IsPreorder.le_trans _ _ _ (sum_mono (fun j=>mass_radius rp rs (A i j) n)) (h n i)

theorem total_radius (rp : 0≤r) (rs : r≤s) {A : M K d} (h : TotalBound s b A) :
    TotalBound r b A := by
  intro n
  exact IsPreorder.le_trans _ _ _ (sum_mono (fun j=>sum_mono (fun i=>mass_radius rp rs (A i j) n))) (h n)

theorem inventory_radius (rp : 0≤r) (rs : r≤s) (w : Fin d→Nat) :
    sum d (fun j=>r^w j)≤sum d (fun j=>s^w j) := sum_mono (fun _=>pow_mono_nonneg rp rs _)

theorem adjacency_wa {w : Fin d→Nat} {A : M K d} (h : WA w (sub I A)) : WA w A := by
  intro i j k small
  have p := h i j k small
  have q := WA.ident (K:=K) w i j k small
  unfold sub add neg at p
  grind

theorem deletion_wa {w : Fin d→Nat} {A : M K d} (o : Fin d) (h : WA w A) :
    WA w (hubDelete A o) := by
  intro i j k small
  unfold hubDelete
  split
  · exact h i j k small
  · rfl

variable {c E m N : Nat} {X : State c} {v : Fin c} {D W : Fin X.rank→Nat}
 {R σ M S x a b e y q : K}

/-- Restriction of the very same prepared witness. The new numerical
deletion budget may absorb the radius difference; the actual smaller
radius bounds can also use the sharper unadjusted perturbation. -/
def shrink (L : SmallWitness X v D W E m N R σ M S x a b e y)
    (qp : 0≤q) (q1 : q≤1) (Rp : 0≤R) (Sp : 0≤S) :
    SmallWitness X v D W E m N (q*R) σ M S x (a+(R-q*R)) b e y := by
  have rp := OrderedRing.mul_nonneg qp Rp
  have rR := OrderedRing.mul_le_mul_of_nonneg_right q1 Rp
  rw [one_mul] at rR
  refine ⟨L.P,L.jet,L.physical,L.mass,?_,?_,L.wa,?_,?_,?_,?_,?_,L.oldCode⟩
  · exact norm_mono (norm_radius rp rR L.norm) (by grind)
  · exact (RightWeightBound.shrink_radius qp q1 Rp L.wa L.weighted).mono_generic
      (fun _=>power_nonneg rp _) (by grind)
  · exact IsPreorder.le_trans _ _ _ (inventory_radius rp rR W) L.inventory
  · exact IsPreorder.le_trans _ _ _ (inventory_radius rp rR D) L.durationInventory
  · exact norm_mono (norm_radius rp rR L.deletionOrdinary) (by grind)
  · exact (RightWeightBound.shrink_radius qp q1 Rp (deletion_wa _ (adjacency_wa L.wa))
      L.deletionWeighted).mono_generic (fun _=>power_nonneg rp _) (by grind)
  · intro n
    refine IsPreorder.le_trans _ _ _ (total_radius rp rR L.deletionPerturbation n) ?_
    exact OrderedRing.mul_le_mul_of_nonneg_right (by grind) Sp

@[simp] theorem shrink_table (L : SmallWitness X v D W E m N R σ M S x a b e y)
    (qp : 0≤q) (q1 : q≤1) (Rp : 0≤R) (Sp : 0≤S) :
    (shrink L qp q1 Rp Sp).P=L.P := rfl

#print axioms shrink

variable {Y : Counts X.rank} {good : Good Y} {finite : IsolateShort.FiniteTable Y}

/-- The paid table equality off the hub also gives the exact ordinary
columns of the old table. Compare the old determinants, not merely a
formal comparison at a smaller radius. -/
theorem old_column_prefix (L : SmallWitness X v D W E m N R σ M S x a b e y)
    (R' : SmallWitness (State.retable X Y good finite) v D W E m N R σ M S x a b e y)
    {H : Nat} (HN : H≤N)
    (clear : ∀ i j : Fin (rank X.rank m),i≠srcHub (X.hub v)→j≠srcHub (X.hub v)→
      i.val<c→j.val<c→∀ k,k<H→L.P.table ⟨i,j,k⟩=R'.P.table ⟨i,j,k⟩)
    (detEq : ∀ n,n<H→det (logicalPresentation (K:=K) L.P.old) n=det (logicalPresentation R'.P.old) n) :
    ColumnSeparatedComparison.ColumnPrefix (fun j=>if j.val<c then H else N)
      (logicalPresentation (K:=K) L.P.old) (logicalPresentation R'.P.old) := by
  let o:=X.hub v
  have l : SeparatedJet c o W D E N L.P.old :=
    ⟨L.jet.ordinary,L.jet.entrance,L.jet.exit,L.jet.marked⟩
  have r : SeparatedJet c o W D E N R'.P.old :=
    ⟨R'.jet.ordinary,R'.jet.entrance,R'.jet.exit,R'.jet.marked⟩
  apply l.column_prefix r (show o.val<c from v.isLt) HN _ detEq
  intro i j ni nj hi hj k kh
  let le:=old_le X.rank m
  have p := clear (inc le i) (inc le j) (fun z=>ni (RankTiling.inc_inj _ z))
    (fun z=>nj (RankTiling.inc_inj _ z)) hi hj k kh
  change L.P.table (RankTiling.incEdge le ⟨i,j,k⟩)=R'.P.table (RankTiling.incEdge le ⟨i,j,k⟩) at p
  rw [L.P.old_nonloop _ (.inl ni),R'.P.old_nonloop _ (.inl ni)] at p
  exact p

#print axioms old_column_prefix
end SFTDimension.PaidRadiusTransfer
