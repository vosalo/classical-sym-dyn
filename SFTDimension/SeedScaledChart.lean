import SFTDimension.SeedScaledBurst
import SFTDimension.WeightedPhysicalFiltration

/-! Right-weighted bounds for protected charts whose added rows have
weight zero. This uses the actual support of the chart factors. -/
namespace SFTDimension.RankFreeCapNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeEntryDet RankFreeReferenceAdjugate
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {r b : K}

theorem RightWeightBound.zero_weight_columns (w : Fin d→Nat) {E : M K d}
    (rp : 0≤r) (bp : 0≤b) (eb : NormBound r b E)
    (support : ∀ i j n,w j≠0→E i j n=0) :
    RightWeightBound r (b*sum d (fun i=>r^w i)) (fun i=>r^w i) E := by
  intro n j
  dsimp only
  by_cases z : w j=0
  · rw [z,pow_zero,mul_one]
    have t := sum_mono (f:=fun i=>r^w i*mass r (E i j) n)
      (g:=fun i=>r^w i*b) (fun i=>by
        have e : mass r (E i j) n≤b := by
          rw [←sum_pick j (mass r (E i j) n)]
          apply IsPreorder.le_trans _ _ _ (sum_mono (g:=fun k=>mass r (E i k) n) (fun k=>?_)) (eb n i)
          by_cases q : k=j
          · subst k; rw [if_pos rfl]; exact IsPreorder.le_refl _
          · rw [if_neg q]; exact mass_nonneg rp _ n
        exact OrderedRing.mul_le_mul_of_nonneg_left e (power_nonneg rp (w i)))
    rw [sum_mul_scalar] at t
    exact IsPreorder.le_trans _ _ _ t (by grind)
  · have eq (i : Fin d) : E i j=(fun _=>0) := by funext l; exact support i j l z
    simp only [eq,SeriesDeterminant.mass_zero,mul_zero]
    rw [sum_zero _ (fun _=>rfl)]
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg bp (RankFreeEntryDet.sum_nonneg _ (fun i=>power_nonneg rp _))) (power_nonneg rp _)

#print axioms RightWeightBound.zero_weight_columns
end SFTDimension.RankFreeCapNorm

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive RankFreeCapNorm
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d : Nat}

def ZeroRows (w : Fin d→Nat) (A : M K d) : Prop := ∀ i j n,w i≠0→A i j n=0

theorem ZeroRows.add {w : Fin d→Nat} {A B : M K d} (a : ZeroRows w A) (b : ZeroRows w B) :
    ZeroRows w (AnalyticMatrix.add A B) := by
  intro i j n hn; simp only [AnalyticMatrix.add,a i j n hn,b i j n hn,add_zero]

theorem ZeroRows.neg {w : Fin d→Nat} {A : M K d} (a : ZeroRows w A) : ZeroRows w (neg A) := by
  intro i j n hn; unfold AnalyticMatrix.neg; rw [a i j n hn]; grind

theorem ZeroRows.comp {w : Fin d→Nat} {A : M K d} (a : ZeroRows w A) (B : M K d) :
    ZeroRows w (compose A B) := by
  intro i j n hn
  unfold compose
  apply sum_zero
  intro k
  unfold mul
  apply sum_zero
  intro l
  dsimp only
  rw [a i k (n-l.val) hn,zero_mul]

theorem zeroRows_product_difference {w : Fin d→Nat} {A B : M K d}
    (a : ZeroRows w (sub A I)) (b : ZeroRows w (sub B I)) :
    ZeroRows w (sub (compose A B) I) := by
  rw [AnalyticMatrix.diff_product]
  exact (a.add b).add (a.comp _)

theorem zeroRows_add_ident {w : Fin d→Nat} {A : M K d} (a : ZeroRows w A) :
    ZeroRows w (sub (AnalyticMatrix.add I A) I) := by
  have e : sub (AnalyticMatrix.add I A) I=A := by
    funext i j n; simp only [sub,AnalyticMatrix.add,neg]; grind
  rwa [e]

/-- Outside the old hub and the added slots every chart has exactly the
identity row. This is stronger than weight filtration. -/
theorem ProtectedHub.zero_row_charts {L : CopyLayout d} {T : Twins L} {V : M Int d}
    (H : ProtectedHub L T V) (w : Fin d→Nat) (hub : w H.hub=0)
    (new : ∀ i,L.old i=false→w i=0) :
    ZeroRows w (sub H.Pleft I) ∧ ZeroRows w (sub H.PleftInv I) ∧
    ZeroRows w (sub H.Pright I) ∧ ZeroRows w (sub H.PrightInv I) := by
  have c : ZeroRows w (L.C : M Int d) := fun i j n wi=>by
    unfold CopyLayout.C; split
    · next e => have t := H.only_hub j e.1; rw [e.2,t,hub] at wi; contradiction
    · rfl
  have D : ZeroRows w (L.D V) := fun i j n wi=>by
    unfold CopyLayout.D; split
    · next e => exact False.elim (wi (new i e))
    · rfl
  have U : ZeroRows w T.U := fun i j n wi=>by
    unfold Twins.U; split
    · next e=>rw [e.1,new _ T.new_a] at wi; contradiction
    · rfl
  have W : ZeroRows w T.V := fun i j n wi=>by
    unfold Twins.V; split
    · next e=>rw [new i (T.new_slot i e.1)] at wi; contradiction
    · rfl
  have B : ZeroRows w (bridgeMatrix H.bridge) := fun i j n wi=>by
    unfold bridgeMatrix sparse; split
    · next e=>rw [e.1,new _ H.new_s] at wi; contradiction
    · rfl
  have p := zeroRows_add_ident c
  have pn := zeroRows_add_ident c.neg
  have dp := zeroRows_add_ident D
  have dn := zeroRows_add_ident D.neg
  have bp := zeroRows_add_ident B
  have bn := zeroRows_add_ident B.neg
  have S : ZeroRows w (sub T.S I) := zeroRows_product_difference (zeroRows_add_ident U.neg) (zeroRows_add_ident W)
  have Si : ZeroRows w (sub T.Sinv I) := zeroRows_product_difference (zeroRows_add_ident W.neg) (zeroRows_add_ident U)
  exact ⟨zeroRows_product_difference (zeroRows_product_difference bp pn) S,
    zeroRows_product_difference Si (zeroRows_product_difference p bn),
    zeroRows_product_difference (zeroRows_product_difference pn dp) S,
    zeroRows_product_difference Si (zeroRows_product_difference dn p)⟩

#print axioms ProtectedHub.zero_row_charts
end SFTDimension.HubChart

namespace SFTDimension.RankFreeCapNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {r b : K}
attribute [local instance] Semiring.natCast Ring.intCast

theorem RightWeightBound.ident (w : Fin d→Nat) (rp : 0≤r) :
    RightWeightBound r 1 (fun i=>r^w i) (I : M K d) := by
  intro n j
  change sum d (fun i=>r^w i*mass r (I i j) n)≤1*r^w j
  have eq : (fun i=>r^w i*mass r (I i j) n)=(fun i=>if i=j then r^w j*mass r (unit K) n else 0) := by
    funext i; by_cases q : i=j
    · subst i; simp [I,identity]
    · simp [I,identity,q,SeriesDeterminant.mass_zero,Semiring.mul_zero]
  rw [eq,sum_pick,one_mul]
  have t := AnalyticMatrix.mass_unit r n
  have h := OrderedRing.mul_le_mul_of_nonneg_left t (power_nonneg rp (w j))
  rwa [mul_one] at h

/-- A chart supported on zero-weight columns has a uniformly bounded
weighted-right norm whenever its ordinary norm and weight sum are bounded. -/
theorem RightWeightBound.chart (w : Fin d→Nat) {P : M K d}
    (rp : 0≤r) (bp : 0≤b) (eb : NormBound r b (sub P I))
    (support : ∀ i j n,w j≠0→sub P I i j n=0) :
    RightWeightBound r (1+b*sum d (fun i=>r^w i)) (fun i=>r^w i) P := by
  have eq : P=AnalyticMatrix.add I (sub P I) := by funext i j n; simp only [AnalyticMatrix.add,sub,neg]; grind
  have h := (RightWeightBound.ident w rp).add rp (fun j=>power_nonneg rp (w j)) (RightWeightBound.zero_weight_columns w rp bp eb support)
  rwa [←eq] at h

#print axioms RightWeightBound.chart
end SFTDimension.RankFreeCapNorm
