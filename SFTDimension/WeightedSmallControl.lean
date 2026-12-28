import SFTDimension.WeightedNormalEndpoint
import SFTDimension.RankFreePrefixCapRoute

/-! A group control whose balls retain individual column discounts
at every prefix. The sum of discounted weights, not the number of
columns, enters the multiplication estimate. Continuity of finite
products may still use the finite set of weights to select a cutoff. -/
namespace SFTDimension.WeightedSmallControl
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeCapNorm RankFreeEntryDet WeightedNormalEndpoint
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d a : Nat} {r : {x : K // 0≤x}} {w : Fin d→Nat}
set_option linter.unusedSectionVars false

def SymDiscount (γ : K) (w : Fin d→Nat) (u : AnalyticMatrix.Unit K d r) : Prop :=
  Discount r.val γ w (sub u.f I) ∧ Discount r.val γ w (sub u.g I)

theorem SymDiscount.mono {γ ζ : K} {u : AnalyticMatrix.Unit K d r}
    (h : SymDiscount γ w u) (le : γ≤ζ) : SymDiscount ζ w u :=
  ⟨h.1.mono r.property le,h.2.mono r.property le⟩

theorem SymDiscount.inv {γ : K} {u : AnalyticMatrix.Unit K d r}
    (h : SymDiscount γ w u) : SymDiscount γ w u⁻¹ := ⟨h.2,h.1⟩

theorem sym_one (γ : K) (gp : 0≤γ) (w : Fin d→Nat) :
    SymDiscount γ w (1:AnalyticMatrix.Unit K d r) := by
  constructor
  all_goals
    change Discount r.val γ w (sub I I)
    rw [sub_self]
    intro n i j
    rw [SeriesDeterminant.mass_zero]
    exact OrderedRing.mul_nonneg gp (power_nonneg r.property _)

theorem Discount.norm_bound {γ T : K} {E : AnalyticMatrix.M K d}
    (gp : 0≤γ) (h : Discount r.val γ w E) (st : sum d (fun j=>r.val^(w j))≤T) :
    NormBound r.val (γ*T) E := by
  have t := (h.entryCaps r.property gp).norm
  rw [sum_scalar_mul] at t
  exact norm_mono t (OrderedRing.mul_le_mul_of_nonneg_left st gp)

theorem product_scaled {γ ζ T : K} (gp : 0≤γ) (zp : 0≤ζ)
    (st : sum d (fun j=>r.val^(w j))≤T)
    {u v : AnalyticMatrix.Unit K d r} (h : SymDiscount γ w u) (g : SymDiscount ζ w v) :
    SymDiscount (γ+ζ+T*γ*ζ) w (u*v) := by
  constructor
  · have t := product_discount r.property zp h.1 g.1 (Discount.norm_bound gp h.1 st)
    exact t.mono r.property (by grind)
  · have t := product_discount r.property gp g.2 h.2 (Discount.norm_bound zp g.2 st)
    exact t.mono r.property (by grind)

/-- Ordinary arbitrarily small errors can be made smaller than all
finitely many discounted caps; no uniform bound on the weights is
required for the resulting ball. Only the approximation cutoff changes. -/
theorem norm_discount {γ : K} (gp : 0≤γ) (rl : r.val≤1) (Q : Nat)
    (qw : ∀j,w j≤Q) {E : AnalyticMatrix.M K d}
    (e : NormBound r.val (γ*r.val^Q) E) :
    Discount r.val γ w E := by
  intro n i j
  exact IsPreorder.le_trans _ _ _ (norm_entry e n i j)
    (OrderedRing.mul_le_mul_of_nonneg_left
      (OrderedWordEndpoint.rate_antitone r.property rl (qw j)) gp)

structure Data (w : Fin d→Nat) (T δ : K) : Prop where
  tp : 0<T
  dp : 0<δ
  rp : 0<r.val
  rl : r.val<1
  st : sum d (fun j=>r.val^(w j))≤T
  wmax : ∃ Q : Nat, ∀ j,w j≤Q

def coefficient (T δ : K) (n : Nat) : K := T⁻¹*rad δ n

theorem coefficient_nonneg {T δ : K} (tp : 0<T) (dp : 0≤δ) (n : Nat) :
    0≤coefficient T δ n :=
  OrderedRing.mul_nonneg (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) (rad_nonneg dp n)

theorem coefficient_mono {T δ : K} (tp : 0<T) (dp : 0≤δ) {i j : Nat} (h : i≤j) :
    coefficient T δ i≤coefficient T δ j :=
  OrderedRing.mul_le_mul_of_nonneg_left (rad_mono dp h) (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))

theorem coefficient_add {T δ : K} (tp : 0<T) (i j : Nat) :
    coefficient T δ (i+j)=coefficient T δ i+coefficient T δ j+
      T*coefficient T δ i*coefficient T δ j := by
  unfold coefficient
  have c := Field.mul_inv_cancel (a:=T) (by grind)
  rw [rad_add]
  grind

theorem coefficient_one {T δ : K} :
    coefficient T δ 1=T⁻¹*δ := by
  unfold coefficient rad
  rw [pow_succ,pow_zero,Semiring.one_mul]
  grind

/-- All instances have the same usual finite-mass continuity. The
geometric balls use scaled coefficients; the scale is independent of
ambient rank if the aggregate discount bound T is uniform. -/
def scaledControl {T δ : K} (P : Data (r:=r) w T δ) :
    Control (AnalyticMatrix.Unit K d r) where
  ball n u := SymDiscount (coefficient T δ n) w u
  one := sym_one _ (coefficient_nonneg P.tp (by have := P.dp; grind) _) _
  mono h e := e.mono (coefficient_mono P.tp (by have := P.dp; grind) h)
  mul {i j x y} h g := by
    rw [coefficient_add P.tp]
    exact product_scaled (coefficient_nonneg P.tp (by have := P.dp; grind) _)
       (coefficient_nonneg P.tp (by have := P.dp; grind) _) P.st h g
  inv := SymDiscount.inv
  lim := UnitApproaches
  const x := ⟨Approaches.constant r.val _,Approaches.constant r.val _⟩
  times := (control δ P.dp).times
  inverse := (control δ P.dp).inverse
  small := by
    intro f h
    obtain ⟨Q,hQ⟩ := P.wmax
    let γ := coefficient T δ 1
    have gp : 0<γ := by
      unfold γ
      rw [coefficient_one]
      exact OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr P.tp) P.dp
    have ep : 0<γ*r.val^Q := OrderedRing.mul_pos gp (AnalyticSpareBounds.pos_pow P.rp Q)
    let e := γ*r.val^Q
    have v := h.1 e ep 1 OrderedRing.zero_le_one
    have z := h.2 e ep 1 OrderedRing.zero_le_one
    apply (v.both z).imp
    rintro N ⟨⟨b,bp,bn,bb⟩,⟨c,cp,cn,cc⟩⟩
    change SymDiscount γ w (f N)
    exact ⟨norm_discount (by grind) (by have := P.rl; grind) Q hQ
      (norm_mono bn (by grind)),
      norm_discount (by grind) (by have := P.rl; grind) Q hQ
      (norm_mono cn (by grind))⟩

#print axioms scaledControl
end SFTDimension.WeightedSmallControl
