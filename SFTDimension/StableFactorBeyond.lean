import SFTDimension.StableFactorPositivity

/-! Spectral separation at a positive normalized root suffices to
supply the strictly exterior analytic radius. The root is intrinsic:
it is the unique positive zero below every such radius. -/

namespace SFTDimension.StableFactorBeyond
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open StableFactorInverse PolynomialEval StableFactorPositivity
open IntegralRounding (magnitude)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {ρ t : K}

theorem scalar_beyond {a : K} (an : 0≤a) (_rp : 0<ρ) (lt : a*ρ<1) :
    ∃ t,ρ<t ∧ a*t<1 := by
  let δ := (1-a*ρ)*(2*(a+1))⁻¹
  have p : 0<2*(a+1) := by grind
  have pe : 2*(a+1)*(2*(a+1))⁻¹=1 := Field.mul_inv_cancel (by grind)
  have ip : 0<(2*(a+1))⁻¹ := by
    apply Classical.byContradiction
    intro bad
    have zz := OrderedRing.mul_nonneg (show 0≤2*(a+1) by grind)
      (show 0≤-(2*(a+1))⁻¹ by grind)
    grind
  have dp : 0<δ := OrderedRing.mul_pos (by grind) ip
  have de : δ*(2*(a+1))=1-a*ρ := by unfold δ;grind
  have lt0 := OrderedRing.mul_lt_mul_of_pos_left (show a<2*(a+1) by grind) dp
  exact ⟨ρ+δ,by grind,by grind⟩

theorem beyond (rp : 0<ρ) {f : Nat→K} (h : StableFactorization ρ f) :
    ∃ t,ρ<t ∧ StableFactorization t f := by
  induction h with
  | one=>exact ⟨ρ+1,by grind,.one⟩
  | linear a aok=>
    obtain ⟨s,tok,b⟩:=scalar_beyond (mag_nonneg a) rp aok
    exact ⟨s,tok,.linear a b⟩
  | conjugate a b s bn sp sq bound=>
    obtain ⟨v,tok,y⟩:=scalar_beyond sp rp bound
    exact ⟨v,tok,.conjugate a b s bn sp sq y⟩
  | prod p q iph iqh=>
    obtain ⟨u,ru,pu⟩:=iph
    obtain ⟨v,rv,qv⟩:=iqh
    by_cases h:u≤v
    · exact ⟨u,ru,.prod pu (CompatibleSupplierRadius.factor_shrink (by grind) h qv)⟩
    · exact ⟨v,rv,.prod (CompatibleSupplierRadius.factor_shrink (by grind) (by grind : v≤u) pu) qv⟩
  | certified t P rt c inv positive=>
    exact ⟨(ρ+t)/2,by grind,.certified t P (by grind) c inv positive⟩

/-- No positive zero other than rho can lie within the strict
non-Perron factor radius, using only factor positivity. -/
theorem root_unique_within (rp : 0<ρ) {f : Nat→K} (factor : StableFactorization t f)
    {x : K} (xp : 0<x) (xt : x≤t) (zero : Eval x (normalized ρ f) 0) : x=ρ := by
  obtain ⟨v,ve,vp⟩:=factor_pos xp xt factor
  rw [normalized_eq (show ρ≠0 by grind)] at zero
  have e := (Eval.poly2 x (-ρ⁻¹) 0).mul ve
  have m := zero.unique e
  have inv : ρ*ρ⁻¹=1 := Field.mul_inv_cancel (by grind)
  have neq : 1+x*(-ρ⁻¹+x*0)=0 := by
    apply Classical.byContradiction
    intro h
    have z := m.symm
    have g := congrArg (fun y=>y*v⁻¹) z
    have vv : v*v⁻¹=1 := Field.mul_inv_cancel (by grind)
    grind
  grind

/-- Two positive normalized stable roots of the same polynomial must
agree, even when the supplied outer radii differ. -/
theorem root_unique {f g : Nat→K} {σ u : K} (rp : 0<ρ) (sp : 0<σ)
    (rt : ρ≤t) (su : σ≤u)
    (hf : StableFactorization t f) (hg : StableFactorization u g)
    (eq : normalized ρ f=normalized σ g) : ρ=σ := by
  by_cases le:ρ≤σ
  · have z := normalized_root (ρ:=ρ) hf rp
    rw [eq] at z
    exact root_unique_within sp hg rp (by grind) z
  · have z := normalized_root (ρ:=σ) hg sp
    rw [←eq] at z
    exact (root_unique_within rp hf sp (by grind) z).symm

#print axioms beyond
#print axioms root_unique
end SFTDimension.StableFactorBeyond
