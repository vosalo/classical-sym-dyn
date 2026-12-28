import SFTDimension.StableFactorBeyond

/-! Stability can be supplied by ordinary real and conjugate-root
squared moduli. Neither square roots nor strict outer estimates need
be part of the input certificate. -/
namespace SFTDimension.PerronRootFactor
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open StableFactorInverse StableFactorBeyond
open IntegralRounding (magnitude)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {ρ : K}

theorem sq_nonneg (a : K) : 0≤a*a := by
  rw [←mag_square]
  exact OrderedRing.mul_nonneg (mag_nonneg a) (mag_nonneg a)

theorem linear_square (_rp : 0<ρ) (a : K) (h : ρ*ρ*(a*a)<1) :
    magnitude a*ρ<1 := by
  let x:=magnitude a*ρ
  have en : x*x=ρ*ρ*(a*a) := by
    change magnitude a*ρ*(magnitude a*ρ)=_
    rw [←mag_square a]
    grind
  by_cases q:x<1
  · exact q
  · have x1 : 1≤x := by grind
    have xp : 0≤x := by grind
    have t:=OrderedRing.mul_le_mul_of_nonneg_right x1 xp
    rw [one_mul] at t
    grind

theorem conjugate_square (rp : 0<ρ) (a b : K) (_bn : b≠0)
    (bound : ρ*ρ*(a*a+b*b)<1) :
    ∃ s,0≤s ∧ a*a+b*b≤s*s ∧ s*ρ<1 := by
  let q:=ρ*ρ*(a*a+b*b)
  have qn : 0≤q := OrderedRing.mul_nonneg (sq_nonneg ρ) (by have a:=sq_nonneg a;have b:=sq_nonneg b;grind)
  let u:=(1+q)/2
  have ue : u*2=1+q := Field.div_mul_cancel (by grind)
  have un : 0≤u := by
    have z := OrderedRing.mul_nonneg (show 0≤(1+q) by grind) (show 0≤(2:K)⁻¹ by
      have := Field.IsOrdered.inv_pos_iff.mpr (show 0<(2:K) by grind);grind)
    unfold u
    rw [Field.div_eq_mul_inv]
    exact z
  have u1 : u<1 := by change q<1 at bound;grind
  have uq : q≤u*u := by
    have e:=sq_nonneg (1-u)
    grind
  let s:=u*ρ⁻¹
  have sr : s*ρ=u := by
    unfold s
    have e : ρ*ρ⁻¹=1 := Field.mul_inv_cancel (by grind)
    grind
  have sn : 0≤s := OrderedRing.mul_nonneg un (by have :=Field.IsOrdered.inv_pos_iff.mpr rp;grind)
  have ss : a*a+b*b≤s*s := by
    by_cases h:a*a+b*b≤s*s
    · exact h
    · have p:=OrderedRing.mul_lt_mul_of_pos_left (show s*s<a*a+b*b by grind)
        (OrderedRing.mul_pos rp rp)
      change ρ*ρ*(s*s)<q at p
      have e : ρ*ρ*(s*s)=u*u := by grind
      grind
  exact ⟨s,sn,ss,by rwa [sr]⟩

inductive SquareFactorization (ρ : K) : (Nat→K)→Prop where
  | one : SquareFactorization ρ (unit K)
  | linear (a : K) : ρ*ρ*(a*a)<1→SquareFactorization ρ (poly2 (-a) 0)
  | conjugate (a b : K) : b≠0→ρ*ρ*(a*a+b*b)<1→
      SquareFactorization ρ (poly2 (-(a+a)) (a*a+b*b))
  | prod {p q : Nat→K} : SquareFactorization ρ p→SquareFactorization ρ q→
      SquareFactorization ρ (mul p q)

theorem SquareFactorization.stable (rp : 0<ρ) {f : Nat→K}
    (h : SquareFactorization ρ f) : StableFactorization ρ f := by
  induction h with
  | one=>exact .one
  | linear a b=>exact .linear a (linear_square rp a b)
  | conjugate a b bn bnd=>
    obtain ⟨s,sn,ss,sb⟩:=conjugate_square rp a b bn bnd
    exact .conjugate a b s bn sn ss sb
  | prod p q hp hq=>exact .prod hp hq

theorem SquareFactorization.exterior (rp : 0<ρ) {f : Nat→K}
    (h : SquareFactorization ρ f) : ∃ t,ρ<t ∧ StableFactorization t f :=
  beyond rp (h.stable rp)

#print axioms SquareFactorization.exterior
end SFTDimension.PerronRootFactor
