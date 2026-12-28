import SFTDimension.PerronSimpleRoot
import SFTDimension.PerronConeBox

/-! An eigenvalue-factorization certificate needs no quantitative
spectral information. A positive eigenrow plus full factorization
excluding the single Perron root suffices for the strict radius. -/
namespace SFTDimension.PerronEigenFactors
open Lean.Grind Semiring Std Bipartite AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_pick sum_add power_nonneg)
open BridgeSpectral PerronTraceEval PerronConeMax PerronConeBox
open CommonHubMatching CompatibleSupplierRadius PerronSquareGap PerronPrimitiveGap
open PerronSimpleRoot PerronRootFactor StableFactorInverse
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {A : Mat d d} {ρ : K}

/-- Finite product of normalized linear/conjugate-complex factors
corresponding to eigenpairs of A; exactly the distinguished Perron
root is excluded. No hypothesis about modulus or outer radius. -/
inductive OtherEigenFactors (A : Mat d d) (ρ : K) : (Nat→K)→Prop where
  | one : OtherEigenFactors A ρ (unit K)
  | linear (a : K) : ρ*a≠1→(∃ x : Fin d→K, (∃j,x j≠0) ∧
      ∀i,PerronConeMax.row A x i=a*x i)→OtherEigenFactors A ρ (poly2 (-a) 0)
  | conjugate (a b : K) : b≠0→(∃ x y : Fin d→K, (∃j,x j≠0∨y j≠0) ∧
      EigenPair (PerronConeMax.row A) x y a b)→OtherEigenFactors A ρ (poly2 (-(a+a)) (a*a+b*b))
  | prod {p q : Nat→K} : OtherEigenFactors A ρ p→OtherEigenFactors A ρ q→
      OtherEigenFactors A ρ (mul p q)

theorem OtherEigenFactors.square (prim : Primitive A) (rp : 0<ρ)
    (w : Fin d→K) (wp : ∀j,0<w j) (eig : ∀ z,ρ*rowDot w (A z)=rowDot w z)
    {f : Nat→K} (h : OtherEigenFactors A ρ f) : SquareFactorization ρ f := by
  induction h with
  | one=>exact .one
  | linear a ne ee=>
    obtain ⟨x,nz,hx⟩:=ee
    have ep : EigenPair (PerronConeMax.row A) x (fun _=>0) a 0 := by
      constructor <;> intro i
      · rw [hx,mul_zero]
        grind
      · rw [Lin.zero];grind
    obtain ⟨j,hj⟩:=nz
    rcases actual_gap prim rp w wp eig ep ⟨j,.inl hj⟩ with sm|bad
    · apply SquareFactorization.linear
      rw [mul_zero,add_zero] at sm
      exact sm
    · exact False.elim (ne bad.1)
  | conjugate a b bn ee=>
    obtain ⟨x,y,nz,ep⟩:=ee
    rcases actual_gap prim rp w wp eig ep nz with sm|bad
    · exact .conjugate a b bn sm
    · exact False.elim (bn bad.2.1)
  | prod p q hp hq=>exact .prod hp hq

theorem OtherEigenFactors.exterior (prim : Primitive A) (rp : 0<ρ)
    (w : Fin d→K) (wp : ∀j,0<w j) (eig : ∀ z,ρ*rowDot w (A z)=rowDot w z)
    {f : Nat→K} (h : OtherEigenFactors A ρ f) : ∃ t,ρ<t ∧ StableFactorization t f :=
  (h.square prim rp w wp eig).exterior rp

/-- Packaging the two remaining standard scalar existence inputs:
finite box maximization and complete factorization into eigenpairs
with the Perron factor occurring just once. The result is a stable
factor at a strictly exterior radius, with the original equality
preserved. -/
theorem stable_of_attainment_and_eigenfactors (prim : Primitive A)
    (attains : ∀ b : K,0≤b→(∀i,sum d (fun j=>(mult A i j:K))≤b)→
      ∃ lam : K,0≤lam∧Bounded A lam∧∀μ,0≤μ→μ≤b→Bounded A μ→μ≤lam)
    (D : Nat→K)
    (fact : ∀ (ρ : K) (w : Fin d→K),0<ρ→(∀i,0<w i)→
      (∀z,ρ*rowDot w (A z)=rowDot w z)→∃ f,D=normalized ρ f∧OtherEigenFactors A ρ f) :
    ∃ (ρ t : K) (f : Nat→K),0<ρ∧ρ<t∧StableFactorization t f∧D=normalized ρ f := by
  obtain ⟨ρ,w,rp,wp,eig⟩:=positive_eigen_of_simplex_max prim attains
  obtain ⟨f,eq,fac⟩:=fact ρ w rp wp eig
  obtain ⟨t,rt,st⟩:=fac.exterior prim rp w wp eig
  exact ⟨ρ,t,f,rp,rt,st,eq⟩

#print axioms stable_of_attainment_and_eigenfactors
end SFTDimension.PerronEigenFactors
