import SFTDimension.PerronDetMultiplicity
import SFTDimension.PerronConeBox

/-! Complete scalar spectral reduction. A generic finite real
polynomial factorization principle, plus compact-box maximization,
yields the stable determinant factorization required by preparation.
No eigenpair, modulus, discriminant or simplicity data need be
supplied by the factorization oracle. -/
namespace SFTDimension.PerronRawFactors
open Lean.Grind Semiring Std Bipartite AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_pick sum_add)
open BridgeSpectral PerronConeMax PerronConeBox PerronDetMultiplicity
open CommonHubMatching CompatibleSupplierRadius PerronSimpleRoot PerronRootFactor
open ScalarDetKernel PolynomialEval StableFactorInverse MarkedBorder PerronDetEigen
open ComplexPairField (C real real_add real_mul real_neg re_add im_add re_mul im_mul re_zero im_zero re_one im_one)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {A : Mat d d} {ρ : K}

inductive RawFactorization : (Nat→K)→Prop where
  | one : RawFactorization (unit K)
  | linear (a : K) : RawFactorization (poly2 (-a) 0)
  | conjugate (a b : K) : b≠0→RawFactorization (poly2 (-(a+a)) (a*a+b*b))
  | prod {p q : Nat→K} : RawFactorization p→RawFactorization q→RawFactorization (mul p q)

theorem RawFactorization.eval (r : K) {f : Nat→K} (h : RawFactorization f) : ∃ c,Eval r f c := by
  induction h with
  | one=>exact ⟨_,Eval.one⟩
  | linear a=>exact ⟨_,Eval.poly2 _ _ _⟩
  | conjugate a b bn=>exact ⟨_,Eval.poly2 _ _ _⟩
  | prod p q hp hq=>
    obtain ⟨u,eu⟩:=hp
    obtain ⟨v,ev⟩:=hq
    exact ⟨_,eu.mul ev⟩

theorem RawFactorization.evalComplex (z : C K) {f : Nat→K} (h : RawFactorization f) : ∃ c,Eval z (mapS f) c := by
  induction h with
  | one=>rw [map_unit];exact ⟨_,Eval.one⟩
  | linear a=>rw [map_poly2];exact ⟨_,Eval.poly2 _ _ _⟩
  | conjugate a b bn=>rw [map_poly2];exact ⟨_,Eval.poly2 _ _ _⟩
  | prod p q hp hq=>
    obtain ⟨u,eu⟩:=hp
    obtain ⟨v,ev⟩:=hq
    rw [map_mul]
    exact ⟨_,eu.mul ev⟩

theorem linear_root {a : K} (an : a≠0) : Eval (real a)⁻¹ (mapS (poly2 (-a) 0)) 0 := by
  rw [map_poly2,real_neg]
  have t := Eval.poly2 (real a)⁻¹ (-real a) (0:C K)
  have eq : real a≠0 := by intro h;have r:=congrArg C.re h;exact an r
  have en:=Field.mul_inv_cancel eq
  change Eval (real a)⁻¹ (poly2 (-real a) 0) _ at t
  have v : (1:C K)+(real a)⁻¹*(-real a+(real a)⁻¹*0)=0 := by grind
  rwa [v] at t

theorem quadratic_root (a b : K) (bn : b≠0) :
    Eval (⟨a,b⟩:C K)⁻¹ (mapS (poly2 (-(a+a)) (a*a+b*b))) 0 := by
  let c : C K:=⟨a,b⟩
  let e : C K:=⟨a,-b⟩
  let z:=c⁻¹
  have en : c≠0 := by intro h;have t:=congrArg C.im h;exact bn t
  have sa : c+e=real (a+a) := by
    apply C.ext
    · rw [re_add];rfl
    · rw [im_add];change b+-b=0;grind
  have me : c*e=real (a*a+b*b) := by
    apply C.ext
    · rw [re_mul];change a*a-b*(-b)=a*a+b*b;grind
    · rw [im_mul];change a*(-b)+b*a=0;grind
  have inv:=Field.mul_inv_cancel en
  have h : (1:C K)+z*(-real (a+a)+z*real (a*a+b*b))=0 := by
    rw [←sa,←me]
    change (1:C K)+c⁻¹*(-(c+e)+c⁻¹*(c*e))=0
    grind
  rw [map_poly2,real_neg]
  have t:=Eval.poly2 z (-real (a+a)) (real (a*a+b*b))
  rwa [h] at t

/-- Factor stability follows solely from a nonzero quotient value at
rho, and from the fact that its complex zeros lift to zeros of the
actual determinant. -/
theorem RawFactorization.square (prim : Primitive A) (rp : 0<ρ)
    (v : Fin d→K) (vp : ∀j,0<v j) (ve : ∀z,ρ*PerronTraceEval.rowDot v (tr A z)=PerronTraceEval.rowDot v z)
    {f : Nat→K} (h : RawFactorization f) (notRoot : ¬Eval ρ f 0)
    (lift : ∀z : C K,Eval z (mapS f) 0→Eval z (mapS (det (logicalPresentation (K:=K) (ShortCycleTable.unit A)))) 0) :
    SquareFactorization ρ f := by
  have prim':=CommonHubPivotPreparation.transpose_primitive prim
  induction h with
  | one=>exact .one
  | linear a=>
    by_cases q:a=0
    · subst a;exact .linear 0 (by grind)
    have ex : ρ*a≠1 := by
      intro eq
      have e:=Eval.poly2 ρ (-a) 0
      have t:1+ρ*(-a+ρ*0)=0:=by grind
      rw [t] at e
      exact notRoot e
    have an : (real a:C K)≠0:=by intro he;have t:=congrArg C.re he;exact q t
    have iz : (real a:C K)⁻¹≠0:=by intro e;have t:=Field.mul_inv_cancel an;rw [e,mul_zero] at t;exact Field.zero_ne_one t
    obtain ⟨x,y,nz,ep⟩:=root_pair A (real a)⁻¹ iz (lift _ (linear_root q))
    rw [Field.inv_inv] at ep
    change PerronPrimitiveGap.EigenPair (PerronConeMax.row (tr A)) x y a 0 at ep
    rcases actual_gap prim' rp v vp ve ep nz with sm|bad
    · apply SquareFactorization.linear
      simpa only [zero_mul,add_zero] using sm
    · exact False.elim (ex bad.1)
  | conjugate a b bn=>
    let c : C K:=⟨a,b⟩
    have cn : c≠0:=by intro h;have t:=congrArg C.im h;exact bn t
    have iz : c⁻¹≠0:=by intro e;have t:=Field.mul_inv_cancel cn;rw[e,mul_zero] at t;exact Field.zero_ne_one t
    obtain ⟨x,y,nz,ep⟩:=root_pair A c⁻¹ iz (lift _ (quadratic_root a b bn))
    rw [Field.inv_inv] at ep
    change PerronPrimitiveGap.EigenPair (PerronConeMax.row (tr A)) x y a b at ep
    rcases actual_gap prim' rp v vp ve ep nz with sm|bad
    · exact .conjugate a b bn sm
    · exact False.elim (bn bad.2.1)
  | prod hp hq ihp ihq=>
    rename_i f g
    have fn : ¬Eval ρ f 0 := by
      intro r
      obtain ⟨c,e⟩:=hq.eval ρ
      apply notRoot
      have t:=r.mul e
      rwa [zero_mul] at t
    have gn : ¬Eval ρ g 0 := by
      intro r
      obtain ⟨c,e⟩:=hp.eval ρ
      apply notRoot
      have t:=e.mul r
      rwa [mul_zero] at t
    have fl (z : C K) (r : Eval z (mapS f) 0) : Eval z (mapS (det (logicalPresentation (K:=K) (ShortCycleTable.unit A)))) 0 := by
      obtain ⟨c,e⟩:=hq.evalComplex z
      have t:=r.mul e
      rw [zero_mul,←map_mul] at t
      exact lift z t
    have gl (z : C K) (r : Eval z (mapS g) 0) : Eval z (mapS (det (logicalPresentation (K:=K) (ShortCycleTable.unit A)))) 0 := by
      obtain ⟨c,e⟩:=hp.evalComplex z
      have t:=e.mul r
      rw [mul_zero,←map_mul] at t
      exact lift z t
    exact .prod (ihp fn fl) (ihq gn gl)

/-- Generic maximum principle on a normalized nonnegative eigencone;
this is a compact finite-dimensional semialgebraic box. -/
def ConeAttainment (K : Type) [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] : Prop :=
    ∀ d (A : Mat d d),Primitive A→∀ b : K,0≤b→(∀i,sum d (fun j=>(mult A i j:K))≤b)→
      ∃ lam : K,0≤lam∧Bounded A lam∧∀μ,0≤μ→μ≤b→Bounded A μ→μ≤lam

/-- A normalized nonzero finite real polynomial factors into real
linear and conjugate-complex quadratics. This is the ordinary
fundamental theorem of algebra in the reciprocal-root convention. -/
def FiniteFactorization (K : Type) [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] : Prop :=
    ∀ (r : K) (f : Nat→K) (c : K), Eval r f c→f 0=1→RawFactorization f

/-- The compiler's strict stable factor input from the two scalar
existence principles only. Both determinant-eigenpair correspondence
and exact simplicity are proved in the dependency chain. -/
theorem scalar_input (prim : Primitive A) (compact : ConeAttainment K) (factor : FiniteFactorization K) :
    ∃ (ρ t : K) (f : Nat→K),0<ρ∧ρ<t∧StableFactorization t f∧
      det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f := by
  obtain ⟨ρ,w,rp,wp,we⟩:=positive_eigen_of_simplex_max prim (compact d A prim)
  have prim':=CommonHubPivotPreparation.transpose_primitive prim
  obtain ⟨σ,v,sp,vp,ve⟩:=positive_eigen_of_simplex_max prim' (compact d (tr A) prim')
  have same:=transpose_same_root prim.1 rp sp w v wp vp we ve
  subst σ
  obtain ⟨f,c,eq,ev,nz⟩:=simple_det prim rp w v wp vp we ve
  have det0 : det (logicalPresentation (K:=K) (ShortCycleTable.unit A)) 0=1 :=
    SeriesBlockComparison.det_at_zero (logicalPresentation_normalized _)
  have f0 : f 0=1 := by
    rw [eq,normalized_eq (show ρ≠0 by grind),at_zero] at det0
    change (poly2 (-ρ⁻¹) 0) 0 * f 0=1 at det0
    unfold poly2 unit powerTerm at det0
    grind
  have h:=factor ρ f c ev f0
  have notRoot : ¬Eval ρ f 0 := fun r=>nz (ev.unique r)
  have lift (z : C K) (r : Eval z (mapS f) 0) : Eval z (mapS (det (logicalPresentation (K:=K) (ShortCycleTable.unit A)))) 0 := by
    rw [eq,normalized_eq (show ρ≠0 by grind),map_mul,map_poly2]
    have t:=(Eval.poly2 z (real (-ρ⁻¹)) (real (0:K))).mul r
    rwa [mul_zero] at t
  obtain ⟨t,rt,st⟩:=(h.square prim rp v vp ve notRoot lift).exterior rp
  exact ⟨ρ,t,f,rp,rt,st,eq⟩

#print axioms scalar_input
end SFTDimension.PerronRawFactors
