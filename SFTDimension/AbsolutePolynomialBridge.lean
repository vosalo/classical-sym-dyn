import SFTDimension.RelativeMatrixDecision

/-! The exact algebraic absolute elementarity premise for the fixed
comparison rank. In particular no stable elementarity input and no
comparison-specific elementary word are hidden in the determinant test. -/
namespace SFTDimension.AbsolutePolynomialBridge
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison SeriesAdjugate AnalyticSpareBounds
open IntegralRounding (sum sum_zero sum_pick)
open LayerSymbol.Poly
open RelativeMatrixDecision FreePolynomialMatrix Whitehead PresentationModel
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

private theorem last_int (x : Nat→Int) (nz : x 0≠0) (N : Nat)
    (late : ∀ k, N≤k → x k=0) :
    ∃ n, x n≠0 ∧ ∀ k, n<k → x k=0 := by
  induction N with
  | zero => exact False.elim (nz (late 0 (by omega)))
  | succ N ih =>
    by_cases h : x N=0
    · exact ih (fun k hk=>by
        by_cases eq : k=N
        · rwa [eq]
        · exact late k (by omega))
    · exact ⟨N,h,fun k hk=>late k (by omega)⟩

private theorem leading_int (x y : Nat→Int) {n m : Nat}
    (a : ∀ k, n<k → x k=0) (b : ∀ k, m<k → y k=0) :
    SeriesInverse.mul x y (n+m)=x n*y m := by
  unfold SeriesInverse.mul total
  let i : Fin (n+m+1) := ⟨m,by omega⟩
  rw [←sum_pick i (x n*y m)]
  apply congrArg (sum (n+m+1))
  funext k
  change x (n+m-k.val)*y k.val = if k=i then x n*y m else 0
  by_cases eq : k=i
  · subst k; rw [if_pos rfl]; change x (n+m-m)*y m=_; rw [Nat.add_sub_cancel]
  · rw [if_neg eq]
    have ne : k.val≠m := fun t=>eq (Fin.ext t)
    by_cases lo : k.val<m
    · rw [a (n+m-k.val) (by omega),zero_mul]
    · rw [b k.val (by omega),mul_zero]

theorem scalar_unit_int {x y : Nat→Int} (hx : x 0=1)
    (fx : FiniteLabel x) (fy : FiniteLabel y) (inv : SeriesInverse.mul x y=SeriesInverse.unit Int) :
    x=SeriesInverse.unit Int := by
  have h0 := congrFun inv 0
  rw [at_zero,hx,one_mul,SeriesInverse.unit] at h0
  obtain ⟨N,nN⟩ := fx
  obtain ⟨M,mM⟩ := fy
  have nz : x 0≠0 := by omega
  have nz' : y 0≠0 := by omega
  obtain ⟨n,hn,na⟩ := last_int x nz N nN
  obtain ⟨m,hm,ma⟩ := last_int y nz' M mM
  have eq := congrFun inv (n+m)
  rw [leading_int x y na ma,SeriesInverse.unit] at eq
  have nm : n+m=0 := by
    by_cases e : n+m=0
    · exact e
    · rw [if_neg e] at eq
      rcases Int.mul_eq_zero.mp eq with E|E
      · exact False.elim (hn E)
      · exact False.elim (hm E)
  funext k
  unfold SeriesInverse.unit
  split
  · next e => rwa [e]
  · next e => apply na; omega

variable {d : Nat}

theorem determinant_unit_int {A B : SeriesDeterminant.Mat Int d} (a : DeepMatrix 1 A)
    (p : Polynomial A) (q : Polynomial B) (inv : compose A B=AnalyticMatrix.I) :
    det A=SeriesInverse.unit Int := by
  have eq := deep_mul a (show 0<1 by omega) B
  rw [inv,det_identity] at eq
  obtain ⟨N,hN⟩ := p
  obtain ⟨M,hM⟩ := q
  exact scalar_unit_int (det_at_zero a)
    ⟨(d+1)*(N+1),det_finite A (N+1) (by omega) (fun i j n hn=>hN _ _ _ (by omega))⟩
    ⟨(d+1)*(M+1),det_finite B (M+1) (by omega) (fun i j n hn=>hM _ _ _ (by omega))⟩ eq.symm

/-- Precisely SL_d(Z[t]) = E_d(Z[t]), stated in the finite support
coefficient model and monomial-root word language. This is an explicit
unproved algebraic input, not a comparison-specific normality premise. -/
def AbsoluteAtRank (d : Nat) : Prop :=
  ∀ A : SeriesDeterminant.Mat Int d, Polynomial A → det A=SeriesInverse.unit Int →
    ∃ x : W (Fin d), ∀ i j k, x.act (LayerSymbol.Poly.unit j) i k=A i j k

theorem read_det_int (A : Auto (Stream.M d)) (h : Whitehead.Delayed 1 A.f) :
    det (read A.f)=SeriesInverse.unit Int := by
  have deep : DeepMatrix 1 (read A.f) := by
    intro i j n hn
    rw [read_late (G:=Hom.ident _) (h (gen j)) i n hn,read_identity]
    by_cases ij : i=j <;> simp [AnalyticMatrix.I,identity,ij]
  have inv : compose (read A.f) (read A.g)=AnalyticMatrix.I := by
    rw [←read_comp,show A.f.comp A.g=Hom.ident (Stream.M d) from Comparison.hom_ext A.right,read_identity]
  exact determinant_unit_int deep (read_poly _) (read_poly _) inv

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : {x : K // 0≤x}}

theorem read_elementary (absolute : AbsoluteAtRank d) (A : Auto (Stream.M d))
    (h : Whitehead.Delayed 1 A.f) :
    ∃ x : W (Fin d), OrderedWordEndpoint.readW r x=readUnit A r := by
  obtain ⟨x,e⟩ := absolute _ (read_poly A.f) (read_det_int A h)
  refine ⟨x,?_⟩
  apply AnalyticMatrix.Unit.ext
  funext i j k
  rw [WeightedNormalCertificate.readW_coeff,e]
  rfl

theorem packet_elementary (absolute : AbsoluteAtRank d) (A : Auto (Stream.M d))
    (h : Whitehead.Delayed 1 A.f) (P : Packet d)
    (m : Matches P (readUnit A r)) :
    ∃ x,RelativeMatrixDecision.check P x=true :=
  elementary_of_unit P m (read_elementary absolute A h)

open Precision Interpolate CrossPresentationDefect StreamBalancedEndpoint WeightedComparisonUnits

/-- The actual left balanced comparison automatically satisfies the
constant-term and polynomial hypotheses of the absolute algebraic
theorem; only rank-specific SL=E is needed to extract its word. -/
theorem balanced_elementary {W X : Space} {P : Presentation (Stream.M d) W}
    {Q : Presentation (Stream.M d) X} {φ : Hom W X} {l : Nat}
    (b : Comparison P Q φ l) (hl : 1≤l)
    (absolute : AbsoluteAtRank (d+d)) :
    ∃ x : LayerSymbol.Poly.W (Fin (d+d)),
      OrderedWordEndpoint.readW r x=readUnit (packedAuto (pair b.L b.R.inv)) r := by
  apply read_elementary absolute
  apply packed_late
  intro z
  exact WeightedCrossLift.weakenCong hl (cong_pair (b.lateL z.1) (invDelay b.lateR z.2))

theorem balanced_packet_elementary {W X : Space} {P : Presentation (Stream.M d) W}
    {Q : Presentation (Stream.M d) X} {φ : Hom W X} {l : Nat}
    (b : Comparison P Q φ l) (hl : 1≤l)
    (absolute : AbsoluteAtRank (d+d)) (packet : Packet (d+d))
    (m : Matches packet (readUnit (packedAuto (pair b.L b.R.inv)) r)) :
    ∃ x,RelativeMatrixDecision.check packet x=true :=
  elementary_of_unit packet m (balanced_elementary b hl absolute)

#print axioms balanced_elementary
#print axioms balanced_packet_elementary
#print axioms determinant_unit_int
#print axioms read_det_int
#print axioms read_elementary
#print axioms packet_elementary
end SFTDimension.AbsolutePolynomialBridge
