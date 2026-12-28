import SFTDimension.PerronPrimitiveGap
import SFTDimension.PerronRootFactor

/-! From normalized primitive eigenpair dominance to actual squared
modulus bounds and absence of Perron Jordan chains. This isolates only
the determinant-root/eigenvector and algebraic factorization existence
facts, rather than assuming a spectral gap as black-box input. -/
namespace SFTDimension.PerronSimpleRoot
open Lean.Grind Semiring Std Bipartite AnalyticMatrix
open IntegralRounding (sum sum_zero sum_pick sum_add power_nonneg)
open BridgeSpectral PerronTraceEval PerronConeMax
open CommonHubMatching CompatibleSupplierRadius PerronSquareGap PerronPrimitiveGap
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {A : Mat d d} {ρ : K}

theorem normalize_pair (w : Fin d→K) (wp : ∀j,0<w j)
    {x y : Fin d→K} {a b : K} (ep : EigenPair (PerronConeMax.row A) x y a b) :
    EigenPair (normalizedOp A ρ w) (fun j=>x j*(w j)⁻¹) (fun j=>y j*(w j)⁻¹) (ρ*a) (ρ*b) := by
  have xe : (fun j=>w j*(x j*(w j)⁻¹))=x := by
    funext j
    have v:w j*(w j)⁻¹=1 := Field.mul_inv_cancel (by have :=wp j;grind)
    grind
  have ye : (fun j=>w j*(y j*(w j)⁻¹))=y := by
    funext j
    have v:w j*(w j)⁻¹=1 := Field.mul_inv_cancel (by have :=wp j;grind)
    grind
  constructor <;> intro i
  · change ρ*PerronConeMax.row A (fun j=>w j*(x j*(w j)⁻¹)) i*(w i)⁻¹=_
    rw [xe,ep.1];grind
  · change ρ*PerronConeMax.row A (fun j=>w j*(y j*(w j)⁻¹)) i*(w i)⁻¹=_
    rw [ye,ep.2];grind

theorem normalize_nonzero (w : Fin d→K) (wp : ∀j,0<w j)
    {x y : Fin d→K} (nz : ∃j,x j≠0∨y j≠0) :
    ∃j,x j*(w j)⁻¹≠0∨y j*(w j)⁻¹≠0 := by
  obtain ⟨j,h⟩:=nz
  have e : w j * (w j)⁻¹=1 := Field.mul_inv_cancel (by have :=wp j;grind)
  exact ⟨j,by grind⟩

/-- The strict squared-modulus bound in original eigenvalue coordinates.
The exceptional eigenpair consists of real multiples of w. -/
theorem actual_gap (prim : Primitive A) (rp : 0<ρ)
    (w : Fin d→K) (wp : ∀j,0<w j) (eig : ∀ z,ρ*rowDot w (A z)=rowDot w z)
    {x y : Fin d→K} {a b : K} (ep : EigenPair (PerronConeMax.row A) x y a b)
    (nz : ∃j,x j≠0∨y j≠0) :
    ρ*ρ*(a*a+b*b)<1 ∨ (ρ*a=1∧b=0∧∃ u v,∀j,x j=u*w j∧y j=v*w j) := by
  by_cases q:ρ*ρ*(a*a+b*b)<1
  · exact .inl q
  · have g := normalize_pair (ρ:=ρ) w wp ep
    have n := normalize_nonzero w wp nz
    have eq : sq (ρ*a) (ρ*b)=ρ*ρ*(a*a+b*b) := by unfold sq;grind
    obtain ⟨e1,e2,u,v,h⟩:=primitive_gap prim rp w wp eig g n (by rw [eq];grind)
    have ri : ρ*ρ⁻¹=1 := Field.mul_inv_cancel (by grind)
    have b0 : b=0 := by grind
    refine .inr ⟨e1,b0,u,v,fun j=>?_⟩
    have t : w j*(w j)⁻¹=1:=Field.mul_inv_cancel (by have :=wp j;grind)
    obtain ⟨f,g⟩:=h j
    exact ⟨by grind,by grind⟩

/-- A row-stochastic operator has no vector mapped to itself plus a
strictly positive constant: use the maximum coordinate. This does not
need strict positivity of all weights or Archimedean axioms. -/
theorem no_stochastic_chain {P : Fin d→Fin d→K} (hd : 0<d)
    (pn : ∀i j,0≤P i j) (ps : ∀i,sum d (P i)=1)
    (x : Fin d→K) {c : K} (cp : 0<c)
    (eq : ∀i,sum d (fun j=>P i j*x j)=x i+c) : False := by
  obtain ⟨i,im⟩:=finite_max x ⟨0,hd⟩
  have t:=SeriesInverse.sum_mono (f:=fun j=>P i j*x j)
    (g:=fun j=>P i j*x i) (fun j=>OrderedRing.mul_le_mul_of_nonneg_left (im j) (pn i j))
  rw [eq,sum_mul_scalar,ps i,one_mul] at t
  grind

/-- Perron cannot support a nontrivial Jordan chain of length two.
The input fixes scaled eigenvalue 1; the right hand side is the given
positive Perron vector. Rescaling any nonzero Perron eigenvector to
that vector and using geometric simplicity gives the usual exclusion. -/
theorem no_perron_chain (prim : Primitive A) (rp : 0<ρ)
    (w : Fin d→K) (wp : ∀j,0<w j) (eig : ∀ z,ρ*rowDot w (A z)=rowDot w z)
    (x : Fin d→K) (eq : ∀i,ρ*PerronConeMax.row A x i=x i+w i) : False := by
  let P:=weights A ρ w 1
  let y:=fun j=>x j*(w j)⁻¹
  have pn (i j : Fin d) : 0≤P i j :=
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (power_nonneg (by grind) _) OrderedRing.natCast_nonneg) (by have:=wp j;grind))
      (by have:=Field.IsOrdered.inv_pos_iff.mpr (wp i);grind)
  have ps:=weights_rowsum w wp eig 1
  have e (i : Fin d) : sum d (fun j=>P i j*y j)=y i+1 := by
    rw [←norm_pow_entries w wp]
    change ρ*PerronConeMax.row A (fun j=>w j*y j) i*(w i)⁻¹=_
    have xe : (fun j=>w j*y j)=x := by
      funext j
      dsimp [y]
      have v:w j*(w j)⁻¹=1:=Field.mul_inv_cancel (by have :=wp j;grind)
      grind
    rw [xe,eq]
    have t:w i*(w i)⁻¹=1:=Field.mul_inv_cancel (by have :=wp i;grind)
    dsimp [y];grind
  exact no_stochastic_chain prim.1 pn ps y OrderedRing.zero_lt_one e

#print axioms actual_gap
#print axioms no_perron_chain
end SFTDimension.PerronSimpleRoot
