import SFTDimension.PerronConeMax

/-! Explicit bounded simplex witnessing the Perron maximum problem.
Only the generic closed-bounded finite-dimensional maximum principle,
not an unbounded optimization hypothesis, remains to be supplied. -/
namespace SFTDimension.PerronConeBox
open Lean.Grind Semiring Std Bipartite AnalyticMatrix
open IntegralRounding (sum sum_zero sum_pick sum_add power_nonneg)
open BridgeSpectral BridgeSpectral.Lin PerronTraceEval PerronConeMax
open CommonHubMatching CompatibleSupplierRadius
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {A : Mat d d}

def Simplex (x : Fin d→K) : Prop := (∀j,0≤x j) ∧ sum d x=1

theorem simplex_le {x : Fin d→K} (hx : Simplex x) (j : Fin d) : x j≤1 := by
  have t:=term_le_sum x hx.1 j
  rwa [hx.2] at t

theorem normalize {x : Fin d→K} (xn : ∀j,0≤x j) (xp : ∃j,0<x j) :
    ∃ c : K,0<c ∧ Simplex (fun j=>c*x j) := by
  obtain ⟨j,jp⟩:=xp
  have t := term_le_sum x xn j
  have sp : 0<sum d x := by grind
  let c:=(sum d x)⁻¹
  have cp : 0<c := Field.IsOrdered.inv_pos_iff.mpr sp
  refine ⟨c,cp,fun j=>OrderedRing.mul_nonneg (by grind) (xn j),?_⟩
  rw [sum_scalar_mul,CommSemiring.mul_comm,Field.mul_inv_cancel (by grind)]

theorem nonzero_of_simplex {x : Fin d→K} (xS : Simplex x) : ∃ j,0<x j := by
  apply Classical.byContradiction
  intro h
  have zero : ∀j,x j=0 := by
    intro j
    have no : ¬0<x j := fun e=>h ⟨j,e⟩
    have :=xS.1 j
    grind
  have t:=sum_zero x zero
  rw [xS.2] at t
  have h : (0:K)<1 := OrderedRing.zero_lt_one
  grind

def Bounded (A : Mat d d) (lam : K) : Prop :=
    ∃ x : Fin d→K,Simplex x ∧ ∀j,lam*x j≤row A x j

theorem bounded_iff (lam : K) : Bounded A lam↔PerronConeMax.Feasible A lam := by
  constructor
  · rintro ⟨x,hx,e⟩
    exact ⟨x,hx.1,nonzero_of_simplex hx,e⟩
  · rintro ⟨x,xn,xp,e⟩
    obtain ⟨c,cp,h⟩:=normalize xn xp
    refine ⟨_,h,?_⟩
    intro j
    rw [(row A : Lin K d d).scale]
    have t:=OrderedRing.mul_le_mul_of_nonneg_left (e j) (show 0≤c by grind)
    rw [show lam*(c*x j)=c*(lam*x j) by grind]
    exact t

/-- The maximum row sum bounds every feasible λ, including those
with a witness on the boundary of the nonnegative cone. -/
theorem feasible_bound {b lam : K} (h : PerronConeMax.Feasible A lam)
    (bd : ∀i,sum d (fun j=>(mult A i j:K))≤b) : lam≤b := by
  obtain ⟨x,xn,xp,e⟩:=h
  obtain ⟨j,jp⟩:=xp
  obtain ⟨i,im⟩:=finite_max x j
  have ip : 0<x i := by have :=im j;grind
  have le := SeriesInverse.sum_mono (f:=fun j=>(mult A i j:K)*x j)
    (g:=fun j=>(mult A i j:K)*x i)
    (fun j=>OrderedRing.mul_le_mul_of_nonneg_left (im j) OrderedRing.natCast_nonneg)
  rw [sum_mul_scalar,←row_entry] at le
  have le2 := OrderedRing.mul_le_mul_of_nonneg_right (bd i) (show 0≤x i by grind)
  by_cases q:lam≤b
  · exact q
  · have lt :=OrderedRing.mul_lt_mul_of_pos_right (show b<lam by grind) ip
    have :=e i
    grind

theorem zero_feasible (hd : 0<d) : PerronConeMax.Feasible (K:=K) A 0 := by
  exact ⟨fun _=>1,fun _=>by grind,⟨⟨0,hd⟩,OrderedRing.zero_lt_one⟩,fun j=>by
    rw [zero_mul];exact row_nonneg _ _ (fun _=>by grind) j⟩

/-- A nonnegative box [0,b] × [0,1]^d contains a normalized witness
for every nonnegative feasible λ. A maximizer on this box gives the
Perron maximum for the original unbounded cone. -/
theorem max_of_box {b lam : K} (ln : 0≤lam)
    (bd : ∀i,sum d (fun j=>(mult A i j:K))≤b)
    (h : Bounded A lam) (maximal : ∀μ,0≤μ→μ≤b→Bounded A μ→μ≤lam) :
    Maximum A lam := by
  refine ⟨(bounded_iff lam).mp h,?_⟩
  intro μ f
  by_cases q:0≤μ
  · exact maximal μ q (feasible_bound f bd) ((bounded_iff μ).mpr f)
  · grind

theorem row_bound_nonempty (hd : 0<d) : ∃ b : K,0≤b∧∀i,sum d (fun j=>(mult A i j:K))≤b := by
  obtain ⟨i,m⟩:=finite_max (fun i=>sum d (fun j=>(mult A i j:K))) ⟨0,hd⟩
  exact ⟨_,sum_nonneg _ (fun j=>OrderedRing.natCast_nonneg),m⟩

theorem positive_eigen_of_simplex_max (prim : Primitive A)
    (attains : ∀ b : K,0≤b→(∀i,sum d (fun j=>(mult A i j:K))≤b)→
      ∃ lam : K,0≤lam∧Bounded A lam∧∀μ,0≤μ→μ≤b→Bounded A μ→μ≤lam) :
    ∃ (ρ : K) (w : Fin d→K),0<ρ ∧ (∀i,0<w i) ∧
      ∀x,ρ*rowDot w (A x)=rowDot w x := by
  obtain ⟨b,bn,bd⟩:=row_bound_nonempty (K:=K) (A:=A) prim.1
  obtain ⟨lam,ln,h,m⟩:=attains b bn bd
  exact positive_eigen prim ⟨lam,max_of_box ln bd h m⟩

#print axioms positive_eigen_of_simplex_max
end SFTDimension.PerronConeBox
