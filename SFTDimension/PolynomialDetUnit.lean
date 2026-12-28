import SFTDimension.HubCofactor
namespace SFTDimension.PolynomialDetUnit
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate SeriesBlockComparison AnalyticSpareBounds
open IntegralRounding (sum sum_zero sum_pick)
variable {K : Type} [Field K]

theorem last_nonzero (x : Nat→K) (nz : x 0≠0) (N : Nat)
    (late : ∀ k, N≤k → x k=0) :
    ∃ n, x n≠0 ∧ ∀ k, n<k → x k=0 := by
  induction N with
  | zero => exact False.elim (nz (late 0 (by omega)))
  | succ N ih =>
    classical
    by_cases h : x N=0
    · exact ih (fun k hk=>by
        by_cases eq : k=N
        · rwa [eq]
        · exact late _ (by omega))
    · exact ⟨N,h,fun k hk=>late k (by omega)⟩

theorem leading_product (x y : Nat→K) {n m : Nat}
    (a : ∀ k, n<k → x k=0) (b : ∀ k, m<k → y k=0) :
    mul x y (n+m)=x n*y m := by
  unfold mul total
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

theorem scalar_unit {x y : Nat→K} (hx : x 0=1)
    (fx : FiniteLabel x) (fy : FiniteLabel y) (inv : mul x y=unit K) :
    x=unit K := by
  have h0 := congrFun inv 0
  rw [at_zero,hx,one_mul,unit] at h0
  obtain ⟨N,nN⟩ := fx
  obtain ⟨M,mM⟩ := fy
  have nz : x 0≠0 := by rw [hx]; grind
  have nz' : y 0≠0 := by rw [h0]; grind
  obtain ⟨n,hn,na⟩ := last_nonzero x nz N nN
  obtain ⟨m,hm,ma⟩ := last_nonzero y nz' M mM
  have eq := congrFun inv (n+m)
  rw [leading_product x y na ma,unit] at eq
  have nm : n+m=0 := by
    by_cases e : n+m=0
    · exact e
    · rw [if_neg e] at eq
      have z := congrArg (fun c=> (x n)⁻¹*c) eq
      change (x n)⁻¹*(x n*y m)=(x n)⁻¹*0 at z
      rw [←mul_assoc,Field.inv_mul_cancel hn,one_mul,mul_zero] at z
      exact False.elim (hm z)
  funext k
  unfold unit
  split
  · next e => rwa [e]
  · next e => apply na; omega

variable {d : Nat}

theorem determinant_unit {A B : M K d} (a : DeepMatrix 1 A)
    (p : Polynomial A) (q : Polynomial B) (inv : compose A B=I) :
    det A=unit K := by
  have eq := deep_mul a (show 0<1 by omega) B
  rw [inv,det_identity] at eq
  obtain ⟨N,hN⟩ := p
  obtain ⟨M,hM⟩ := q
  exact scalar_unit (det_at_zero a)
    ⟨(d+1)*(N+1),det_finite A (N+1) (by omega) (fun i j n hn=>hN _ _ _ (by omega))⟩
    ⟨(d+1)*(M+1),det_finite B (M+1) (by omega) (fun i j n hn=>hM _ _ _ (by omega))⟩ eq.symm

theorem determinant_comparison {F G U Ui V Vi : M K d}
    (g : DeepMatrix 1 G) (u : DeepMatrix 1 U) (v : DeepMatrix 1 V)
    (up : Polynomial U) (uip : Polynomial Ui) (vp : Polynomial V) (vip : Polynomial Vi)
    (ui : compose U Ui=I) (vi : compose V Vi=I)
    (link : compose U F=compose G V) :
    det F=det G := by
  have eU := determinant_unit u up uip ui
  have eV := determinant_unit v vp vip vi
  have e := congrArg det link
  rwa [deep_mul u (show 0<1 by omega),deep_mul g (show 0<1 by omega),eU,eV,unit_mul,mul_unit] at e

/-- At each precision, common based resolvent coefficients supply the
hub-deleted determinant required in the common-hub comparison. -/
theorem deleted_det_comparison {D N : Nat} {F G U Ui V Vi : M K (D+1)}
    (o p : Fin (D+1)) (f : DeepMatrix 1 F) (g : DeepMatrix 1 G)
    (u : DeepMatrix 1 U) (v : DeepMatrix 1 V)
    (up : Polynomial U) (uip : Polynomial Ui) (vp : Polynomial V) (vip : Polynomial Vi)
    (ui : compose U Ui=I) (vi : compose V Vi=I)
    (link : compose U F=compose G V)
    (based : ∀ n, n<N → HubCofactor.resolvent F o o n=HubCofactor.resolvent G p p n) :
    ∀ n, n<N → det (principalDelete F o) n=det (principalDelete G p) n := by
  have dets := determinant_comparison g u v up uip vp vip ui vi link
  have eq := HubCofactor.hub_cofactor_prefix o p f g (fun n _=>congrFun dets n) based
  rw [HubCofactor.cofactor_deleted f o,HubCofactor.cofactor_deleted g p] at eq
  exact eq

#print axioms deleted_det_comparison
#print axioms determinant_unit
#print axioms determinant_comparison
end SFTDimension.PolynomialDetUnit
