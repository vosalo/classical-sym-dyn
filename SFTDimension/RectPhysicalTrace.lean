import SFTDimension.RectPhysicalCompletion

/-!
Connection to the existing synchronized analytic trace. The analytic
right multiplier convention uses the inverse on presentations; this
module explicitly reverses the sign of each right monomial. Only
active roots can be transported by the fixed protected chart.
-/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open AnalyticRoots JointTracking
attribute [local instance] Semiring.natCast Ring.intCast
variable {d h : Nat}
variable {r : {x : Rat // 0≤x}}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

abbrev U := AnalyticMatrix.Unit Rat d r

theorem castMatrix_injective : Function.Injective (castMatrix (K:=Rat) (d:=d)) := by
  intro A B e
  funext i j n
  have t := congrFun (congrFun (congrFun e i) j) n
  exact Rat.intCast_inj.mp t

theorem cast_signed_root (i j : Fin d) (ne : i≠j) (k : Nat) (s : Bool) :
  castMatrix (K:=Rat) (I +ₘ sparse i j (atom (K:=Int) k s)) =
    (atomUnit (r:=r) i j ne k s).f := by
  rw [cast_add,cast_I,cast_sparse,cast_atom]
  rfl

theorem cast_signed_inverse (i j : Fin d) (ne : i≠j) (k : Nat) (s : Bool) :
  castMatrix (K:=Rat) (I +ₘ sparse i j (atom (K:=Int) k (!s))) =
    (atomUnit (r:=r) i j ne k s).g := by
  rw [cast_signed_root (r:=r) i j ne]
  change shear i j (atom (K:=Rat) k (!s)) = shear i j (fun n=>-atom k s n)
  congr 1; funext n; unfold atom; split <;> cases s <;> grind

/-- Every finite polynomial has an explicit common row-mass bound;
no analytic convergence assumption is needed on the graph charts. -/
theorem polynomial_mass {A : M Rat d} (rp : 0≤r.val) (p : Polynomial A) :
  ∃ b : Rat, 0≤b ∧ NormBound r.val b A := by
  obtain ⟨N,hN⟩ := p
  let b := IntegralRounding.sum d (fun i=>rowMass r.val A i N)
  have mass_tail (i j : Fin d) (k : Nat) : mass r.val (A i j) (N+k)=mass r.val (A i j) N := by
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold mass at *
      rw [Nat.add_succ,last,ih]
      simp [weight,hN i j (N+k) (by omega),IntegralRounding.magnitude]
      grind
  have m (i j : Fin d) (n : Nat) : mass r.val (A i j) n≤mass r.val (A i j) N := by
    by_cases hn : n≤N
    · exact mass_monotone rp _ hn
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N≤n by omega)
      rw [mass_tail]
      exact Rat.le_refl
  have nonneg (i : Fin d) : 0≤rowMass r.val A i N := by
    unfold rowMass
    have g := sum_mono (K:=Rat) (f:=fun _ : Fin d=>0)
      (g:=fun j=>mass r.val (A i j) N) (fun j=>mass_nonneg rp (A i j) N)
    rw [sum_zero _ (fun _=>rfl)] at g; exact g
  refine ⟨b,?_,?_⟩
  · have g := sum_mono (K:=Rat) (f:=fun _ : Fin d=>0)
      (g:=fun i=>rowMass r.val A i N) nonneg
    rw [sum_zero _ (fun _=>rfl)] at g; exact g
  · intro n i
    change rowMass r.val A i n ≤ b
    apply Rat.le_trans (sum_mono (fun j=>m i j n))
    change rowMass r.val A i N ≤ b
    unfold b
    rw [←sum_pick i (rowMass r.val A i N)]
    apply sum_mono
    intro j
    by_cases j_i : j=i
    · subst j; simp; exact Rat.le_refl
    · rw [if_neg j_i]; exact nonneg j

theorem cast_polynomial {A : M Int d} (p : Polynomial A) : Polynomial (castMatrix (K:=Rat) A) := by
  obtain ⟨N,hN⟩ := p
  exact ⟨N,fun i j n hn=>by unfold castMatrix castLabel; rw [hN i j n hn,Ring.intCast_zero]⟩

/-- The actual reserve data imply finiteness of the assigned departure
matrix. Finite support is therefore not an extra analytic requirement
when the departure assignments satisfy the copy layout. -/
theorem assigned_polynomial (L : CopyLayout d) (J : Layout d) {R : Counts d}
    (proj : J.proj=L.project) (res : J.Reserves R)
    (assigned : ∀ i j n, L.old j=false → R ⟨i,j,n⟩=0) : Polynomial (adjacency R) := by
  obtain ⟨N,hn⟩ := Split.finite J.proj R res.finite
  refine ⟨N+1,fun i j k hk=>?_⟩
  cases k with
  | zero => rfl
  | succ k =>
    change R ⟨i,j,k⟩=0
    cases e : L.old j
    · exact assigned i j k e
    · have eq : J.proj j = j := by rw [proj,L.retained j e]
      have find : Split.fine J.proj R ⟨i,j,k⟩=R ⟨i,j,k⟩ := by simp [Split.fine,eq]
      have gp := res.good ⟨i,j,k⟩
      by_cases pos : 0<R ⟨i,j,k⟩
      · let a : Letter (Split.fine J.proj R) := ⟨⟨i,j,k⟩,0,by rw [find]; exact pos⟩
        have le := hn a
        change (k:Int)+1≤(N:Int) at le
        omega
      · omega

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

/-- The concrete chart norm hypothesis is discharged by actual finite
departure data, before a precision or trace has been chosen. -/
theorem finite_chart_mass (rp : 0≤r.val) (poly : Polynomial V) :
  ∃ b : Rat, 0≤b ∧ H.ChartMass r.val b := by
  obtain ⟨x,xi,y,yi⟩ := H.poly_charts poly
  obtain ⟨a,ap,ha⟩ := polynomial_mass rp (cast_polynomial x)
  obtain ⟨b,bp,hb⟩ := polynomial_mass rp (cast_polynomial xi)
  obtain ⟨c,cp,hc⟩ := polynomial_mass rp (cast_polynomial y)
  obtain ⟨e,ep,he⟩ := polynomial_mass rp (cast_polynomial yi)
  exact ⟨a+b+c+e,by grind,⟨norm_mono ha (by grind),norm_mono hb (by grind),
    norm_mono hc (by grind),norm_mono he (by grind)⟩⟩

/-- The synchronized trace in active coordinates. It has exactly the
same endpoints, reference errors and chronological atom conventions as
`AnalyticJointError.Trace`. In contrast to arbitrary traces in the
physical rank, each atom explicitly certifies its active support. -/
def ActiveAtom (_H : ProtectedHub L T V) (a : Nat) (u : U (r:=r) (d:=d)) : Prop :=
  ∃ (i j : Fin d) (ne : i≠j) (k : Nat), a≤k ∧ T.Active i ∧ T.Active j ∧
    ∃ s : Bool, u=atomUnit i j ne k s

inductive ActiveTrace (H : ProtectedHub L T V) (F G : M Rat d) (a : Nat) (E : Rat) :
    U (r:=r) (d:=d) → U (r:=r) (d:=d) → Prop where
  | start : NormBound r.val E (F -ₘ G) → ActiveTrace H F G a E 1 1
  | move {u v u' v'} : ActiveTrace H F G a E u v → Atom (H.ActiveAtom a) u v u' v' →
      NormBound r.val E (AnalyticJointError.presentation F u' v' -ₘ G) →
      ActiveTrace H F G a E u' v'

theorem ActiveTrace.forget {F G : M Rat d} {E : Rat} {u v : U (r:=r) (d:=d)}
  (trace : H.ActiveTrace F G (2*h) E u v) : AnalyticJointError.Trace F G (2*h) E u v := by
  induction trace with
  | start m => exact .start m
  | move _ step z ih =>
    apply AnalyticJointError.Trace.move ih _ z
    cases step with
    | left h =>
      obtain ⟨i,j,ne,k,late,_,_,s,eq⟩ := h
      exact .left ⟨i,j,ne,k,late,s,eq⟩
    | right h =>
      obtain ⟨i,j,ne,k,late,_,_,s,eq⟩ := h
      exact .right ⟨i,j,ne,k,late,s,eq⟩

theorem LogicalRoute.trans {A B C : M Int d} {l t : List (M Int d)}
    (p : H.LogicalRoute h A B l) (q : H.LogicalRoute h B C t) :
    H.LogicalRoute h A C (l++t) := by
  induction p with
  | nil => exact q
  | left i j hi hj ne k late s _ ih => exact .left i j hi hj ne k late s (ih q)
  | right i j hi hj ne k late s _ ih => exact .right i j hi hj ne k late s (ih q)

/-- Active analytic traces construct literal integral logical routes.
The output contains every source vertex; its error and the endpoint
are transferred without approximation or a choice of rounding. -/
theorem ActiveTrace.logical {F G : M Int d} {E : Rat} {u v : U (r:=r) (d:=d)}
    (t : H.ActiveTrace (castMatrix F) (castMatrix G) (2*h) E u v) :
    ∃ A l, H.LogicalRoute h F A l ∧
      castMatrix A = AnalyticJointError.presentation (castMatrix F) u v ∧
      (∀ Z∈l, NormBound r.val E (castMatrix (Z -ₘ G))) := by
  induction t with
  | start _ => exact ⟨F,[],.nil _,(AnalyticJointError.presentation_one _).symm,fun _ e=>False.elim (List.not_mem_nil e)⟩
  | @move u v u' v' t step _ ih =>
    obtain ⟨A,l,path,e,bd⟩ := ih
    have now := (ActiveTrace.forget H t).vertex_error
    rw [←e,←cast_sub] at now
    cases step with
    | @left g hg =>
      obtain ⟨i,j,ne,k,late,hi,hj,s,rfl⟩ := hg
      let B := (I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ A
      refine ⟨B,l++[A],path.trans H (.left i j hi hj ne k (by omega) s (.nil _)),?_,?_⟩
      · unfold B AnalyticJointError.presentation
        rw [cast_comp,cast_signed_root (r:=r) i j ne,e]
        change (atomUnit (r:=r) i j ne k s).f ⊙ (u.f ⊙ (castMatrix F ⊙ v.g)) =
          ((atomUnit (r:=r) i j ne k s).f ⊙ u.f) ⊙ (castMatrix F ⊙ v.g)
        exact (mul_assocM ..).symm
      · intro Z hZ
        rcases List.mem_append.mp hZ with g|g
        · exact bd Z g
        · obtain rfl := List.mem_singleton.mp g; exact now
    | @right g hg =>
      obtain ⟨i,j,ne,k,late,hi,hj,s,rfl⟩ := hg
      let B := A ⊙ (I +ₘ sparse i j (atom (K:=Int) k (!s)))
      refine ⟨B,l++[A],path.trans H (.right i j hi hj ne k (by omega) (!s) (.nil _)),?_,?_⟩
      · unfold B AnalyticJointError.presentation
        rw [cast_comp,cast_signed_inverse (r:=r) i j ne,e]
        change (u.f ⊙ (castMatrix F ⊙ v.g)) ⊙ (atomUnit (r:=r) i j ne k s).g =
          u.f ⊙ (castMatrix F ⊙ (v.g ⊙ (atomUnit (r:=r) i j ne k s).g))
        simp only [mul_assocM]
      · intro Z hZ
        rcases List.mem_append.mp hZ with g|g
        · exact bd Z g
        · obtain rfl := List.mem_singleton.mp g; exact now

/-- The endpoint is exact, and the second uniform logical mass bound
comes for free from the bound on the reference presentation. -/
theorem ActiveTrace.logical_endpoint {F G : M Int d} {E c : Rat} {u v : U (r:=r) (d:=d)}
    (t : H.ActiveTrace (castMatrix F) (castMatrix G) (2*h) E u v)
    (target : AnalyticJointError.presentation (castMatrix F) u v = castMatrix G)
    (size : NormBound r.val c (castMatrix (K:=Rat) G)) :
    ∃ l, H.LogicalRoute h F G l ∧
      (∀ Z∈l, NormBound r.val (E+c) (castMatrix (K:=Rat) Z)) ∧
      (∀ Z∈l, NormBound r.val E (castMatrix (K:=Rat) (Z -ₘ G))) := by
  obtain ⟨A,l,path,e,bd⟩ := ActiveTrace.logical H t
  rw [target] at e
  have eq := castMatrix_injective e
  rw [eq] at path
  refine ⟨l,path,?_,bd⟩
  intro Z hz
  have x := norm_add r.property (bd Z hz) size
  rw [←cast_add] at x
  have ee : (Z -ₘ G) +ₘ G=Z := by
    funext i j n; simp [add,sub,neg]; omega
  rw [ee] at x
  exact x

end ProtectedHub
end SFTDimension.HubChart
