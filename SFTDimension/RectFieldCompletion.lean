import SFTDimension.RectPhysicalTrace
import SFTDimension.PerronComparisonTrace

/-! No rational-root hypothesis is needed by the physical compiler.
The route and all graph vertices are integral; the mass estimates may
be made directly in an Archimedean ordered coefficient field. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {r : {x : K // 0≤x}}
set_option linter.unusedSectionVars false
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

def supplyFieldWeight (J : Layout d) : K := (J.F.v:K)/(J.F.u:K)

theorem supplyFieldWeight_pos (J : Layout d) : 0<supplyFieldWeight (K:=K) J := by
  have p : (0:K)<(J.F.v:K) := by simpa only [Semiring.natCast_zero] using (OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 J.F.v J.F.pos)
  have q : (0:K)<(J.F.u:K) := by simpa only [Semiring.natCast_zero] using (OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 J.F.u (Nat.lt_trans J.F.pos J.F.rate))
  unfold supplyFieldWeight
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos p (Field.IsOrdered.inv_pos_iff.mpr q)

theorem supplyFieldWeight_lt (J : Layout d) : supplyFieldWeight (K:=K) J<1 := by
  have q : (0:K)<(J.F.u:K) := by simpa only [Semiring.natCast_zero] using (OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 J.F.u (Nat.lt_trans J.F.pos J.F.rate))
  have p : (J.F.v:K)<(J.F.u:K) := OrderedRing.natCast_lt_natCast_of_lt _ _ J.F.rate
  unfold supplyFieldWeight
  rw [Field.div_eq_mul_inv]
  have z := OrderedRing.mul_lt_mul_of_pos_right p (Field.IsOrdered.inv_pos_iff.mpr q)
  rw [Field.mul_inv_cancel (show (J.F.u:K)≠0 by grind)] at z
  exact z

theorem castMatrix_injective_field : Function.Injective (castMatrix (K:=K) (d:=d)) := by
  intro A B e
  funext i j n
  have z := congrFun (congrFun (congrFun e i) j) n
  change ((A i j n : Int):K)=((B i j n : Int):K) at z
  exact Int.le_antisymm (OrderedRing.le_of_intCast_le_intCast _ _ (by rw [z]; exact IsPreorder.le_refl _))
    (OrderedRing.le_of_intCast_le_intCast _ _ (by rw [z]; exact IsPreorder.le_refl _))

/-- Clearing the *positive integer denominator* transfers a mass bound
to the exact integral reserve inequality; no rational field descent
or decision about algebraic real coefficients is involved. -/
theorem close_of_field_norm (J : Layout d) {R : Counts d} {A : M Int d}
    (early : Early h (I -ₘ adjacency (J.table R)) A)
    (late : ∀ i : Edge d, J.bound 1 i < h)
    (size : NormBound (supplyFieldWeight (K:=K) J) 1
      (castMatrix (K:=K) (A -ₘ (I -ₘ adjacency (J.table R))))) :
    J.Close R (read_presentation A) := by
  intro i loss
  let n := i.extra+1
  have hn : h≤n := by
    apply Nat.le_of_not_gt
    intro t
    have e := early i.src i.dst n t
    have e' := congrArg (fun x : Int=>-x) e
    change read_presentation (I -ₘ adjacency (J.table R)) i = read_presentation A i at e'
    rw [read_table] at e'
    omega
  refine ⟨1,by have := late i; omega,?_⟩
  have rp : 0≤supplyFieldWeight (K:=K) J := Preorder.le_of_lt (supplyFieldWeight_pos J)
  have wt := AnalyticJointError.weighted_coefficient (r:=⟨supplyFieldWeight J,rp⟩) size i.src i.dst n
  change magnitude (((A -ₘ (I -ₘ adjacency (J.table R))) i.src i.dst (i.extra+1) : Int) : K)*
    (supplyFieldWeight (K:=K) J)^n ≤ 1 at wt
  rw [sub_coeff,read_table] at wt
  have m : (0:K) ≤ ((J.table R i - read_presentation A i : Int) : K) :=
    OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  rw [magnitude,if_pos m] at wt
  have up : (0:K)<(J.F.u:K) := by simpa only [Semiring.natCast_zero] using (OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 J.F.u (Nat.lt_trans J.F.pos J.F.rate))
  have uq := power_nonneg (Preorder.le_of_lt up) n
  have wt' := OrderedRing.mul_le_mul_of_nonneg_right wt uq
  have eq : supplyFieldWeight (K:=K) J ^ n * (J.F.u : K)^n = (J.F.v : K)^n := by
    rw [←CommSemiring.mul_pow]
    unfold supplyFieldWeight
    rw [Field.div_mul_cancel (show (J.F.u:K)≠0 by grind)]
  rw [mul_assoc,eq,one_mul] at wt'
  have wz : (((J.table R i-read_presentation A i:Int):K)*((J.F.v:K)^n)) ≤ (J.F.u:K)^n := wt'
  rw [CommSemiring.mul_comm] at wz
  simp only [Nat.one_mul]
  apply OrderedRing.le_of_intCast_le_intCast (R:=K)
  rw [Ring.intCast_mul]
  simpa only [Ring.intCast_pow, Ring.intCast_natCast, Semiring.natCast_pow] using wz

#print axioms close_of_field_norm
theorem polynomial_field_mass {A : M K d} (rp : 0≤r.val) (p : Polynomial A) :
  ∃ b : K, 0≤b ∧ NormBound r.val b A := by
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
      exact IsPreorder.le_refl _
  have nonneg (i : Fin d) : 0≤rowMass r.val A i N := by
    unfold rowMass
    have g := sum_mono (K:=K) (f:=fun _ : Fin d=>0)
      (g:=fun j=>mass r.val (A i j) N) (fun j=>mass_nonneg rp (A i j) N)
    rw [sum_zero _ (fun _=>rfl)] at g; exact g
  refine ⟨b,?_,?_⟩
  · have g := sum_mono (K:=K) (f:=fun _ : Fin d=>0)
      (g:=fun i=>rowMass r.val A i N) nonneg
    rw [sum_zero _ (fun _=>rfl)] at g; exact g
  · intro n i
    change rowMass r.val A i n ≤ b
    apply IsPreorder.le_trans _ _ _ (sum_mono (fun j=>m i j n))
    change rowMass r.val A i N ≤ b
    unfold b
    rw [←sum_pick i (rowMass r.val A i N)]
    apply sum_mono
    intro j
    by_cases j_i : j=i
    · subst j; simp; exact IsPreorder.le_refl _
    · rw [if_neg j_i]; exact nonneg j

theorem cast_field_polynomial {A : M Int d} (p : Polynomial A) : Polynomial (castMatrix (K:=K) A) := by
  obtain ⟨N,hN⟩ := p
  exact ⟨N,fun i j n hn=>by unfold castMatrix castLabel; rw [hN i j n hn,Ring.intCast_zero]⟩

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

/-- The concrete chart norm hypothesis is discharged by actual finite
departure data, before a precision or trace has been chosen. -/
theorem finite_field_chart_mass (rp : 0≤r.val) (poly : Polynomial V) :
  ∃ b : K, 0≤b ∧ H.ChartMass r.val b := by
  obtain ⟨x,xi,y,yi⟩ := H.poly_charts poly
  obtain ⟨a,ap,ha⟩ := polynomial_field_mass rp (cast_field_polynomial x)
  obtain ⟨b,bp,hb⟩ := polynomial_field_mass rp (cast_field_polynomial xi)
  obtain ⟨c,cp,hc⟩ := polynomial_field_mass rp (cast_field_polynomial y)
  obtain ⟨e,ep,he⟩ := polynomial_field_mass rp (cast_field_polynomial yi)
  exact ⟨a+b+c+e,by grind,⟨norm_mono ha (by grind),norm_mono hb (by grind),
    norm_mono hc (by grind),norm_mono he (by grind)⟩⟩

end ProtectedHub

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)
/-- The tolerances can be fixed from the chart and logical norm bounds,
strictly before the signed route, its length or its maximal degree is
known. The same choice works for every route at those bounds. -/
theorem choose_field_envelope (arch : Arch K) (J : Layout d) {b c : K} (bp : 0≤b) (cp : 0≤c) (N : Nat) :
  ∃ h : Nat, N≤h ∧ 0<h ∧ (∀ i : Edge d, J.bound 1 i < h) ∧
    ∃ e : K, 0<e ∧ H.envelope ((supplyFieldWeight (K:=K) J)) b c e h≤1 := by
  have p : 0≤b*b := OrderedRing.mul_nonneg bp bp
  obtain ⟨e,ep,eb⟩ := arch.small (1/2) (by grind : (0:K)<1/2) (b*b) p
  have t : 0≤b*c*b := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg bp cp) bp
  have s : 0≤15*(b*c*b) := OrderedRing.mul_nonneg (by grind) t
  obtain ⟨x,xp,xb⟩ := arch.small (1/2) (by grind : (0:K)<1/2) (15*(b*c*b)) s
  let δ := if x≤1 then x else 1
  have δp : 0<δ := by unfold δ; split <;> grind
  have δ1 : δ≤1 := by unfold δ; split <;> grind
  have δx : δ≤x := by unfold δ; split <;> grind
  have rp := Preorder.le_of_lt (supplyFieldWeight_pos (K:=K) J)
  obtain ⟨h,hh,dh⟩ := choose_split (K:=K) arch rp (supplyFieldWeight_lt (K:=K) J)
    (show 0≤b+b by grind) δp (max N (SupplyTolerance.degrees J+1))
  have nh : N≤h := Nat.le_trans (Nat.le_max_left _ _) hh
  have dh' : SupplyTolerance.degrees J+1≤h := Nat.le_trans (Nat.le_max_right _ _) hh
  refine ⟨h,nh,by omega,fun i=>Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (SupplyTolerance.degrees_bound J i)) dh',e,ep,?_⟩
  have it : H.tolerance ((supplyFieldWeight (K:=K) J)) b h≤δ := dh
  have itp : 0≤H.tolerance ((supplyFieldWeight (K:=K) J)) b h := OrderedRing.mul_nonneg (by grind) (power_nonneg rp h)
  have radb := rad_linear itp (IsPreorder.le_trans _ _ _ it δ1) 4
  have k : ((2:K)^4-1)=15 := by grind
  rw [k] at radb
  have r1 := OrderedRing.mul_le_mul_of_nonneg_right radb t
  have r2 := OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ it δx) s
  have r3 : rad (H.tolerance ((supplyFieldWeight (K:=K) J)) b h) 4*(b*c*b) ≤ 1/2 := by
    apply IsPreorder.le_trans _ _ _ r1
    have eq1 : 15*H.tolerance ((supplyFieldWeight (K:=K) J)) b h*(b*c*b)=
      (15*(b*c*b))*H.tolerance ((supplyFieldWeight (K:=K) J)) b h := by
      rw [mul_assoc,CommSemiring.mul_comm (H.tolerance ((supplyFieldWeight (K:=K) J)) b h),←mul_assoc]
    rw [eq1]
    exact IsPreorder.le_trans _ _ _ r2 xb
  unfold envelope
  have eq2 : b*e*b=(b*b)*e := by rw [mul_assoc,CommSemiring.mul_comm e,←mul_assoc]
  rw [eq2]
  have z := OrderedAdd.add_le_add eb r3
  exact IsPreorder.le_trans _ _ _ z (by grind)

/-- A fully concrete conditional positive completion. The target is
related by the very same chart as the source, not a second unrelated
basis change. The signed logical walk is the sole missing route input. -/
theorem field_completion {m n : Nat} {A0 : Mat m m} {B0 : Mat n n}
    {u : m≤d} {v' : n≤d} (J : Layout d) {R Q : Counts d}
    (proj : J.proj = L.project) (bridge : J.bridge=H.bridge)
    (src : Move (Rectangle.unit A0 u) (lab (J.old R)))
    (dst : Move (Rectangle.unit B0 v') (lab (J.old Q)))
    (a : J.Reserves R) (b : J.Reserves Q)
    (assignR : ∀ i j n, L.old j=false → R ⟨i,j,n⟩=0)
    (assignQ : ∀ i j n, L.old j=false → Q ⟨i,j,n⟩=0)
    (original : V=adjacency R)
    (moved : L.D (adjacency Q)=L.D V)
    (same : ∀ i : Edge d, i.src=J.s ∨ i.src=J.r → R i=Q i)
    (sameS : ∀ p q : Fin 4, V H.bridge.src (H.marked p)=V H.bridge.src (H.marked q))
    (sameR : ∀ p q : Fin 4, V H.bridge.dst (H.marked p)=V H.bridge.dst (H.marked q))
    (poly : Polynomial V)
    {c e D : K} (cp : 0≤c) (ep : 0≤e) (dp : 0≤D)
    (chart : H.ChartMass ((supplyFieldWeight (K:=K) J)) D)
    (late : ∀ i : Edge d, J.bound 1 i < h) (hh : 0<h)
    (envelope : H.envelope ((supplyFieldWeight (K:=K) J)) D c e h ≤ 1)
    {l : List (M Int d)}
    (route : H.LogicalRoute h (I -ₘ L.coarse V) (I -ₘ L.coarse (adjacency Q)) l)
    (size : ∀ Z∈l, NormBound ((supplyFieldWeight (K:=K) J)) c (castMatrix (K:=K) Z))
    (close : ∀ Z∈l, NormBound ((supplyFieldWeight (K:=K) J)) e (castMatrix (K:=K) (Z -ₘ (I -ₘ L.coarse V)))) :
    Topology.Conjugate A0 B0 := by
  have fst : H.frame (I -ₘ L.coarse V)=I -ₘ adjacency (J.table R) := by
    calc
      _ = H.frame (I -ₘ L.coarse (adjacency R)) := congrArg (fun X=>H.frame (I -ₘ L.coarse X)) original
      _ = _ := H.frame_table J proj bridge a assignR (congrArg (L.D (K:=Int)) original.symm)
  have lst := H.frame_table J proj bridge b assignQ moved
  have rp := Preorder.le_of_lt (supplyFieldWeight_pos (K:=K) J)
  obtain ⟨t,path,_,bd⟩ := H.lift_route route chart rp (Preorder.le_of_lt (supplyFieldWeight_lt (K:=K) J))
    dp cp ep poly (show SupplierRow H.bridge.src H.physical (H.frame (I -ₘ L.coarse V)) by rw [H.frame_start]; rfl)
    sameS sameR size close
  rw [fst,lst] at path
  have supplier : H.bridge.src=J.s := by rw [←bridge]; rfl
  have p := path.compare hh supplier (identity_zero (J.table R)) (read_table (J.table Q))
    (H:=J) (R:=R) (Q:=Q) (fun Z hz=>Or.inl (close_of_field_norm J (path.early_sources Z hz) late (by
      have x := bd Z hz; rw [fst] at x
      exact fun _ i=>IsPreorder.le_trans _ _ _ (x _ i) envelope)))
  rw [read_table] at p
  exact J.conjugate src dst a b same p

/-- Two-segment version for the situation after the low-precision
initial walk. The prefix provides its own (possibly unrelated) delay
and local reserve estimates. The high-precision output walks around
the target rather than the source. -/
theorem field_completion_from {m n : Nat} {A0 : Mat m m} {B0 : Mat n n}
    {u : m≤d} {v' : n≤d} (J : Layout d) {R Q : Counts d}
    (proj : J.proj = L.project) (bridge : J.bridge=H.bridge)
    (src : Move (Rectangle.unit A0 u) (lab (J.old R)))
    (dst : Move (Rectangle.unit B0 v') (lab (J.old Q)))
    (a : J.Reserves R) (b : J.Reserves Q)
    (assignQ : ∀ i j n, L.old j=false → Q ⟨i,j,n⟩=0)
    (original : V=adjacency R)
    (moved : L.D (adjacency Q)=L.D V)
    (same : ∀ i : Edge d, i.src=J.s ∨ i.src=J.r → R i=Q i)
    (sameS : ∀ p q : Fin 4, V H.bridge.src (H.marked p)=V H.bridge.src (H.marked q))
    (sameR : ∀ p q : Fin 4, V H.bridge.dst (H.marked p)=V H.bridge.dst (H.marked q))
    (poly : Polynomial V)
    {c e D : K} (cp : 0≤c) (ep : 0≤e) (dp : 0≤D)
    (chart : H.ChartMass ((supplyFieldWeight (K:=K) J)) D)
    (late : ∀ i : Edge d, J.bound 1 i < h) (hh : 0<h)
    (envelope : H.envelope ((supplyFieldWeight (K:=K) J)) D c e h ≤ 1)
    {X : M Int d} {l p : List (M Int d)} {initial : Nat}
    (assignR : ∀ i j n, L.old j=false → R ⟨i,j,n⟩=0)
    (h0 : 0<initial)
    (front : MatrixRoute H.bridge.src initial (I -ₘ adjacency (J.table R)) (H.frame X) p)
    (prefix_control : ∀ Z∈p, J.Close R (read_presentation Z) ∨ J.Close Q (read_presentation Z))
    (route : H.LogicalRoute h X (I -ₘ L.coarse (adjacency Q)) l)
    (size : ∀ Z∈l, NormBound ((supplyFieldWeight (K:=K) J)) c (castMatrix (K:=K) Z))
    (close : ∀ Z∈l, NormBound ((supplyFieldWeight (K:=K) J)) e
      (castMatrix (K:=K) (Z -ₘ (I -ₘ L.coarse (adjacency Q))))) :
    Topology.Conjugate A0 B0 := by
  have fst : H.frame (I -ₘ L.coarse V)=I -ₘ adjacency (J.table R) := by
    calc
      _ = H.frame (I -ₘ L.coarse (adjacency R)) := congrArg (fun X=>H.frame (I -ₘ L.coarse X)) original
      _ = _ := H.frame_table J proj bridge a assignR (congrArg (L.D (K:=Int)) original.symm)
  have lst := H.frame_table J proj bridge b assignQ moved
  have sr : SupplierRow H.bridge.src H.physical (H.frame X) := by
    rw [←H.frame_start, fst]; exact front.same
  have rp := Preorder.le_of_lt (supplyFieldWeight_pos (K:=K) J)
  obtain ⟨t,path,_,bd⟩ := H.lift_route route chart rp (Preorder.le_of_lt (supplyFieldWeight_lt (K:=K) J))
    dp cp ep poly sr sameS sameR size close
  rw [lst] at path
  have ids : ∀ i j, (H.frame X) i j 0=I i j 0 :=
    fun i j => (front.early i j 0 h0).symm.trans (identity_zero (J.table R) i j)
  have supplier : H.bridge.src=J.s := by rw [←bridge]; rfl
  have tail := path.compare hh supplier ids (read_table (J.table Q))
    (H:=J) (R:=R) (Q:=Q) (fun Z hz=>Or.inr (close_of_field_norm J (path.late_sources Z hz) late (by
      have x := bd Z hz; rw [lst] at x
      exact fun _ i=>IsPreorder.le_trans _ _ _ (x _ i) envelope)))
  have k := front.prepend h0 supplier (identity_zero (J.table R)) prefix_control tail
  rw [read_table] at k
  exact J.conjugate src dst a b same k

#print axioms field_completion
#print axioms field_completion_from
#print axioms finite_field_chart_mass
#print axioms choose_field_envelope
end ProtectedHub
end SFTDimension.HubChart
