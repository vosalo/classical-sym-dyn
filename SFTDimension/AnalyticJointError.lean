import SFTDimension.AnalyticPathSampling

/-! A synchronized concrete monomial walk with a uniform additive
presentation error. The initial matrix need not itself be invertible. -/
namespace SFTDimension.AnalyticJointError
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots LoopTracking
open SeriesInverse SeriesDeterminant LayerSymbol LayerSymbol.Laws JointTracking
open AnalyticPathSampling AnalyticSpareBounds AnalyticStableTrack
attribute [local instance] Semiring.natCast Ring.intCast
open IntegralRounding (magnitude)
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d a : Nat} {r : {x : K // 0≤x}} {δ c e : K}

/-- The two units act on opposite sides, with the right one inverted. -/
def presentation (F : M K d) (x y : Unit K d r) : M K d :=
  compose x.f (compose F y.g)

theorem presentation_one (F : M K d) : presentation (r:=r) F 1 1=F := by
  unfold presentation
  change compose I (compose F I)=F
  rw [left_id,right_id]

theorem presentation_mul (F : M K d) (x y u v : Unit K d r) :
    presentation F (x*u) (y*v)=presentation (presentation F u v) x y := by
  unfold presentation
  change compose (compose x.f u.f) (compose F (compose v.g y.g)) =
    compose x.f (compose (compose u.f (compose F v.g)) y.g)
  simp only [mul_assocM]

/-- Difference caused by jointly small relative multipliers. -/
theorem presentation_error {F : M K d} {x y : Unit K d r} {j : Nat}
    (dp : 0≤δ) (cn : 0≤c) (bound : NormBound r.val c F)
    (hx : SymBall δ j x) (hy : SymBall δ j y) :
    NormBound r.val ((rad δ j+rad δ j+rad δ j*rad δ j)*c)
      (sub (presentation F x y) F) := by
  let b := rad δ j
  have bn : 0≤b := rad_nonneg dp j
  have E : sub (presentation F x y) F =
      add (add (compose (sub x.f I) F) (compose F (sub y.g I)))
          (compose (sub x.f I) (compose F (sub y.g I))) := by
    unfold presentation
    simp only [mul_sub_left,mul_sub_right,left_id,right_id]
    funext i j n; simp only [add,sub,neg]; grind
  rw [E]
  have u := norm_mul r.property cn hx.1 bound
  have v := norm_mul r.property bn bound hy.2
  have w := norm_mul r.property (OrderedRing.mul_nonneg cn bn) hx.1 v
  have q := norm_add r.property (norm_add r.property u v) w
  exact norm_mono q (by grind)

theorem atom_ball {x : Unit K d r} (dp : 0≤δ) (rl : r.val≤1)
    (budget : r.val^a≤δ) (h : SignedAtom a x) : SymBall δ 1 x := by
  obtain ⟨i,j,ne,k,ak,s,rfl⟩ := h
  exact root_ball i j ne _ _ dp (OrderedWordEndpoint.atom_cheap rl budget ak s).2.2

theorem atom_poly {x : Unit K d r} (h : SignedAtom a x) : PolyUnit x := by
  obtain ⟨i,j,ne,k,ak,s,rfl⟩ := h
  apply root_polyUnit _ _ _ _ _ (OrderedWordEndpoint.atom_integral k s)
  exact ⟨k+1,fun n hn=>if_neg (by omega)⟩

theorem poly_presentation {F : M K d} (pf : Polynomial F) (pi : AllIntegral F)
    {x y : Unit K d r} (px : PolyUnit x) (py : PolyUnit y) :
    Polynomial (presentation F x y) ∧ AllIntegral (presentation F x y) :=
  ⟨finite_comp px.1 (finite_comp pf py.2.1),
    integral_compM px.2.2.1 (integral_compM pi py.2.2.2)⟩

/-- Every state after a permitted atom has an honest polynomial
presentation, provided it started with one. Bounds can be checked
along this inductively finite trace (not just at the endpoint). -/
inductive Trace (F H : M K d) (a : Nat) (E : K) :
    Unit K d r → Unit K d r → Prop where
  | start : NormBound r.val E (sub F H) → Trace F H a E 1 1
  | move {u v u' v' : Unit K d r} :
      Trace F H a E u v → Atom (SignedAtom a) u v u' v' →
      NormBound r.val E (sub (presentation F u' v') H) →
      Trace F H a E u' v'

theorem Trace.integral_units {F H : M K d} {u v : Unit K d r}
    {E : K} (h : Trace F H a E u v) : PolyUnit u ∧ PolyUnit v := by
  induction h with
  | start => exact ⟨PolyUnit.one,PolyUnit.one⟩
  | move _ step _ ih => cases step with
    | left h => exact ⟨(atom_poly h).mul ih.1, ih.2⟩
    | right h => exact ⟨ih.1,(atom_poly h).mul ih.2⟩

theorem Trace.vertex_error {F H : M K d} {u v : Unit K d r}
    {E : K} (h : Trace F H a E u v) :
    NormBound r.val E (sub (presentation F u v) H) := by
  cases h with
  | start z => rw [presentation_one]; exact z
  | move _ _ z => exact z


/-- Transfer a uniform bound on analytic presentations to polynomial
vertices. We measure the actual presentation by left multipliers u,v,
whereas L,R are the inverse reference paths. -/
theorem error_at {F H : M K d} {u v L R : Unit K d r} {j : Nat}
    (dp : 0<δ) (cn : 0≤c)
    (bound : NormBound r.val c (presentation F L⁻¹ R⁻¹))
    (near : NormBound r.val e (sub (presentation F L⁻¹ R⁻¹) H))
    (ul : RightNear (control δ dp) j L⁻¹ u)
    (vr : RightNear (control δ dp) j R⁻¹ v) :
    NormBound r.val (e+(rad δ j+rad δ j+rad δ j*rad δ j)*c)
      (sub (presentation F u v) H) := by
  let G := presentation F L⁻¹ R⁻¹
  have lu : u*L*L⁻¹=u := by rw [LayerSymbol.Laws.assoc,right_inv,LayerSymbol.Laws.mul_one]
  have rv : v*R*R⁻¹=v := by rw [LayerSymbol.Laws.assoc,right_inv,LayerSymbol.Laws.mul_one]
  have eq : presentation G (u*L) (v*R)=presentation F u v := by
    unfold G; rw [←presentation_mul,lu,rv]
  have hu : SymBall δ j (u*L) := by
    change SymBall δ j (u*L⁻¹⁻¹) at ul
    rwa [inv_inv] at ul
  have hv : SymBall δ j (v*R) := by
    change SymBall δ j (v*R⁻¹⁻¹) at vr
    rwa [inv_inv] at vr
  have t := presentation_error (Preorder.le_of_lt dp) cn bound hu hv
  rw [eq] at t
  have sumEq : sub (presentation F u v) H =
      add (sub (presentation F u v) G) (sub G H) := by
    funext i j n; simp only [add,sub,neg]; grind
  rw [sumEq]
  exact norm_mono (norm_add r.property t near) (by grind)

theorem RightNear.atom {j : Nat} {u L g : Unit K d r}
    (dp : 0<δ) (hx : RightNear (control δ dp) j L u)
    (hy : SymBall δ 1 g) :
    RightNear (control δ dp) (1+j) L (g*u) := by
  unfold LoopTracking.RightNear at *
  rw [LayerSymbol.Laws.assoc]
  exact (control δ dp).mul hy hx

/-- The synchronized trace is small at every vertex, not merely at
the chosen polygon samples. We charge one extra unit of radius so the
same estimate applies immediately after a move from its source sample.
No uniform bound on the individual multipliers is assumed. -/
theorem track_trace {F H : M K d} {k j n : Nat}
    {L R X Y : Nat → Unit K d r} {u v : Unit K d r}
    (dp : 0<δ) (rl : r.val≤1) (budget : r.val^a≤δ) (cn : 0≤c)
    (l : Track (control δ dp) (SignedAtom a) L n k j X u)
    (z : Track (control δ dp) (SignedAtom a) R n k j Y v)
    (l0 : L 0=1) (r0 : R 0=1)
    (size : ∀ i≤n, NormBound r.val c (presentation F (L i)⁻¹ (R i)⁻¹))
    (close : ∀ i≤n, NormBound r.val e (sub (presentation F (L i)⁻¹ (R i)⁻¹) H)) :
    Trace F H a (e+(rad δ (1+max k j)+rad δ (1+max k j)+
      rad δ (1+max k j)*rad δ (1+max k j))*c) u v := by
  let J := 1+max k j
  let E := e+(rad δ J+rad δ J+rad δ J*rad δ J)*c
  have bn := rad_nonneg (Preorder.le_of_lt dp) J
  have ec : e≤E := by
    unfold E; have := OrderedRing.mul_nonneg (show 0≤rad δ J*rad δ J by
      exact OrderedRing.mul_nonneg bn bn) cn
    have := OrderedRing.mul_nonneg bn cn
    grind
  have init : Trace (r:=r) F H a E 1 1 := by
    have h := close 0 (Nat.zero_le _)
    rw [l0,r0,←inv_unique (one_mul (1:Unit K d r)),presentation_one] at h
    exact .start (norm_mono h ec)
  apply serialize l z l0 r0 init
  intro i hi x y x' y' h atTime step
  obtain ⟨hl,hr⟩ := atTime
  have hl' : RightNear (control δ dp) J (L i)⁻¹ x :=
    (control δ dp).mono (by unfold J; omega) hl
  have hr' : RightNear (control δ dp) J (R i)⁻¹ y :=
    (control δ dp).mono (by unfold J; omega) hr
  apply Trace.move h step
  cases step with
  | left g =>
    exact error_at dp cn (size i hi) (close i hi)
      (RightNear.atom dp hl (atom_ball (Preorder.le_of_lt dp) rl budget g)) hr'
  | right g =>
    exact error_at dp cn (size i hi) (close i hi)
      hl' (RightNear.atom dp hr (atom_ball (Preorder.le_of_lt dp) rl budget g))


def stable_matrix (F : M K d) : M K (d+2) := appendSlot (appendSlot F)

theorem presentation_stable (F : M K d) (x y : Unit K d r) :
    presentation (stable_matrix F) (stable x) (stable y) =
      stable_matrix (presentation F x y) := by
  unfold presentation stable stable_matrix
  change compose (appendSlot (appendSlot x.f))
    (compose (appendSlot (appendSlot F)) (appendSlot (appendSlot y.g))) =
      appendSlot (appendSlot (compose x.f (compose F y.g)))
  simp only [appendSlot_compose]

open LayerSymbol.Poly

/-- Concrete high-path realization in the analytic polynomial matrix
group. The path data are in the original rank. Every state of the
actual synchronized trace has the same additive bound, measured in the
rank with two spares. Only polynomial integrality of F is needed to
turn every visited state into an integral polynomial presentation,
by Trace.integral_units and poly_presentation. -/
theorem common_exact_trace {b : Nat} {ε ε' δ' : K}
    (Fl : IntegralRounding.Floor K) (arch : Arch K)
    (P : OrderedScale.Params d a r.val ε δ)
    (Q : OrderedScale.Params d b r.val ε' δ')
    (dp : 0<δ) (ab : a+a≤b) (l : δ'≤δ) (short : δ'≤ε) (incl : ε'≤δ)
    (L R : UniformDeepPath d (b+b) r)
    (t : Triple (Fin (d+1)))
    (w z : W (Fin (d+1)))
    (hw : Rel (DelaySort.top b) false w 1) (hz : Rel (DelaySort.top b) false z 1)
    (ew : OrderedWordEndpoint.readW r w = L.value 1)
    (ez : OrderedWordEndpoint.readW r z = R.value 1)
    (F H : M K (d+1)) (c1 : 1≤c) (en : 0≤e)
    (size : ∀ s : K, 0≤s → s≤1 →
      NormBound r.val c (presentation F (L.value s)⁻¹ (R.value s)⁻¹))
    (close : ∀ s : K, 0≤s → s≤1 →
      NormBound r.val e (sub (presentation F (L.value s)⁻¹ (R.value s)⁻¹) H)) :
    let E := (d+1)*(d+1)+4*(d+1)
    let J := 1+max (1+max (4*E*1) 2) (1+1+E*1)
    Trace (stable_matrix F) (stable_matrix H) a
      (e+(rad δ J+rad δ J+rad δ J*rad δ J)*c)
      (stable (L.value 1))⁻¹ (stable (R.value 1))⁻¹ := by
  obtain ⟨m,X,Y,mp,tx,ty⟩ :=
    common_exact_tracks Fl arch P Q dp ab l short incl L R t w z hw hz ew ez
  have l0 : (stable ∘ sample L m) 0=1 := by
    change stable (sample L m 0)=1
    rw [sample_zero,stable_one]
  have r0 : (stable ∘ sample R m) 0=1 := by
    change stable (sample R m 0)=1
    rw [sample_zero,stable_one]
  have budget : r.val^a≤δ := by
    obtain ⟨b,c,bp,tiny,rc,bc,cheap,radle⟩ := P.edgeBounds
    have := OrderedScale.geometric_positive P.rp a
    grind
  have eq (i : Nat) :
      presentation (stable_matrix F) ((stable ∘ sample L m) i)⁻¹
        ((stable ∘ sample R m) i)⁻¹ =
      stable_matrix (presentation F (L.value (OrderedScale.time K m i))⁻¹
        (R.value (OrderedScale.time K m i))⁻¹) := by
    change presentation (stable_matrix F) (stable (sample L m i))⁻¹
      (stable (sample R m i))⁻¹ = _
    rw [←stable_inv,←stable_inv,presentation_stable]
    rfl
  apply track_trace dp (by have := P.rl; grind) budget (by grind : 0≤c) tx ty l0 r0
  · intro i hi
    rw [eq]
    exact appendSlot_norm c1 (appendSlot_norm c1
      (size _ (OrderedScale.time_nonneg _ _) (OrderedScale.time_le _ _)))
  · intro i hi
    rw [eq]
    exact appendSlot_sub_norm en (appendSlot_sub_norm en
      (close _ (OrderedScale.time_nonneg _ _) (OrderedScale.time_le _ _)))


theorem atom_deep {u : Unit K d r} (h : SignedAtom a u) : DeepMatrix a u.f := by
  obtain ⟨i,j,ne,k,ak,s,rfl⟩ := h
  intro l m n hn
  change shear i j (atom k s) l m n=_
  unfold shear add sparse
  have eq : atom (K:=K) k s n=0 := if_neg (by omega)
  rw [eq]
  unfold AnalyticMatrix.I identity
  split <;> split <;> grind

theorem Trace.deep_units {F H : M K d} {u v : Unit K d r}
    {E : K} (h : Trace F H a E u v) : DeepMatrix a u.f ∧ DeepMatrix a v.f := by
  induction h with
  | start =>
    constructor <;> intro i j n hn <;> change (AnalyticMatrix.I : M K d) i j n= _ <;> unfold AnalyticMatrix.I identity <;> split <;> rfl
  | move _ step _ ih => cases step with
    | left h => exact ⟨deep_comp (atom_deep h) ih.1, ih.2⟩
    | right h => exact ⟨ih.1,deep_comp (atom_deep h) ih.2⟩

theorem Trace.low_terms {F H : M K d} {u v : Unit K d r} {E : K}
    (h : Trace F H a E u v) : SeriesDeterminant.Delayed a (sub (presentation F u v) F) := by
  obtain ⟨hu,hv⟩ := h.deep_units
  have ui : ∀ i j n, n<a → u.f i j n=AnalyticMatrix.I i j n := by
    intro i j n hn; rw [hu i j n hn]; unfold AnalyticMatrix.I identity; split <;> rfl
  have vi : ∀ i j n, n<a → v.g i j n=AnalyticMatrix.I i j n := by
    intro i j n hn; rw [deep_inverse v hv i j n hn]; unfold AnalyticMatrix.I identity; split <;> rfl
  intro i j n hn
  have e : presentation F u v i j n=F i j n := by
    unfold presentation
    rw [comp_prefix_right ui _ _ _ hn,left_id,comp_prefix_left vi _ _ _ hn,right_id]
  unfold sub add neg
  rw [e]
  grind

/-- An explicit finite-step trace keeps all low coefficients unchanged
and all visited presentations integral polynomial. The two subconditions
are proved on each visited state by the preceding trace lemmas. -/
theorem Trace.table {F H : M K d} {u v : Unit K d r} {E : K}
    (pf : Polynomial F) (pi : AllIntegral F)
    (h : Trace F H a E u v) :
    Polynomial (presentation F u v) ∧ AllIntegral (presentation F u v) ∧
      SeriesDeterminant.Delayed a (sub (presentation F u v) F) ∧
      NormBound r.val E (sub (presentation F u v) H) :=
  ⟨(poly_presentation pf pi h.integral_units.1 h.integral_units.2).1,
   (poly_presentation pf pi h.integral_units.1 h.integral_units.2).2,
   h.low_terms,h.vertex_error⟩


theorem Trace.weaken {F H : M K d} {u v : Unit K d r} {E E' : K}
    (h : Trace F H a E u v) (le : E≤E') : Trace F H a E' u v := by
  induction h with
  | start h => exact .start (norm_mono h le)
  | move _ step h ih => exact .move ih step (norm_mono h le)

/-- Uniform choice of the high-depth threshold before the paths and
the polynomial certificates are given. This is the quantitative form
needed by the coefficient supply argument. -/
theorem uniform_exact_trace {η : K} (Fl : IntegralRounding.Floor K) (arch : Arch K)
    (a₀ : Nat) (rp : 0<r.val) (rl : r.val<1) (ep : 0<η)
    (c1 : 1≤c) :
    ∃ a b : Nat, a₀≤a ∧ a+a≤b ∧
      ∀ (L R : UniformDeepPath d (b+b) r)
        (_t : Triple (Fin (d+1)))
        (w z : W (Fin (d+1)))
        (_hw : Rel (DelaySort.top b) false w 1) (_hz : Rel (DelaySort.top b) false z 1)
        (_ew : OrderedWordEndpoint.readW r w = L.value 1)
        (_ez : OrderedWordEndpoint.readW r z = R.value 1)
        (F H : M K (d+1)) (e : K), 0≤e →
        (∀ s : K, 0≤s → s≤1 →
          NormBound r.val c (presentation F (L.value s)⁻¹ (R.value s)⁻¹)) →
        (∀ s : K, 0≤s → s≤1 →
          NormBound r.val e (sub (presentation F (L.value s)⁻¹ (R.value s)⁻¹) H)) →
        Trace (stable_matrix F) (stable_matrix H) a (e+η)
          (stable (L.value 1))⁻¹ (stable (R.value 1))⁻¹ := by
  let E := (d+1)*(d+1)+4*(d+1)
  let J := 1+max (1+max (4*E*1) 2) (1+1+E*1)
  obtain ⟨ζ,zp,zt⟩ := arch.small η ep (3*c) (by grind)
  let σ := if ζ≤1 then ζ else 1
  have sp : 0<σ := by unfold σ; split <;> grind
  have s1 : σ≤1 := by unfold σ; split <;> grind
  have sζ : σ≤ζ := by unfold σ; split <;> grind
  obtain ⟨a,ε,δ,b,ε',δ',ha,ab,tol,dp,df,short,l,incl,P,Q⟩ :=
    OrderedScale.nested_params arch d a₀ J rp rl sp
  refine ⟨a,b,ha,ab,fun L R t w z hw hz ew ez F H e en size close => ?_⟩
  have h := common_exact_trace Fl arch P Q dp ab l short incl L R t w z hw hz ew ez F H c1 en size close
  dsimp only at h
  change Trace (stable_matrix F) (stable_matrix H) a
    (e+(rad δ J+rad δ J+rad δ J*rad δ J)*c)
    (stable (L.value 1))⁻¹ (stable (R.value 1))⁻¹ at h
  have hn := rad_nonneg (Preorder.le_of_lt dp) J
  have h1 : rad δ J≤1 := IsPreorder.le_trans _ _ _ tol s1
  have hζ : rad δ J≤ζ := IsPreorder.le_trans _ _ _ tol sζ
  have hc : rad δ J*rad δ J≤rad δ J := by
    have := OrderedRing.mul_le_mul_of_nonneg_right h1 hn
    grind
  have hr : rad δ J+rad δ J+rad δ J*rad δ J≤3*ζ := by grind
  have tt := OrderedRing.mul_le_mul_of_nonneg_right hr (by grind : 0≤c)
  exact Trace.weaken h (by grind)


/-- List representation of the finite serialized pair walk, including
the starting and every ending pair. -/
inductive Sequence (a : Nat) : Unit K d r → Unit K d r →
    List (Unit K d r × Unit K d r) → Prop where
  | start : Sequence a 1 1 [(1,1)]
  | move {u v u' v' l} : Sequence a u v l →
      Atom (SignedAtom a) u v u' v' → Sequence a u' v' (l++[(u',v')])

theorem Trace.sequence {F H : M K d} {u v : Unit K d r} {E : K}
    (h : Trace F H a E u v) :
    ∃ l, Sequence a u v l ∧
      ∀ p ∈ l, Trace F H a E p.1 p.2 := by
  induction h with
  | start h => exact ⟨[(1,1)],.start,fun p hp=>by
      obtain rfl := List.mem_singleton.mp hp
      exact .start h⟩
  | move h step bd ih =>
    obtain ⟨l,s,hs⟩ := ih
    refine ⟨_,s.move step,?_⟩
    intro p hp; rcases List.mem_append.mp hp with g|g
    · exact hs p g
    · obtain rfl := List.mem_singleton.mp g
      exact .move h step bd

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem finite_common {P : A → M K d} (l : List A) (h : ∀ p ∈ l, Polynomial (P p)) :
    ∃ N, ∀ p∈l, ∀ i j n, N≤n → P p i j n=0 := by
  induction l with
  | nil => exact ⟨0,fun _ hp=>False.elim (List.not_mem_nil hp)⟩
  | cons p l ih =>
    obtain ⟨N,hN⟩ := h p List.mem_cons_self
    obtain ⟨M,hM⟩ := ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
    refine ⟨max N M,fun q hq i j n hn=>?_⟩
    rcases List.mem_cons.mp hq with rfl|u
    · exact hN _ _ _ (by omega)
    · exact hM q u _ _ _ (by omega)

theorem weighted_coefficient {F : M K d} {E : K}
    (h : NormBound r.val E F) (i j : Fin d) (n : Nat) :
    magnitude (F i j n)*r.val^n ≤ E := by
  change weight r.val (F i j) n≤E
  have wt : weight r.val (F i j) n≤mass r.val (F i j) (n+1) := by
    have ne := mass_nonneg r.property (F i j) n
    unfold mass at *
    rw [last]
    grind
  exact IsPreorder.le_trans _ _ _ wt (norm_entry h (n+1) i j)

/-- Supply may be stopped after a single finite degree, chosen only
after the actual trace. No uniform coefficient-degree bound is needed
for the analytic proof: this lemma makes the later choice of supply
cutoff explicit. Every coefficient deviation already obeys the fixed
mass-derived envelope. -/
theorem Trace.finite_supply_stop {F H : M K d} {u v : Unit K d r} {E : K}
    (pf : Polynomial F) (pi : AllIntegral F)
    (h : Trace F H a E u v) :
    ∃ l N, Sequence a u v l ∧
      ∀ p ∈ l, AllIntegral (presentation F p.1 p.2) ∧
        SeriesDeterminant.Delayed a (sub (presentation F p.1 p.2) F) ∧
        (∀ i j n, N≤n → presentation F p.1 p.2 i j n=0) ∧
        ∀ i j n, magnitude (sub (presentation F p.1 p.2) H i j n)*r.val^n≤E := by
  obtain ⟨l,ls,hl⟩ := h.sequence
  obtain ⟨N,hN⟩ := finite_common (P:=fun p=>presentation F p.1 p.2) l
    (fun p hp=>(hl p hp).table pf pi |>.1)
  refine ⟨l,N,ls,?_⟩
  intro p hp
  have g := (hl p hp).table pf pi
  exact ⟨g.2.1,g.2.2.1,hN p hp,weighted_coefficient g.2.2.2⟩

end SFTDimension.AnalyticJointError
