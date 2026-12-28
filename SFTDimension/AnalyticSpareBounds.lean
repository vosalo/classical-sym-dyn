import SFTDimension.AnalyticSparePolynomial
import SFTDimension.LoopCommutator

/-! Quantitative spare-coordinate walks for polynomial root conjugation. -/
namespace SFTDimension.AnalyticSpareBounds
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticRoots AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open LayerSymbol.Laws LoopTracking
open LayerSymbol (inv_unique inv_inv)
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    {d a : Nat} {r : {x : K // 0≤x}} {δ : K}

theorem finite_root_walk (i j : Fin d) (ne : i≠j) {x : Nat → K}
    (b : AnalyticRoots.RootBound r x) (dp : 0<δ) (c : Cheap a r.val δ x)
    (f : FiniteLabel x) :
    Walk (SignedAtom a) (SymBall δ 1) 1 (rootUnit i j ne x b : AnalyticMatrix.Unit K d r) := by
  obtain ⟨L,hL⟩ := f
  exact atom_walk i j ne dp c (atomize (N:=L) c.1 c.2.1 hL) b

theorem finite_root_walk_inv (i j : Fin d) (ne : i≠j) {x : Nat → K}
    (b : AnalyticRoots.RootBound r x) (dp : 0<δ) (c : Cheap a r.val δ x)
    (f : FiniteLabel x) :
    Walk (SignedAtom a) (SymBall δ 1) 1 ((rootUnit i j ne x b : AnalyticMatrix.Unit K d r)⁻¹) := by
  have n := c.negate
  rw [root_inverse i j ne x b (cheap_bound n)]
  exact finite_root_walk i j ne _ dp n (finite_neg f)

theorem walk_product {x y : AnalyticMatrix.Unit K d r} {m n : Nat} (dp : 0<δ)
    (p : Walk (SignedAtom a) (SymBall δ m) 1 x)
    (q : Walk (SignedAtom a) (SymBall δ n) 1 y) :
    Walk (SignedAtom a) (SymBall δ (m+n)) 1 (x*y) := by
  let C := control (r:=r) (d:=d) δ dp
  exact (p.weaken (fun _ h => C.mono (by omega) h)).trans
    (Walk.insert (C:=C) q p.end_ok)

theorem walk_list {F : Type} (q : F → AnalyticMatrix.Unit K d r)
    (dp : 0<δ) (l : List F)
    (h : ∀ i∈l, Walk (SignedAtom a) (SymBall δ 1) 1 (q i) ∧
      Walk (SignedAtom a) (SymBall δ 1) 1 ((q i)⁻¹)) :
    Walk (SignedAtom a) (SymBall δ l.length) 1 (l.foldr (fun i z => q i*z) 1) ∧
    Walk (SignedAtom a) (SymBall δ l.length) 1 ((l.foldr (fun i z => q i*z) 1)⁻¹) := by
  induction l with
  | nil =>
    have u : Walk (SignedAtom a) (SymBall δ 0) 1 (1:AnalyticMatrix.Unit K d r) :=
      .stay (control δ dp).one
    simpa only [List.foldr_nil,List.length_nil,←inv_unique (LayerSymbol.Laws.one_mul (1:AnalyticMatrix.Unit K d r))] using And.intro u u
  | cons i l ih =>
    obtain ⟨u,v⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    obtain ⟨b,c⟩ := h i List.mem_cons_self
    constructor
    · simpa only [List.foldr_cons,List.length_cons,Nat.add_comm] using walk_product dp b u
    · rw [List.foldr_cons,inv_mul,List.length_cons]
      exact walk_product dp v c

theorem colList_walks (s : Fin d) (x : Fin d → Nat → K) (dp : 0<δ)
    (b : ∀ i, AnalyticRoots.RootBound r (x i)) (c : ∀ i, Cheap a r.val δ (x i))
    (f : ∀ i, FiniteLabel (x i)) (l : List (Fin d)) :
    Walk (SignedAtom a) (SymBall δ l.length) 1 (colList s x b l) ∧
    Walk (SignedAtom a) (SymBall δ l.length) 1 ((colList s x b l)⁻¹) := by
  apply walk_list _ dp l
  intro i _
  by_cases e : i=s
  · rw [colTerm,dif_pos e,←inv_unique (LayerSymbol.Laws.one_mul (1:AnalyticMatrix.Unit K d r))]
    have t : Walk (SignedAtom a) (SymBall δ 1) 1 (1:AnalyticMatrix.Unit K d r) :=
      .stay ((control δ dp).mono (by omega) (control δ dp).one)
    exact ⟨t,t⟩
  · rw [colTerm,dif_neg e]
    exact ⟨finite_root_walk i s e _ dp (c i) (f i),finite_root_walk_inv i s e _ dp (c i) (f i)⟩

theorem rowList_walks (s : Fin d) (x : Fin d → Nat → K) (dp : 0<δ)
    (b : ∀ i, AnalyticRoots.RootBound r (x i)) (c : ∀ i, Cheap a r.val δ (x i))
    (f : ∀ i, FiniteLabel (x i)) (l : List (Fin d)) :
    Walk (SignedAtom a) (SymBall δ l.length) 1 (rowList s x b l) ∧
    Walk (SignedAtom a) (SymBall δ l.length) 1 ((rowList s x b l)⁻¹) := by
  apply walk_list _ dp l
  intro i _
  by_cases e : i=s
  · rw [rowTerm,dif_pos e,←inv_unique (LayerSymbol.Laws.one_mul (1:AnalyticMatrix.Unit K d r))]
    have t : Walk (SignedAtom a) (SymBall δ 1) 1 (1:AnalyticMatrix.Unit K d r) :=
      .stay ((control δ dp).mono (by omega) (control δ dp).one)
    exact ⟨t,t⟩
  · rw [rowTerm,dif_neg e]
    exact ⟨finite_root_walk s i (Ne.symm e) _ dp (c i) (f i),
      finite_root_walk_inv s i (Ne.symm e) _ dp (c i) (f i)⟩

private theorem nodup_finRange (d : Nat) : (List.finRange d).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem selected_all (x : Fin d → Nat → K) : selected (List.finRange d) x=x := by
  funext i n
  exact if_pos (List.mem_finRange i)

/-- The conjugate of one product-label root is exactly the commutator of
the transported column and row. Both expand into actual polynomial roots. -/
theorem root_conj_walk (P : AnalyticMatrix.Unit K d r) {i j s : Fin d}
    (ij : i≠j) (is : i≠s) (sj : s≠j) (fix : FixSlot P s)
    (x y : Nat → K) (bx : AnalyticRoots.RootBound r x) (byy : AnalyticRoots.RootBound r y)
    (dp : 0<δ)
    (hc : ∀ k, Cheap a r.val δ (mul (P.f k i) x))
    (hr : ∀ k, Cheap a r.val δ (mul y (P.g j k)))
    (fc : ∀ k, FiniteLabel (mul (P.f k i) x))
    (fr : ∀ k, FiniteLabel (mul y (P.g j k))) :
    Walk (SignedAtom a) (SymBall δ (4*d)) 1
      (P*rootUnit i j ij (mul x y) (root_product_bound bx byy)*P⁻¹) := by
  let u := colList s (fun k => mul (P.f k i) x) (fun k => cheap_bound (hc k)) (List.finRange d)
  let v := rowList s (fun k => mul y (P.g j k)) (fun k => cheap_bound (hr k)) (List.finRange d)
  have ue : u = P*rootUnit i s is x bx*P⁻¹ := by
    apply AnalyticMatrix.Unit.ext
    unfold u
    rw [colList_matrix _ _ _ (upper_spare_zero P is fix x) _ (nodup_finRange d),
      selected_all,conjugate_column P is x bx fix]
  have ve : v = P*rootUnit s j sj y byy*P⁻¹ := by
    apply AnalyticMatrix.Unit.ext
    unfold v
    rw [rowList_matrix _ _ _ (lower_spare_zero P sj fix y) _ (nodup_finRange d),
      selected_all,conjugate_row P sj y byy fix]
  have eq : LayerSymbol.bracket u v =
      P*rootUnit i j ij (mul x y) (root_product_bound bx byy)*P⁻¹ := by
    rw [ue,ve,←root_steinberg i j s ij is sj x y bx byy]
    simp only [LayerSymbol.bracket,inv_mul,inv_inv,LayerSymbol.Laws.assoc,←LayerSymbol.Laws.assoc P⁻¹ P,left_inv,LayerSymbol.Laws.one_mul]
  obtain ⟨pu,qu⟩ := colList_walks s _ dp (fun k => cheap_bound (hc k)) hc fc (List.finRange d)
  obtain ⟨pv,qv⟩ := rowList_walks s _ dp (fun k => cheap_bound (hr k)) hr fr (List.finRange d)
  change Walk (SignedAtom a) (SymBall δ _) 1 u at pu
  change Walk (SignedAtom a) (SymBall δ _) 1 u⁻¹ at qu
  change Walk (SignedAtom a) (SymBall δ _) 1 v at pv
  change Walk (SignedAtom a) (SymBall δ _) 1 v⁻¹ at qv
  rw [List.length_finRange] at pu qu pv qv
  rw [←eq,LayerSymbol.bracket]
  have walk := walk_product dp (walk_product dp (walk_product dp pu pv) qu) qv
  rwa [show d+d+d+d=4*d by omega] at walk

/-- A product of two scalar bounded labels has the product bound, with
no coefficient-size or degree hypothesis. -/
theorem label_mass_product {x y : Nat → K} {b c : K}
    (bp : 0≤b) (_cp : 0≤c) (hx : ∀ n, mass r.val x n≤b)
    (hy : ∀ n, mass r.val y n≤c) :
    ∀ n, mass r.val (mul x y) n≤b*c := by
  intro n
  exact IsPreorder.le_trans _ _ _ (scalar_product r.property x y n)
    (IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right (hx n) (mass_nonneg r.property y n))
      (OrderedRing.mul_le_mul_of_nonneg_left (hy n) bp))

/-- The fixed monomial splitting. The original label is delayed by at
least J+a; J can be chosen once before a family of shrinking roots. -/
theorem fixed_split_walk (P : AnalyticMatrix.Unit K d r) {i j s : Fin d}
    (ij : i≠j) (is : i≠s) (sj : s≠j) (p : PolyFixed s P)
    (z : Nat → K) (bz : AnalyticRoots.RootBound r z) (iz : Integral z)
    (fz : FiniteLabel z) (J : Nat) (ja : a≤J) (hz : Delay (J+a) z)
    {B c : K} (bp : 0≤B) (cp : 0≤c) (dp : 0<δ)
    (pf : NormBound r.val B P.f) (pg : NormBound r.val B P.g)
    (bJ : B*r.val^J≤δ) (bc : B*c≤δ)
    (mz : ∀ n, mass r.val (dropTerm J z) n≤c) :
    Walk (SignedAtom a) (SymBall δ (4*d)) 1 (P*rootUnit i j ij z bz*P⁻¹) := by
  let x := powerTerm K J
  let y := dropTerm J z
  have bx : AnalyticRoots.RootBound r x :=
    ⟨r.val^J,power_nonneg r.property _,powerTerm_mass r.property _⟩
  have byy : AnalyticRoots.RootBound r y := ⟨c,cp,mz⟩
  have dx : Delay a x := fun k hk => powerTerm_delay K J k (by omega)
  have dy : Delay a y := fun k hk => hz _ (by omega)
  have ix : Integral x := powerTerm_integral K J
  have iy : Integral y := fun k => iz (J+k)
  have hp := p.1
  have hc : ∀ k, Cheap a r.val δ (mul (P.f k i) x) := by
    intro k
    refine ⟨?_,integral_product (hp.2.2.1 k i) ix,?_⟩
    · rw [SeriesInverse.comm]; exact delayed_mul dx _
    · intro n
      exact IsPreorder.le_trans _ _ _
        (label_mass_product bp (power_nonneg r.property J) (fun n => norm_entry pf n k i)
          (powerTerm_mass r.property J) n) bJ
  have hy : ∀ k, Cheap a r.val δ (mul y (P.g j k)) := by
    intro k
    refine ⟨delayed_mul dy _,integral_product iy (hp.2.2.2 j k),?_⟩
    intro n
    exact IsPreorder.le_trans _ _ _
      (label_mass_product cp bp mz (fun n => norm_entry pg n j k) n) (by grind)
  have fc : ∀ k, FiniteLabel (mul (P.f k i) x) := by
    intro k; obtain ⟨L,hL⟩ := hp.1
    exact finite_mul ⟨L,hL k i⟩ (finite_power J)
  have fr : ∀ k, FiniteLabel (mul y (P.g j k)) := by
    intro k; obtain ⟨L,hL⟩ := hp.2.1
    exact finite_mul (finite_drop fz J) ⟨L,hL j k⟩
  have e : mul x y=z := powerTerm_drop (fun n hn => hz n (by omega))
  have same : rootUnit i j ij (mul x y) (root_product_bound bx byy) =
      rootUnit i j ij z bz := by apply AnalyticMatrix.Unit.ext; change shear i j (mul x y)=shear i j z; rw [e]
  have t := root_conj_walk P ij is sj p.2 x y bx byy dp hc hy fc fr
  rwa [same] at t

omit [DecidableLE K] in
/-- Decreasing powers on the closed interval. -/
theorem pow_antitone {q : K} (qp : 0≤q) (q1 : q≤1) {n m : Nat} (nm : n≤m) :
    q^m≤q^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le nm
  rw [pow_add]
  have e := OrderedRing.mul_le_mul_of_nonneg_left (power_le_one qp q1 k) (power_nonneg qp n)
  rwa [Semiring.mul_one] at e

omit [DecidableLE K] in
/-- Archimedean decay, without completeness or a real logarithm. -/
theorem choose_split (arch : Arch K) {q B : K} (qp : 0≤q) (q1 : q<1) (bp : 0≤B)
    (dp : 0<δ) (a : Nat) : ∃ J, a≤J ∧ B*q^J≤δ := by
  let s := fun n : Nat => B-B*q^n
  have bound : ∀ n, s n≤B := by
    intro n; have := OrderedRing.mul_nonneg bp (power_nonneg qp n); unfold s; grind
  have tol : 0<δ*(1-q) := OrderedRing.mul_pos dp (by grind)
  obtain ⟨N,hN⟩ := monotone_tails arch s bound _ tol
  let J := max a N
  refine ⟨J,by unfold J; omega,?_⟩
  have t := hN (J+1) (by unfold J; omega)
  have cmp := OrderedRing.mul_le_mul_of_nonneg_left
    (pow_antitone qp (by grind) (show N≤J by unfold J; omega)) bp
  have mn : s N≤s J := by unfold s; grind
  have sm : s (J+1)-s J≤δ*(1-q) := by grind
  have e : s (J+1)-s J=B*q^J*(1-q) := by unfold s; rw [pow_succ]; grind
  rw [e] at sm
  apply Classical.byContradiction
  intro contra
  have bad := OrderedRing.mul_lt_mul_of_pos_right (show δ<B*q^J by grind) (show 0<1-q by grind)
  grind

/-- The absolute coefficient mass bounds follow from the matrix norm of
a root even if the pair of positions is allowed to vary. -/
theorem root_mass_from_norm {i j : Fin d} (ne : i≠j) {x : Nat → K}
    (b : AnalyticRoots.RootBound r x) {c : K}
    (h : NormBound r.val c (sub (rootUnit i j ne x b : AnalyticMatrix.Unit K d r).f I)) :
    ∀ n, mass r.val x n≤c := by
  change NormBound r.val c (sub (shear i j x) I) at h
  rw [shear_deviation] at h
  have e : sparse i j x i j=x := by funext n; simp [sparse]
  intro n
  have t := norm_entry h n i j
  rwa [e] at t

omit [DecidableLE K] in
theorem rad_linear {e : K} (ep : 0≤e) (e1 : e≤1) (m : Nat) :
    rad e m≤((2:K)^m-1)*e := by
  induction m with
  | zero => unfold rad; rw [pow_zero,pow_zero]; grind
  | succ m ih =>
    have re : rad e 1=e := by unfold rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
    rw [rad_add,re,pow_succ]
    have h := OrderedRing.mul_le_mul_of_nonneg_left e1 (rad_nonneg ep m)
    rw [Semiring.mul_one] at h
    have le := OrderedAdd.add_le_add (OrderedAdd.add_le_add ih (IsPreorder.le_refl e))
      (IsPreorder.le_trans _ _ _ h ih)
    have ee : ((2:K)^m-1)*e+e+((2:K)^m-1)*e=((2:K)^m*2-1)*e := by grind
    rwa [ee] at le

omit [DecidableLE K] in
/-- Reduce the scalar step size so that any fixed geometric radius fits
inside an arbitrarily prescribed scalar ball. -/
theorem smaller_radius (arch : Arch K) (dp : 0<δ) (m : Nat) :
    ∃ e : K, 0<e ∧ rad e m≤δ := by
  classical
  let b := if δ≤1 then δ else 1
  have hp : 0<b := by unfold b; split <;> grind
  have b1 : b≤1 := by unfold b; split <;> grind
  have bd : b≤δ := by unfold b; split <;> grind
  have exp : 1≤(2:K)^m := by
    induction m with
    | zero => rw [pow_zero]; exact IsPreorder.le_refl _
    | succ m ih =>
      rw [pow_succ]
      have h := OrderedRing.mul_le_mul_of_nonneg_right ih (show (0:K)≤2 by grind)
      rw [Semiring.one_mul] at h
      grind
  obtain ⟨e,ep,h⟩ := arch.small b hp ((2:K)^m) (by grind)
  have ex := OrderedRing.mul_le_mul_of_nonneg_right exp (show 0≤e by grind)
  rw [Semiring.one_mul] at ex
  have e1 : e≤1 := by grind
  have t := rad_linear (by grind : 0≤e) e1 m
  have h' := OrderedRing.mul_le_mul_of_nonneg_right (show (2:K)^m-1≤(2:K)^m by grind) (by grind : 0≤e)
  exact ⟨e,ep,by grind⟩

/-- The nonzero integer coefficients are discretely separated in any
ordered coefficient ring; no scalar field realization is needed. -/
theorem int_magnitude_ge_one_generic (z : Int) (ne : z≠0) :
    (1:K)≤magnitude (z:K) := by
  by_cases hz : 0≤z
  · have hq : (0:K)≤(z:K) := OrderedRing.nonneg_intCast_of_nonneg z hz
    unfold magnitude
    rw [if_pos hq]
    have t := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (z-1) (by omega)
    rw [Ring.intCast_sub,Ring.intCast_one] at t
    grind
  · have hp : (0:K)≤((-z:Int):K) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
    rw [←mag_neg,←Ring.intCast_neg]
    unfold magnitude
    rw [if_pos hp]
    have t := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (-z-1) (by omega)
    rw [Ring.intCast_sub,Ring.intCast_one] at t
    grind

theorem integral_delayed_of_small_generic {x : Nat → K} {b : K} {L : Nat}
    (lt : r.val≤1) (ix : Integral x) (small : b<r.val^L)
    (h : ∀ n, mass r.val x n≤b) : Delay L x := by
  intro k hk
  by_cases eq : x k=0
  · exact eq
  · obtain ⟨z,hz⟩ := ix k
    have ne : z≠0 := by
      intro ez
      apply eq
      rw [hz,ez,Ring.intCast_zero]
    have mag : 1≤magnitude (x k) := by rw [hz]; exact int_magnitude_ge_one_generic z ne
    have low := OrderedRing.mul_le_mul_of_nonneg_right mag (power_nonneg r.property k)
    rw [Semiring.one_mul] at low
    change r.val^k≤weight r.val x k at low
    have power : r.val^L≤r.val^k := pow_antitone r.property lt (by omega)
    have wt : weight r.val x k≤mass r.val x (k+1) := by
      have ne := mass_nonneg r.property x k
      unfold mass at *
      rw [last]
      grind
    have upper := h (k+1)
    grind

omit [DecidableLE K] [LawfulOrderLT K] in
theorem pos_pow {q : K} (qp : 0<q) (n : Nat) : 0<q^n := by
  induction n with
  | zero => rw [pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih => rw [pow_succ]; exact OrderedRing.mul_pos ih qp

/-- Archimedean ordered coefficient rings suffice for the shrinking
root estimate, including ordered fields carrying irrational scalars.
No inverse, floor operation or scalar completeness is used here. -/
theorem polynomial_root_bound_generic (arch : Arch K) (s : Fin d) (a : Nat) (dp : 0<δ)
    (rp : 0<r.val) (lt : r.val<1) :
    Commutator.RootBound (control (r:=r) (d:=d) δ dp) (SignedAtom a)
      (PolyFixed s) (PolynomialRoot s) (4*d) := by
  intro P X hp hx
  obtain ⟨⟨Q,hQ⟩,hpoly⟩ := hp
  obtain ⟨b,hb,hf,hg⟩ := Q.bounded
  let B := b+1
  have Bp : 0≤B := by unfold B; grind
  have hPf := Approaches.bounded r.property hQ.1 hf
  have hPg := Approaches.bounded r.property hQ.2 hg
  obtain ⟨J,ja,bJ⟩ := choose_split arch r.property lt Bp dp a
  obtain ⟨c,cp,bc⟩ := arch.small δ dp B Bp
  have cutp : 0<r.val^J*c := OrderedRing.mul_pos (pos_pow rp J) cp
  obtain ⟨e,ep,el⟩ := arch.small (r.val^(J+a)) (pos_pow rp _) 2 (by grind)
  have elt : e<r.val^(J+a) := by grind
  have onep : (0:K)≤1 := OrderedRing.zero_le_one
  have hT := hx.1.1 (r.val^J*c) cutp 1 onep
  have hD := hx.1.1 e ep 1 onep
  apply ((((hPf.both hPg).both hpoly).both hx.2).both (hT.both hD)).imp
  rintro N ⟨⟨⟨⟨pF,pG⟩,pPoly⟩,rRoot⟩,⟨⟨t,tpos,tbound,tle⟩,u,upos,ubound,ule⟩⟩
  obtain ⟨i,j,ne,is,js,z,bz,iz,fz,eq⟩ := rRoot
  have tb : NormBound r.val t (sub (rootUnit i j ne z bz).f I) := by
    change NormBound r.val t (sub (X N).f I) at tbound
    rwa [eq] at tbound
  have ub : NormBound r.val u (sub (rootUnit i j ne z bz).f I) := by
    change NormBound r.val u (sub (X N).f I) at ubound
    rwa [eq] at ubound
  have md := root_mass_from_norm ne bz ub
  have td := root_mass_from_norm ne bz tb
  have ult : u<r.val^(J+a) := by rw [Semiring.one_mul] at ule; grind
  have late : Delay (J+a) z := integral_delayed_of_small_generic (by grind : r.val≤1) iz ult md
  have mz := dropTerm_bound (a:=J) (fun k hk => late k (by omega)) rp
    (by simpa only [Semiring.one_mul] using tle) td
  change Walk (SignedAtom a) (SymBall δ (4*d)) 1 (P N * X N * (P N)⁻¹)
  rw [eq]
  exact fixed_split_walk (P N) ne is (Ne.symm js) pPoly z bz iz fz J ja late
    Bp (by grind : 0≤c) dp pF pG bJ bc mz

/-- Rank-independent version for Archimedean ordered coefficient rings. -/
theorem polynomial_root_bound_one_generic (arch : Arch K) (s : Fin d) (a : Nat) (dp : 0<δ)
    (rp : 0<r.val) (lt : r.val<1) :
    Commutator.RootBound (control (r:=r) (d:=d) δ dp) (SignedAtom a)
      (PolyFixed s) (PolynomialRoot s) 1 := by
  intro P X hp hx
  obtain ⟨e,ep,he⟩ := smaller_radius arch dp (4*d)
  have late := polynomial_root_bound_generic arch s a ep rp lt P X hp hx
  apply late.imp
  intro N h
  apply h.weaken
  intro z hz
  have eq : rad δ 1=δ := by unfold rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
  rw [show (control (r:=r) (d:=d) δ dp).ball 1 z=SymBall δ 1 z from rfl]
  unfold SymBall at *
  rw [eq]
  exact ⟨norm_mono hz.1 he,norm_mono hz.2 he⟩

section Rational
variable {r : {x : Rat // 0≤x}} {δ : Rat}

theorem int_magnitude_ge_one (z : Int) (ne : z≠0) :
    1≤magnitude (z:Rat) := by
  by_cases hz : 0≤z
  · have hq : (0:Rat)≤(z:Rat) := Rat.intCast_nonneg.mpr hz
    unfold magnitude
    rw [if_pos hq]
    exact Rat.intCast_le_intCast.mpr (show (1:Int)≤z by omega)
  · have hq : ¬(0:Rat)≤(z:Rat) := fun h => hz (Rat.intCast_nonneg.mp h)
    unfold magnitude
    rw [if_neg hq,←Rat.intCast_neg]
    exact Rat.intCast_le_intCast.mpr (show (1:Int)≤ -z by omega)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
/-- Over the rational field, any integral series of sufficiently small
weighted mass must vanish in every prescribed finite initial segment. -/
theorem integral_delayed_of_small {x : Nat → Rat} {b : Rat} {L : Nat}
    (lt : r.val≤1) (ix : Integral x) (small : b<r.val^L)
    (h : ∀ n, mass r.val x n≤b) : Delay L x := by
  intro k hk
  by_cases eq : x k=0
  · exact eq
  · obtain ⟨z,hz⟩ := ix k
    have ne : z≠0 := by
      intro ez
      apply eq
      rw [hz,ez,Ring.intCast_zero]
    have mag : 1≤magnitude (x k) := by rw [hz]; exact int_magnitude_ge_one z ne
    have low := Rat.mul_le_mul_of_nonneg_right mag (Rat.pow_nonneg r.property (n:=k))
    rw [Rat.one_mul] at low
    change r.val^k≤weight r.val x k at low
    have power : r.val^L≤r.val^k := pow_antitone r.property lt (by omega)
    have wt : weight r.val x k≤mass r.val x (k+1) := by
      have ne := mass_nonneg r.property x k
      unfold mass at *
      rw [last]
      grind
    have upper := h (k+1)
    grind

/-- A convergent family of integral polynomial units fixing the spare,
conjugating a family of shrinking polynomial roots off the spare, has
actual late signed monomial walks. The radius is 4d and independent of
the prefix length, degrees, coefficients or convergence rates. -/
theorem polynomial_root_bound (s : Fin d) (a : Nat) (dp : 0<δ)
    (rp : 0<r.val) (lt : r.val<1) :
    Commutator.RootBound (control (r:=r) (d:=d) δ dp) (SignedAtom a)
      (PolyFixed s) (PolynomialRoot s) (4*d) := by
  intro P X hp hx
  obtain ⟨⟨Q,hQ⟩,hpoly⟩ := hp
  obtain ⟨b,hb,hf,hg⟩ := Q.bounded
  let B := b+1
  have Bp : 0≤B := by unfold B; grind
  have hPf := Approaches.bounded r.property hQ.1 hf
  have hPg := Approaches.bounded r.property hQ.2 hg
  obtain ⟨J,ja,bJ⟩ := choose_split (K:=Rat) rationalArch r.property lt Bp dp a
  obtain ⟨c,cp,bc⟩ := rationalArch.small δ dp B Bp
  have jpos := Rat.pow_pos rp (n:=J)
  have lpos := Rat.pow_pos rp (n:=J+a)
  have cutp : 0<r.val^J*c := Rat.mul_pos jpos cp
  have epsp : 0<r.val^(J+a)/2 := Rat.mul_pos lpos (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have onep : (0:Rat)≤1 := by decide
  have hT := hx.1.1 (r.val^J*c) cutp 1 onep
  have hD := hx.1.1 (r.val^(J+a)/2) epsp 1 onep
  apply ((((hPf.both hPg).both hpoly).both hx.2).both (hT.both hD)).imp
  rintro N ⟨⟨⟨⟨pF,pG⟩,pPoly⟩,rRoot⟩,⟨⟨t,tpos,tbound,tle⟩,u,upos,ubound,ule⟩⟩
  obtain ⟨i,j,ne,is,js,z,bz,iz,fz,eq⟩ := rRoot
  have tb : NormBound r.val t (sub (rootUnit i j ne z bz).f I) := by
    change NormBound r.val t (sub (X N).f I) at tbound
    rwa [eq] at tbound
  have ub : NormBound r.val u (sub (rootUnit i j ne z bz).f I) := by
    change NormBound r.val u (sub (X N).f I) at ubound
    rwa [eq] at ubound
  have md := root_mass_from_norm ne bz ub
  have td := root_mass_from_norm ne bz tb
  have ult : u<r.val^(J+a) := by
    have epslt : r.val^(J+a)/2 < r.val^(J+a) := by
      apply (Rat.div_lt_iff (by decide : (0:Rat)<2)).mpr
      grind
    rw [Rat.one_mul] at ule
    grind
  have late : Delay (J+a) z := integral_delayed_of_small (Rat.le_of_lt lt) iz ult md
  have mz := dropTerm_bound (a:=J) (fun k hk => late k (by omega)) rp
    (by simpa only [Rat.one_mul] using tle) td
  change Walk (SignedAtom a) (SymBall δ (4*d)) 1 (P N * X N * (P N)⁻¹)
  rw [eq]
  exact fixed_split_walk (P N) ne is (Ne.symm js) pPoly z bz iz fz J ja late
    Bp (Rat.le_of_lt cp) dp pF pG bJ bc mz

/-- The radius-one strengthening is obtained by changing the scalar
step budget before taking late cutoffs. The atomic steps themselves
are unchanged; in particular this estimate is independent of rank. -/
theorem polynomial_root_bound_one (s : Fin d) (a : Nat) (dp : 0<δ)
    (rp : 0<r.val) (lt : r.val<1) :
    Commutator.RootBound (control (r:=r) (d:=d) δ dp) (SignedAtom a)
      (PolyFixed s) (PolynomialRoot s) 1 := by
  intro P X hp hx
  obtain ⟨e,ep,he⟩ := smaller_radius rationalArch dp (4*d)
  have late := polynomial_root_bound s a ep rp lt P X hp hx
  apply late.imp
  intro N h
  apply h.weaken
  intro z hz
  have eq : rad δ 1=δ := by unfold rad; rw [pow_succ,pow_zero,Rat.one_mul]; grind
  rw [show (control (r:=r) (d:=d) δ dp).ball 1 z=SymBall δ 1 z from rfl]
  unfold SymBall at *
  rw [eq]
  exact ⟨norm_mono hz.1 he,norm_mono hz.2 he⟩

end Rational
end SFTDimension.AnalyticSpareBounds
