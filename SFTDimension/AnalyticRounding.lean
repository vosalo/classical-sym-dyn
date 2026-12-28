import SFTDimension.AnalyticNeumann

/-! Det-one integral rounding as a map on genuine bounded series
units, rather than a correction of formal matrix entries alone. -/
namespace SFTDimension.AnalyticMatrix
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add magnitude)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d a : Nat}
  [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
  {r b c δ : K}

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem sum_const (n : Nat) (c : K) : sum n (fun _ => c)=(n:K)*c := by
  induction n with
  | zero => simp [sum]; grind
  | succ n ih => rw [sum,ih,Semiring.natCast_succ,right_distrib,one_mul]

omit [LawfulOrderLT K] in
theorem entry_to_row {A : M K d} (h : ∀ n, Bounded r b n A) :
    NormBound r ((d:K)*b) A := by
  intro n i
  have t := sum_mono (g:=fun j : Fin d => b) (fun j => h n i j)
  rwa [sum_const] at t

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem near_eq_sub_neg (A : M K d) : near A=sub I (neg A) := by
  funext i j n
  unfold near sub add neg I identity
  by_cases h : i=j <;> simp [h] <;> grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem deep_dev {A : M K d} (h : DeepMatrix a A) : Delayed a (sub A I) := by
  intro i j n hn
  unfold sub add neg I identity
  rw [h i j n hn]
  split <;> grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem deep_near {A : M K d} (h : Delayed a A) : DeepMatrix a (near A) := by
  intro i j n hn; unfold near; rw [h i j n hn,add_zero]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem deep_comp {A B : M K d} (h : DeepMatrix a A) (g : DeepMatrix a B) : DeepMatrix a (compose A B) := by
  intro i j n hn
  have p : ∀ i j n, n<a → A i j n=I i j n := by
    intro i j n hn; rw [h i j n hn]; unfold I identity; split <;> rfl
  have q : ∀ i j n, n<a → B i j n=I i j n := by
    intro i j n hn; rw [g i j n hn]; unfold I identity; split <;> rfl
  rw [comp_prefix_left q i j n hn,right_id,p i j n hn]
  unfold I identity; split <;> rfl

/-- The row-norm error from integral rounding is an actual unit. The
condition on c is exactly the smallness needed for this proof's
Neumann estimate and the radius-one test. -/
theorem round_unit (F : IntegralRounding.Floor K) {r : {x : K // 0≤x}}
    (x : Unit K (d+1) r) (ha : 0<a) (hx : DeepMatrix a x.f)
    (sl : det x.f=unit K)
    (lt : r.val<1) (bp : 0≤b) (hb : b≤1)
    (costOK : r.val^a≤(b+b)*(1-r.val))
    (tiny : (cost (d+1):K)*b+(cost (d+1):K)*b≤1)
    (ce : c=((d+1:Nat):K)*allowance (d+1) b)
    (cp : 0≤c) (csmall : c+c≤1) (hδ : 0<δ) (cδ : c+c≤δ) :
    ∃ y : Unit K (d+1) r, DeepMatrix a y.f ∧ det y.f=unit K ∧
      (∀ i j, Integral (y.f i j)) ∧ LoopTracking.Near (control δ hδ) 1 x y ∧
      ((∀ i j, Integral (x.f i j)) → y=x) := by
  let P : IntegralRounding.Series K (d+1) := fun n i j => sub x.f I i j n
  have Pdelay : IntegralRounding.Delay a P := by
    intro n hn
    intro i j
    exact deep_dev hx i j n hn
  have Pe : entries (IntegralRounding.plus P)=x.f := by
    funext i j n
    change IntegralRounding.plus P n i j=x.f i j n
    unfold IntegralRounding.plus IntegralRounding.one IntegralRounding.ident P
    unfold sub add neg I identity unit
    by_cases h : i=j <;> by_cases k : n=0 <;> simp [h,k] <;> grind
  have hsl : det (entries (IntegralRounding.plus P))=unit K := Pe ▸ sl
  obtain ⟨de,bo,dc,dy,iy⟩ := round_SL F ha Pdelay hsl r.property lt bp hb costOK tiny
  let E := correct (entries (IntegralRounding.error F (IntegralRounding.plus P)))
  have ed : Delayed a E := de
  have ec : NormBound r.val c E := by rw [ce]; exact entry_to_row bo
  have delayed : Delayed 1 (neg E) := by
    intro i j n hn
    unfold neg
    rw [ed i j n (by omega)]; grind
  let z := neumannUnit cp csmall (norm_neg ec) delayed
  have zf : z.f=near E := (near_eq_sub_neg E).symm
  let y := x*z
  refine ⟨y,?_,?_,?_,?_,?_⟩
  · change DeepMatrix a (compose x.f z.f)
    rw [zf]
    exact deep_comp hx (deep_near ed)
  · change det (compose x.f z.f)=unit K
    rw [zf,←Pe]; exact dy
  · intro i j
    change Integral (compose x.f z.f i j)
    rw [zf,←Pe]; exact iy i j
  · unfold LoopTracking.Near
    change SymBall δ 1 (x⁻¹*(x*z))
    have same : x⁻¹*(x*z)=z := by
      rw [←LayerSymbol.Laws.assoc,LayerSymbol.Laws.left_inv,LayerSymbol.Laws.one_mul]
    rw [same]
    change NormBound r.val (rad δ 1) (sub z.f I) ∧ NormBound r.val (rad δ 1) (sub z.g I)
    rw [show rad δ 1=δ by unfold rad; rw [pow_succ,pow_zero,one_mul]; grind]
    have eq : sub z.f I=E := by
      rw [zf]
      funext i j n
      unfold near sub add neg I identity
      by_cases h : i=j <;> simp [h] <;> grind
    rw [eq]
    refine ⟨norm_mono ec (by grind),?_⟩
    exact norm_mono (inverse_deviation r.property cp csmall (norm_neg ec) delayed) cδ
  · intro hxInt
    have hh : IntegralRounding.Integral (IntegralRounding.plus P) := by
      intro n i j
      have h := hxInt i j n
      rw [←Pe] at h
      exact h
    have e0 : E=(fun _ _ _ => 0) := unchanged F hh
    have z1 : z=1 := by
      apply Unit.ext
      rw [zf,e0]
      change near (fun _ _ _ => 0) = (I : M K (d+1))
      funext i j n
      unfold near I identity
      simp only [add_zero]
      split <;> rfl
    change x*z=x
    rw [z1,LayerSymbol.Laws.mul_one]


/-- The depth condition on the forward map also holds for its inverse. -/
theorem deep_inverse {r : {x : K // 0≤x}} (x : Unit K d r) (h : DeepMatrix a x.f) :
    DeepMatrix a x.g := by
  intro i j n hn
  have p : ∀ i j n, n<a → x.f i j n=I i j n := by
    intro i j n hn; rw [h i j n hn]; unfold I identity; split <;> rfl
  have eq := comp_prefix_right (A:=x.g) p i j n hn
  rw [x.right,left_id] at eq
  rw [←eq]; unfold I identity; split <;> rfl

def AllIntegral (A : M K d) := ∀ i j, Integral (A i j)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem I_integral : AllIntegral (I : M K d) := by
  intro i j n
  unfold I identity unit
  split
  · dsimp only
    split
    · exact ⟨1,by grind⟩
    · exact ⟨0,by grind⟩
  · exact ⟨0,by grind⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem integral_subM {A B : M K d} (h : AllIntegral A) (g : AllIntegral B) : AllIntegral (sub A B) := by
  intro i j n
  obtain ⟨z,hz⟩ := h i j n
  obtain ⟨w,hw⟩ := g i j n
  refine ⟨z-w,?_⟩
  unfold sub add neg; rw [hz,hw,Ring.intCast_sub]; grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem integral_compM {A B : M K d} (h : AllIntegral A) (g : AllIntegral B) : AllIntegral (compose A B) := by
  intro i j n
  apply sum_integral
  intro k
  exact integral_product (h i k) (g k j) n

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem integral_mpow {A : M K d} (h : AllIntegral A) (n : Nat) : AllIntegral (mpow A n) := by
  induction n with
  | zero => exact I_integral
  | succ n ih => exact integral_compM h ih

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem integral_seriesSum {A : M K d} (h : AllIntegral A) : AllIntegral (seriesSum A) := by
  intro i j n
  exact sum_integral (fun k : Fin (n+1) => integral_mpow h k.val i j n)

theorem integral_inverse {r : {x : K // 0≤x}} (x : Unit K d r)
    (ha : 0<a) (hx : DeepMatrix a x.f) (h : AllIntegral x.f) : AllIntegral x.g := by
  let A := sub I x.f
  have ad : Delayed 1 A := by
    intro i j n hn
    unfold A sub add neg I identity
    rw [hx i j n (by omega)]
    split <;> grind
  have eq : sub I A=x.f := by funext i j n; unfold A sub add neg; grind
  have t := seriesSum_right ad
  rw [eq] at t
  have g : seriesSum A=x.g := by
    calc
      seriesSum A = compose (seriesSum A) I := (right_id _).symm
      _ = compose (seriesSum A) (compose x.f x.g) := by rw [x.right]
      _ = x.g := by rw [←mul_assocM,t,left_id]
  rw [←g]; exact integral_seriesSum (integral_subM I_integral h)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem det_I : det (I : M K (d+1))=unit K := by
  have t := det_one (d:=d) (E:=fun _ _ _ => (0:K)) (a:=1) (by omega) (fun _ _ _ _ => rfl)
  rw [correct_zero] at t
  have e : near (fun _ _ _ => 0)=(I : M K (d+1)) := by
    rw [near_eq_sub_neg]; funext i j n; unfold sub add neg; grind
  rwa [e] at t

/-- Deep determinant-one units and their integral subgroup. -/
def DeepSL {r : {x : K // 0≤x}} (a : Nat) (x : Unit K (d+1) r) :=
  DeepMatrix a x.f ∧ det x.f=unit K

def GridSL {r : {x : K // 0≤x}} (a : Nat) (x : Unit K (d+1) r) :=
  DeepSL a x ∧ AllIntegral x.f

theorem deepSL_mul {r : {x : K // 0≤x}} {x y : Unit K (d+1) r} (ha : 0<a)
    (h : DeepSL a x) (g : DeepSL a y) : DeepSL a (x*y) := by
  refine ⟨deep_comp h.1 g.1,?_⟩
  change det (compose x.f y.f)=unit K
  rw [deep_mul h.1 ha,h.2,g.2,unit_mul]

theorem deepSL_inv {r : {x : K // 0≤x}} {x : Unit K (d+1) r} (ha : 0<a)
    (h : DeepSL a x) : DeepSL a x⁻¹ := by
  refine ⟨deep_inverse x h.1,?_⟩
  have t := deep_mul h.1 ha x.g
  rw [x.right,det_I,h.2,unit_mul] at t
  exact t.symm

theorem gridSL_mul {r : {x : K // 0≤x}} {x y : Unit K (d+1) r} (ha : 0<a)
    (h : GridSL a x) (g : GridSL a y) : GridSL a (x*y) :=
  ⟨deepSL_mul ha h.1 g.1,integral_compM h.2 g.2⟩

theorem gridSL_inv {r : {x : K // 0≤x}} {x : Unit K (d+1) r} (ha : 0<a)
    (h : GridSL a x) : GridSL a x⁻¹ :=
  ⟨deepSL_inv ha h.1,integral_inverse x ha h.1.1 h.2⟩

end SFTDimension.AnalyticMatrix
