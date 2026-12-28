import SFTDimension.FlexGrid

/-! Composition with a varying rational linear map. The hypotheses on
the family of operators are uniform two-sided comparison and a Lipschitz
bound. Neither commutation nor invertibility is needed for this estimate. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.Normalization (scale zero plus minus)
open IntegralRounding (magnitude)
open SeriesInverse (mag_nonneg mag_add)
variable {m : Nat}

abbrev EndPath (m : Nat) := ∀ t : Rat, 0≤t → t≤1 → End m

def preGauge (g : Gauge m) (F : End m) : Gauge m where
  len x := g.len (F x)
  nonneg x := g.nonneg _
  zero := by change g.len (F zero)=_; rw [F.lin.zero]; exact g.zero
  tri x y := by
    change g.len (F (plus x y))≤_
    rw [F.lin.add]; exact g.tri _ _
  scale k x := by
    change g.len (F (scale (k:Rat) x))=_
    rw [F.lin.mul]; exact g.scale _ _

theorem gauge_reverse (g : Gauge m) (x y : VecQ m) :
    magnitude (g.len x-g.len y) ≤ g.len (minus x y) := by
  have a := g.tri (minus x y) y
  have b := g.tri (scale (-1) (minus x y)) x
  have f : minus x y + y = x := by
    funext j; change x j - y j + y j = x j; grind
  have e : scale (-1) (minus x y) + x = y := by
    funext j; change (-1)*(x j - y j) + x j = y j; grind
  rw [f] at a
  rw [e,gauge_scale,show magnitude (-1:Rat)=1 by unfold magnitude; grind,one_mul] at b
  unfold magnitude; split <;> grind

structure RegularOperator (P : EndPath m) : Prop where
  lower : ∃ J : Rat, 0<J ∧ ∀ t lo hi x, EndpointNorm.g x ≤ J*EndpointNorm.g (P t lo hi x)
  lip : ∃ B : Rat, 0<B ∧ ∀ (s t : Rat) (sl : 0≤s) (sh : s≤1) (tl : 0≤t) (th : t≤1) (x : VecQ m),
      EndpointNorm.g (minus (P t tl th x) (P s sl sh x)) ≤ magnitude (t-s)*(B*EndpointNorm.g x)

def composed (f : GaugePath m) (P : EndPath m) : GaugePath m :=
  fun t lo hi=>preGauge (f t lo hi) (P t lo hi)

private theorem unit_error {t D x : Rat} (lo : 0≤t) (hi : t≤1) (p : 0<D) (q : 0≤x) :
    magnitude (t-0)*(D*x) ≤ D*x := by
  rw [show t-0=t by grind,magnitude,if_pos lo]
  simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right hi (Rat.mul_nonneg (Rat.le_of_lt p) q)

/-- Uniform upper comparison is forced by the estimate from t=0. -/
theorem RegularPath.upper {f : GaugePath m} (u : RegularPath f) :
    ∃ C : Rat, 0<C ∧ ∀ t lo hi x, (f t lo hi).len x ≤ C*EndpointNorm.g x := by
  obtain ⟨C,hC,e⟩ := gauge_upper (f 0 (by decide) (by decide))
  obtain ⟨D,hD,d⟩ := u.lip
  refine ⟨C+D,by grind,?_⟩
  intro t lo hi x
  have a := Rat.le_trans (d 0 t (by decide) (by decide) lo hi x)
    (unit_error lo hi hD (EndpointNorm.nonneg x))
  have b := e x
  rw [right_distrib]
  unfold magnitude at a; split at a <;> grind

theorem RegularOperator.upper {P : EndPath m} (v : RegularOperator P) :
    ∃ A : Rat, 0<A ∧ ∀ t lo hi x, EndpointNorm.g (P t lo hi x) ≤ A*EndpointNorm.g x := by
  obtain ⟨A,hA,e⟩ := EndpointNorm.upper (P 0 (by decide) (by decide))
  obtain ⟨B,hB,b⟩ := v.lip
  refine ⟨B+A,by grind,?_⟩
  intro t lo hi x
  have a := Rat.le_trans (b 0 t (by decide) (by decide) lo hi x)
    (unit_error lo hi hB (EndpointNorm.nonneg x))
  have q (z y : VecQ m) : EndpointNorm.g z ≤ EndpointNorm.g (minus z y)+EndpointNorm.g y := by
    have d := EndpointNorm.triangle (minus z y) y
    rw [show plus (minus z y) y=z by funext j; change z j-y j+y j=z j; grind] at d
    exact d
  rw [right_distrib]
  exact Rat.le_trans (q _ _) (OrderedAdd.add_le_add a (e x))

theorem RegularPath.comp {f : GaugePath m} {P : EndPath m} (u : RegularPath f)
    (v : RegularOperator P) : RegularPath (composed f P) := by
  obtain ⟨J,hJ,i⟩ := v.lower
  obtain ⟨A,hA,a⟩ := v.upper
  obtain ⟨B,hB,b⟩ := v.lip
  obtain ⟨c,hc,r⟩ := u.lower
  obtain ⟨D,hD,d⟩ := u.lip
  obtain ⟨C,hC,e⟩ := u.upper
  constructor
  · refine ⟨J*c,Rat.mul_pos hJ hc,?_⟩
    intro t lo hi x
    rw [Rat.mul_assoc]
    exact Rat.le_trans (i t lo hi x) (Rat.mul_le_mul_of_nonneg_left (r t lo hi _) (Rat.le_of_lt hJ))
  · refine ⟨C*B+D*A,by have := Rat.mul_pos hC hB; have := Rat.mul_pos hD hA; grind,?_⟩
    intro s t sl sh tl th x
    let y := P s sl sh x
    let z := P t tl th x
    let g := f t tl th
    let h := f s sl sh
    change magnitude (g.len z - h.len y) ≤ _
    have x1 := gauge_reverse g z y
    have x2 := Rat.le_trans x1 (e t tl th _)
    have x3 := Rat.le_trans x2 (Rat.mul_le_mul_of_nonneg_left (b s t sl sh tl th x) (Rat.le_of_lt hC))
    have y1 := d s t sl sh tl th y
    have y2 := Rat.le_trans y1 (Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left (a s sl sh x) (Rat.le_of_lt hD)) (mag_nonneg _))
    rw [show g.len z-h.len y=(g.len z-g.len y)+(g.len y-h.len y) by grind]
    apply Rat.le_trans (mag_add _ _)
    apply Rat.le_trans (OrderedAdd.add_le_add x3 y2)
    grind

theorem RegularOperator.blend_comp {g h : Gauge m} {P : EndPath m}
    (v : RegularOperator P) (hg : ProperGauge g) (hh : ProperGauge h) :
    RegularPath (composed (blend g h) P) := by
  exact (blend_regular hg hh).comp v

#print axioms RegularOperator.blend_comp
end SFTDimension.ClockTrace.Flex.Frame
