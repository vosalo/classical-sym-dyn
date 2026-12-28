import SFTDimension.FlexGauge
import SFTDimension.FlexPreparation

/-! Convex interpolation on the initial lattice, before applying
normalization. A uniform pair of comparison constants and a common
finite list of short vectors work at every rational parameter. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring Signed OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.CoordinateClearance FilteredRadical ShortLayer
open OrderGraph.Normalization (scale zero plus)
open IntegralRounding (magnitude)
open SeriesInverse (mag_nonneg mag_add mag_mul mag_neg)
variable {m n K D : Nat} {T : Setup n} {p : Node m (count T)}
variable {g h : Gauge m} {A : Lat m}

theorem gauge_pos (hg : ProperGauge g) {x : VecQ m} (ne : x≠zero) : 0<g.len x := by
  obtain ⟨c,_,b⟩ := hg
  have hn := g.nonneg x
  apply Classical.byContradiction
  intro f
  have e : g.len x=0 := by grind
  have le := b x
  rw [e,Rat.mul_zero] at le
  apply ne
  funext i
  have a := Rat.le_trans (EndpointNorm.coord_le x i) le
  change x i=0
  unfold magnitude at a; split at a <;> grind

def mix (t a b : Rat) := (1-t)*a+t*b

theorem mix_mono {t a b c d : Rat} (lo : 0≤t) (hi : t≤1) (u : a≤c) (v : b≤d) :
    mix t a b ≤ mix t c d :=
  OrderedAdd.add_le_add (Rat.mul_le_mul_of_nonneg_left u (by grind))
    (Rat.mul_le_mul_of_nonneg_left v lo)

theorem mix_diag (t a : Rat) : mix t a a = a := by unfold mix; grind
theorem mix_mul (t k a b : Rat) : mix t (k*a) (k*b) = k*mix t a b := by unfold mix; grind
theorem mix_add (t a b c d : Rat) :
    mix t (a+b) (c+d) = mix t a c + mix t b d := by unfold mix; grind

def blend (g h : Gauge m) (t : Rat) (lo : 0≤t) (hi : t≤1) : Gauge m where
  len x := mix t (g.len x) (h.len x)
  nonneg x := by
    have e := mix_mono lo hi (g.nonneg x) (h.nonneg x)
    rwa [mix_diag] at e
  zero := by rw [g.zero,h.zero,mix_diag]
  tri x y := by
    have e := mix_mono lo hi (g.tri x y) (h.tri x y)
    rwa [mix_add] at e
  scale k x := by
    rw [g.scale,h.scale,nsmul_eq_natCast_mul,nsmul_eq_natCast_mul,nsmul_eq_natCast_mul,mix_mul]

theorem blend_start (g h : Gauge m) (x : VecQ m) :
    (blend g h 0 (by decide) (by decide)).len x=g.len x := by
  dsimp only [blend,mix]; grind
theorem blend_end (g h : Gauge m) (x : VecQ m) :
    (blend g h 1 (by decide) (by decide)).len x=h.len x := by
  dsimp only [blend,mix]; grind

theorem blend_bounds (u : ProperGauge g) (v : ProperGauge h) :
    ∃ c C : Rat, 0<c ∧ 0<C ∧ ∀ (t : Rat) (lo : 0≤t) (hi : t≤1) (x : VecQ m),
      EndpointNorm.g x ≤ c*(blend g h t lo hi).len x ∧
      (blend g h t lo hi).len x ≤ C*EndpointNorm.g x := by
  obtain ⟨a,ha,an⟩ := u
  obtain ⟨b,hb,bn⟩ := v
  obtain ⟨A,hA,An⟩ := gauge_upper g
  obtain ⟨B,hB,Bn⟩ := gauge_upper h
  refine ⟨a+b,A+B,by grind,by grind,?_⟩
  intro t lo hi x
  constructor
  · have l := Rat.le_trans (an x) (Rat.mul_le_mul_of_nonneg_right
      (show a≤a+b by grind) (g.nonneg x))
    have r := Rat.le_trans (bn x) (Rat.mul_le_mul_of_nonneg_right
      (show b≤a+b by grind) (h.nonneg x))
    have z := mix_mono lo hi l r
    rwa [mix_diag,mix_mul] at z
  · have l := Rat.le_trans (An x) (Rat.mul_le_mul_of_nonneg_right
      (show A≤A+B by grind) (EndpointNorm.nonneg x))
    have r := Rat.le_trans (Bn x) (Rat.mul_le_mul_of_nonneg_right
      (show B≤A+B by grind) (EndpointNorm.nonneg x))
    have z := mix_mono lo hi l r
    rwa [mix_diag] at z

theorem Ready.blend_ready (u : Ready (T:=T) p K A D g) (v : Ready (T:=T) p K A D h)
    (t : Rat) (lo : 0≤t) (hi : t≤1) :
    Ready (T:=T) p K A D (blend g h t lo hi) := by
  obtain ⟨c,_,hc,_,b⟩ := blend_bounds u.proper v.proper
  have act (F : End m) (f : controls K g F) (z : controls K h F) :
      controls K (blend g h t lo hi) F := by
    intro x
    have e := mix_mono lo hi (f x) (z x)
    rwa [mix_mul] at e
  refine ⟨⟨c,hc,fun x=>(b t lo hi x).1⟩,⟨act _ u.control.time v.control.time,
    fun j=>act _ (u.control.mark j) (v.control.mark j)⟩,?_⟩
  intro x hx ne
  have e := mix_mono lo hi (u.lower _ hx ne) (v.lower _ hx ne)
  rwa [mix_diag,mix_mul] at e

theorem blend_box (u : ProperGauge g) (v : ProperGauge h)
    (d : ∃ D : Nat, 0<D ∧ ∀ x, A x→ Ordinary (scale (D:Rat) x))
    (R : Rat) : ∃ l : List (VecQ m), l.Nodup ∧ (∀ x∈l, A x ∧ x≠zero) ∧
      ∀ (t : Rat) (lo : 0≤t) (hi : t≤1) x, A x → x≠zero →
        (blend g h t lo hi).len x ≤ R → x∈l := by
  obtain ⟨c,_,hc,_,b⟩ := blend_bounds u v
  obtain ⟨l,hl,e⟩ := EndpointNorm.finite_nonzero d (c*R)
  refine ⟨l,hl,fun x hx=>?_,fun t lo hi x hx ne y=>?_⟩
  · have z := (e x).mp hx
    exact ⟨z.1,z.2.1⟩
  · exact (e x).mpr ⟨hx,ne,Rat.le_trans (b t lo hi x).1
      (Rat.mul_le_mul_of_nonneg_left y (Rat.le_of_lt hc))⟩

theorem blend_difference (g h : Gauge m) {s t : Rat} (sl : 0≤s) (sh : s≤1)
    (tl : 0≤t) (th : t≤1) (x : VecQ m) :
    magnitude ((blend g h t tl th).len x - (blend g h s sl sh).len x) =
      magnitude (t-s)*magnitude (h.len x - g.len x) := by
  rw [←mag_mul]
  apply congrArg magnitude
  dsimp only [blend,mix]; grind

theorem blend_lipschitz (g h : Gauge m) :
    ∃ B : Rat, 0<B ∧ ∀ (s t : Rat) (sl : 0≤s) (sh : s≤1) (tl : 0≤t) (th : t≤1) (x : VecQ m),
      magnitude ((blend g h t tl th).len x - (blend g h s sl sh).len x) ≤
        magnitude (t-s)*(B*EndpointNorm.g x) := by
  obtain ⟨a,ha,an⟩ := gauge_upper g
  obtain ⟨b,hb,bn⟩ := gauge_upper h
  refine ⟨a+b,by grind,?_⟩
  intro s t sl sh tl th x
  rw [blend_difference,right_distrib]
  apply Rat.mul_le_mul_of_nonneg_left _ (mag_nonneg _)
  have := an x
  have := bn x
  have := h.nonneg x
  have := g.nonneg x
  unfold magnitude; split <;> grind

#print axioms gauge_pos
#print axioms Ready.blend_ready
#print axioms blend_box
#print axioms blend_lipschitz
end SFTDimension.ClockTrace.Flex.Frame
