import SFTDimension.FlexShortRows
import SFTDimension.FlexChartLift
import SFTDimension.ClockEndpointNorm

/-! Legal graph rows from bounds on the underlying rational norms.
No guessed coordinate matrices or graph letters occur in the premises. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

def controls (K : Nat) (g : Gauge m) (t : End m) :=
  ∀ x, g.len (t x) ≤ (K:Rat)*g.len x

structure Controlled (p : Node m (count T)) (K : Nat) (g : Gauge m) : Prop where
  time : controls K g ((E).time p)
  mark : ∀ i, controls K g ((E).mark p i)

def Lower (A : Lat m) (D : Nat) (g : Gauge m) :=
  ∀ x, A x → x≠zero → 1 ≤ (D:Rat)*g.len x

def Short (F : U (End m)) (b : Nat) (g : Gauge m) :=
  ∀ i, g.len (F.back (End.basis i)) ≤ (b:Rat)

structure Fit (p : Node m (count T)) (K : Nat) (g : Gauge m) (F : U (End m)) : Prop where
  pos : 0 < K
  control : Controlled (T:=T) p K g
  lower : Lower (pull F.val) (AtlasHeight.reciprocal m K) g
  short : Short F (AtlasHeight.basis m K) g

def Close (g h : Gauge m) :=
  (∀ x, g.len x ≤ 2*h.len x) ∧ (∀ x, h.len x ≤ 2*g.len x)

theorem Fit.small_images (b : Fit (T:=T) p K g F) (D : ZMat m m)
    (w : ∀ i, g.len (F.back (End.integralMap D (End.basis i))) ≤
      ((2*K*AtlasHeight.basis m K:Nat):Rat)) : small (height m K) D := by
  by_cases z : m=0
  · intro i; have := i.isLt; omega
  let d := AtlasHeight.reciprocal m K
  have pos : 0<(d:Rat) := Rat.natCast_pos.mpr
    (Nat.pos_of_mul_pos_left (AtlasHeight.scale_pos (by omega) b.pos))
  let μ := 1/(d:Rat)
  have e : (d:Rat)*μ=1 := by
    rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have min : ∀ x, pull F.val x→x≠zero→μ≤g.len x := by
    intro x hx ne
    apply Rat.le_of_mul_le_mul_left _ pos
    rw [e]; exact b.lower x hx ne
  have c : AtlasHeight.Chart g (axes F.back) m K μ (1:Rat) := by
    refine ⟨b.pos,?_,?_,chart_minimum F g min,?_,?_⟩
    · apply Rat.le_of_mul_le_mul_left _ pos; rw [e,Rat.mul_zero]; decide
    · intro t; rw [t,Rat.mul_zero] at e; contradiction
    · rw [nsmul_eq_natCast_mul]; change 1 ≤ (d:Rat)*μ; rw [e]; exact Std.le_refl _
    · intro i hi
      rw [nsmul_eq_natCast_mul,Rat.mul_one,axes,dif_pos hi]
      exact b.short _
  apply c.small_rows
  intro i
  rw [row_eval,nsmul_eq_natCast_mul,Rat.mul_one]; exact w i

theorem Fit.transfer (b : Fit (T:=T) p K g F) (c : Fit (T:=T) p K h G)
    (D : ZMat m m) (t : End m) (eq : End.integralMap D = F.val*t*G.back)
    (stretch : ∀ x,g.len (t x)≤((2*K:Nat):Rat)*h.len x) : small (height m K) D := by
  apply b.small_images
  intro i
  rw [eq]
  change g.len (F.back (F.val (t (G.back (End.basis i)))))≤_
  rw [unit_back,Rat.natCast_mul]
  exact Rat.le_trans (stretch _) (Rat.mul_le_mul_of_nonneg_left (c.short i) Rat.natCast_nonneg)

theorem controls.double {t : End m} (b : controls K g t) (x) :
    g.len (t x)≤((2*K:Nat):Rat)*g.len x :=
  Rat.le_trans (b x) (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (by omega)) (g.nonneg x))

theorem Fit.bounded (b : Fit (T:=T) p K g u.unit) : OrderGraph.bounded (height m K) q := by
  have e (D : ZMat m m) (t : End m) (eq : u.unit.val*t=End.integralMap D*u.unit.val)
      (st : controls K g t) : small (height m K) D := by
    apply b.transfer b D t _ st.double
    rw [eq,mul_assoc,u.unit.r,mul_one]
  exact ⟨e q.1 _ u.time b.control.time,fun i=>e (q.2 i) _ (u.mark i) (b.control.mark i)⟩

theorem Fit.include_small (b : Fit (T:=T) p K g u.unit) (c : Fit (T:=T) p K h v.unit)
    (inc : ∀ x,pull u.unit.val x→pull v.unit.val x)
    (near : ∀ x,h.len x ≤ 2*g.len x) :
    small (height m K) (End.floorRows (change u v 0)) := by
  have i := integral_change u v 0 (by rw [pow_zero]; simpa only [one_eval] using inc)
  apply c.transfer b _ 1
  · rw [integral_floor _ i,change,pow_zero,one_mul,mul_one]
  · intro x
    rw [one_eval]
    apply Rat.le_trans (near x)
    apply Rat.mul_le_mul_of_nonneg_right _ (g.nonneg _)
    have := b.pos
    simpa using Rat.natCast_le_natCast.mpr (show 2≤2*K by omega)

theorem metric_step (L : Frame T a p) (b : Fit (T:=T) p K g u.unit)
    (c : Fit (T:=T) p K h v.unit) (eq : pull u.unit.val = pull v.unit.val) (d : Close g h) :
    (L.graph (height m K)).Transition ⟨q,u⟩ ⟨s,v⟩ :=
  same_lattice L _ u v eq (b.include_small c (by rw [eq]; exact fun _ a=>a) d.2)
    (c.include_small b (by rw [eq]; exact fun _ a=>a) d.1) c.bounded

theorem metric_bridge (L : Frame T a p) (b : Fit (T:=T) p K g u.unit)
    (c : Fit (T:=T) p K g v.unit)
    (adj : Adjacent ((E).time p) (pull u.unit.val) (pull v.unit.val)) :
    (L.graph (height m K)).Transition ⟨q,u⟩ ⟨s,v⟩ ∧
    (L.graph (height m K)).Transition ⟨s,v⟩ ⟨q,u⟩ := by
  apply neighbors L _ u v adj (b.include_small c adj.1 (by
    intro x; have := g.nonneg x; grind)) _ b.bounded c.bounded
  have i := integral_change v u 1 (by rw [pow_succ,pow_zero,one_mul]; exact adj.2)
  apply b.transfer c _ _ _ b.control.time.double
  rw [integral_floor _ i,change,pow_succ,pow_zero,one_mul,u.time]

end SFTDimension.ClockTrace.Flex.Frame
