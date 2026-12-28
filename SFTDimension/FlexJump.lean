import SFTDimension.FlexCutLayer
import SFTDimension.FlexRadius
import SFTDimension.FlexReciprocal
import SFTDimension.FlexAssemble

/-! Extract only the strict jumps for the quantitative estimates.
The cut integral itself has no sorted data or choices depending on t. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

variable {D b : Nat} {R r : Rat} {l : List (VecQ m)} {W : Lat m}

def ball (A : Lat m) (g : Gauge m) (r : Rat) : Lat m :=
  fun x=>A x ∧ x≠zero ∧ g.len x≤r

variable (L : Frame T a p)

noncomputable def normalizer (g : Gauge m) (b : Nat) (l : List (VecQ m)) :=
  cutOperator (fun y=>(max (b:Rat) (g.len y))⁻¹) L.hull_proj (b:Rat)⁻¹ l

theorem jump_quotient (pb : 0<b) (hw : Normalization.Space W)
    (st : ∀ i,Stable ((E).mark p i) W)
    (out : ∀ y,A y→¬W y→r≤g.len y)
    (mem : ∀ y∈l,A y ∧ y≠zero) (box : ∀ y, ball A g r y→y∈l)
    (x : VecQ m) (hx : hull T p (ball A g r) x) :
    W (minus (L.normalizer g b l x) (scale (max (b:Rat) r)⁻¹ x)) := by
  have pos := Rat.natCast_pos.mpr pb
  have le : (b:Rat)≤max (b:Rat) r := by grind
  have pos' : 0<max (b:Rat) r := by grind
  apply cut_layer hw (Rat.le_of_lt (Rat.inv_pos.mpr pos')) (inv_antitone pos le)
  · intro Q incl
    apply L.hull_fix Q
    apply hull_mono T p _ _ hx
    intro y hy
    apply incl y (box y hy)
    apply inv_antitone
    · have h : (b:Rat)≤max (b:Rat) (g.len y) := by grind
      grind
    · have := hy.2.2; grind
  · intro Q inc
    apply hull_min T p hw _ st _ (L.hull_image Q x)
    intro y hy
    obtain ⟨i,u⟩ := inc _ hy
    apply Classical.byContradiction
    intro no
    have d := out y (mem y i).1 no
    have j : max (b:Rat) r≤max (b:Rat) (g.len y) := by grind
    exact (Rat.not_lt.mpr (inv_antitone pos' j)) u

theorem radius_budget (pd : 0<D) (pb : 0<b) (pr : 0≤r) (low : 1≤(D:Rat)*r) :
    max (b:Rat) r≤((2*D*b:Nat):Rat)*r := by
  have e : (1:Rat)≤((2*D*b:Nat):Rat) := Rat.natCast_le_natCast.mpr
    (Nat.mul_pos (Nat.mul_pos (by decide) pd) pb)
  have f := Rat.mul_le_mul_of_nonneg_right e pr
  rw [Rat.one_mul] at f
  have w := Rat.mul_le_mul_of_nonneg_left low (Rat.natCast_nonneg (a:=b))
  rw [Rat.mul_one,←Rat.mul_assoc,←Rat.natCast_mul] at w
  have j := Rat.le_trans w (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (show b*D≤2*D*b by rw [Nat.mul_comm b]; exact Nat.mul_le_mul_right _ (by omega))) pr)
  grind

theorem zero_ball (hg : ProperGauge g) (A : Lat m) :
    (fun x=>x=zero) = hull T p (ball A g 0) := by
  funext x; apply propext
  constructor
  · rintro rfl; exact (hull_space T p _).zero
  · intro e
    have z : Normalization.Space (fun x : VecQ m=>x=zero) := by
      refine ⟨rfl,?_,?_⟩
      · rintro _ _ rfl rfl; funext i; simp only [plus,zero]; grind
      · rintro k _ rfl; funext i; simp only [scale,zero]; grind
    apply e _ z
    intro y hy
    exact False.elim ((Rat.not_lt.mpr hy.2.2) (gauge_pos hg hy.2.1))

theorem calibrate (ha : used v A) (k : 0<K) (pd : 0<D) (pb : 0<b)
    (u : Ready (T:=T) p K A D g) (cap : (b:Rat)≤R)
    (enough : ∀ W : Lat m, Normalization.Space W → (∃ x, ¬ W x) →
      ∃ x,A x ∧ ¬W x ∧ g.len x ≤ R)
    (mem : ∀ x∈l,A x ∧ x≠zero) (box : ∀ x, A x→x≠zero→g.len x ≤ R → x∈l) :
    ∃ z : Calibrated A g (L.normalizer g b l) K D b, ∀ i hi,(z.layer i hi).t ≤ R := by
  apply assemble (fun W=>∃ r,0≤r ∧ W=hull T p (ball A g r))
    ⟨0,Std.le_refl _,zero_ball u.proper A⟩
  rintro W hw ⟨r,pr,wr⟩ ex
  obtain ⟨x,ax,nx,cx,away⟩ := next_radius hw (enough W hw ex) box
  have ne : x≠zero := fun e=>nx (e.symm ▸ hw.zero)
  have rx : r<g.len x := by
    apply Classical.byContradiction
    intro n
    apply nx
    rw [wr]
    exact hull_in T p (show ball A g r x from ⟨ax,ne,Rat.not_lt.mp n⟩)
  let V := hull T p (ball A g (g.len x))
  have vx : V x := hull_in T p (show ball A g (g.len x) x from ⟨ax,ne,Std.le_refl _⟩)
  have inc : ∀ y,W y→V y := by
    rw [wr]; apply hull_mono; intro y h
    exact ⟨h.1,h.2.1,Rat.le_trans h.2.2 (Rat.le_of_lt rx)⟩
  have st : ∀ i,Stable ((E).mark p i) W := by rw [wr]; exact L.hull_stable _
  let t := max (b:Rat) (g.len x)
  have le : g.len x≤t := by unfold t; grind
  have tp : 0<t := by have := Rat.natCast_pos.mpr pb; unfold t; grind
  have below : Generated A W g (((2*K:Nat):Rat)*g.len x) := by
    rw [wr]
    apply (L.hull_generated ha u.control k pr).weaken
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt rx) Rat.natCast_nonneg)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (g.nonneg x))
  have now : Generated A V g ((K:Rat)*t) :=
    (L.hull_generated ha u.control k (g.nonneg x)).weaken
      (Rat.mul_le_mul_of_nonneg_left le Rat.natCast_nonneg)
  refine ⟨V,hull_space _ _ _,⟨_,g.nonneg x,rfl⟩,⟨x,vx,nx⟩,
    ⟨t,g.len x,tp,g.nonneg x,radius_budget pd pb (g.nonneg x) (u.lower _ ax ne),
      inc,ex,L.jump_quotient pb hw st away mem ?_,below,away,now⟩,?_⟩
  · exact fun y hy=>box y hy.1 hy.2.1 (Rat.le_trans hy.2.2 cx)
  · change max (b:Rat) (g.len x)≤R; grind

#print axioms calibrate
end SFTDimension.ClockTrace.Flex.Frame
