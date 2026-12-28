import SFTDimension.FlexAtlas
import SFTDimension.FlexChainGauge
import SFTDimension.FlexBlend

/-! When a shortest vector supplies a spanning orbit, normalization
requires only a scalar. We use a monotone mesh through the sum norm
to prevent loss of a second factor of two. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

variable {D b : Nat} {r t : Rat}

structure Clip (A : Lat m) (b : Nat) (g : Gauge m) (r : Rat) : Prop where
  cutoff : (b:Rat) ≤ r
  min : ∀ x, A x→x≠zero→r ≤ max (b:Rat) (g.len x)
  attained : ∃ x, A x ∧ x≠zero ∧ g.len x ≤ r

theorem clip_exists (L : Frame T a p) (d : 0<m) (ha : used v A)
    (hg : ProperGauge g) (b : Nat) : ∃ r, Clip A b g r := by
  obtain ⟨F,z⟩ := L.used_full ha
  let i : Fin m := ⟨0,d⟩
  have ne : End.basis i ≠ zero := by
    intro e; have t := congrFun e i; simp [End.basis,zero] at t
  have hc := L.used_clear ha 1
  simp only [one_eval] at hc
  obtain ⟨x,hx,nx,w⟩ := exists_minimum g hg hc
    ⟨_,z (End.basis i) ⟨unitVec i,(End.cast_basis i).symm⟩,nonzero_image F ne⟩
  refine ⟨max (b:Rat) (g.len x),?_,?_,x,hx,nx,?_⟩
  · grind
  · intro y hy ny; have := w y hy ny; grind
  · grind

def shrink (g : Gauge m) (r : Rat) (pr : 0<r) : Gauge m where
  len x := r⁻¹*g.len x
  nonneg x := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pr)) (g.nonneg x)
  zero := by rw [g.zero,Rat.mul_zero]
  tri x y := by
    rw [←left_distrib]
    exact Rat.mul_le_mul_of_nonneg_left (g.tri x y) (Rat.le_of_lt (Rat.inv_pos.mpr pr))
  scale k x := by rw [g.scale,nsmul_eq_natCast_mul,nsmul_eq_natCast_mul]; grind

theorem recover (g : Gauge m) {r : Rat} (pr : 0<r) (x : VecQ m) :
    r*(shrink g r pr).len x=g.len x := by
  change r*(r⁻¹*g.len x)=_
  rw [←mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt pr),one_mul]

theorem Clip.pos (c : Clip A b g r) (pb : 0<b) : 0<r := by
  have := c.cutoff; have := Rat.natCast_pos.mpr pb; grind

theorem Clip.small (c : Clip A b g r) (pr : 0<r) (x : VecQ m) (w : g.len x≤(b:Rat)) :
    (shrink g r pr).len x ≤ 1 := by
  apply Rat.le_of_mul_le_mul_left _ pr
  rw [recover,Rat.mul_one]; exact Rat.le_trans w c.cutoff

theorem Clip.ready (c : Clip A b g r) (pr : 0<r)
    (hg : Ready (T:=T) p K A D g) (pb : 0<b) :
    Ready (T:=T) p K A (gap m K * D * b) (shrink g r pr) := by
  have ctl (u : End m) (s : controls K g u) : controls K (shrink g r pr) u := by
    intro x; apply Rat.le_of_mul_le_mul_left _ pr
    rw [recover,←mul_assoc,Rat.mul_comm r,mul_assoc,recover]
    exact s x
  refine ⟨?_,⟨ctl _ hg.control.time,fun i=>ctl _ (hg.control.mark i)⟩,?_⟩
  · obtain ⟨a,pa,z⟩ := hg.proper
    exact ⟨a*r,Rat.mul_pos pa pr,fun x=>by rw [mul_assoc,recover]; exact z x⟩
  · have small : Lower A (D*b) (shrink g r pr) := by
      intro x hx ne
      apply Rat.le_of_mul_le_mul_left _ pr
      rw [Rat.mul_one,←mul_assoc,Rat.mul_comm r,mul_assoc,recover,Rat.natCast_mul]
      have t := hg.lower x hx ne
      have u := Rat.mul_le_mul_of_nonneg_left t (Rat.natCast_nonneg (a:=b))
      have w : (b:Rat) ≤ (D:Rat)*(b:Rat)*g.len x := by
        rw [Rat.mul_comm (D:Rat),Rat.mul_assoc]; simpa only [Rat.mul_one] using u
      apply Rat.le_trans (c.min x hx ne)
      have hd : 0<D := by
        by_cases f : D=0
        · rw [f] at t; simp at t; contradiction
        · omega
      have m1 : (1:Rat) ≤ ((D*b:Nat):Rat) := Rat.natCast_le_natCast.mpr (Nat.mul_pos hd pb)
      rw [Rat.natCast_mul] at m1
      have := Rat.mul_le_mul_of_nonneg_right m1 (g.nonneg x)
      grind
    apply small.weaken
    rw [Nat.mul_assoc]
    simpa using Nat.mul_le_mul_right (D*b) (show 1≤gap m K from gap_pos _ _)

theorem clip_order (c : Clip A b g r) (e : Clip A b h t)
    (u : ∀ x,g.len x≤h.len x) (w : ∀ x,h.len x≤2*g.len x) : r≤t ∧ t≤2*r := by
  obtain ⟨x,hx,nx,z⟩ := e.attained
  obtain ⟨y,hy,ny,v⟩ := c.attained
  have := c.min x hx nx; have := e.min y hy ny
  have := u x; have := w y; have := c.cutoff; have := e.cutoff
  have := Rat.natCast_nonneg (a:=b)
  grind

theorem clip_close_up (c : Clip A b g r) (e : Clip A b h t) (pr : 0<r) (pt : 0<t)
    (u : ∀ x,g.len x≤h.len x) (w : ∀ x,h.len x≤2*g.len x) :
    Close (shrink g r pr) (shrink h t pt) := by
  obtain ⟨l,j⟩ := clip_order c e u w
  constructor
  · intro x
    apply Rat.le_of_mul_le_mul_left _ pr
    rw [recover]
    apply Rat.le_trans (u x)
    have a := Rat.mul_le_mul_of_nonneg_right j ((shrink h t pt).nonneg x)
    rw [recover] at a
    exact Rat.le_trans a (by grind)
  · intro x
    apply Rat.le_of_mul_le_mul_left _ pt
    rw [recover]
    apply Rat.le_trans (w x)
    have a := Rat.mul_le_mul_of_nonneg_right l ((shrink g r pr).nonneg x)
    rw [recover] at a
    grind

theorem clip_close (c : Clip A b g r) (e : Clip A b h t) (pr : 0<r) (pt : 0<t)
    (z : Close g h ∧ ((∀ x,g.len x≤h.len x) ∨ (∀ x,h.len x≤g.len x))) :
    Close (shrink g r pr) (shrink h t pt) := by
  rcases z.2 with u|u
  · exact clip_close_up c e pr pt u z.1.2
  · have y := clip_close_up e c pt pr u z.1.1; exact ⟨y.2,y.1⟩

end SFTDimension.ClockTrace.Flex.Frame
