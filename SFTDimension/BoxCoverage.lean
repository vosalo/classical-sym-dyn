import SFTDimension.QuantBox
import SFTDimension.SlicePath
import SFTDimension.BoxFinish
import SFTDimension.BoxWords

/-!
The sum of the input orders is always enough. For each pair, the
missing-period image stabilizes at a finite coefficient height. This
is a statement in Prop. Finite stabilization does not by itself give
a way to detect stabilization.
-/
namespace SFTDimension.SignedBox
open Signed Signed.Effective OrbitCount Signed.Transport ArithMixReduce Topology
variable {d e D H J : Nat} {X : Mat d d} {Y : Mat e e}

theorem Covers.raise (c : Covers X Y D H) (h : H ≤ J) : Covers X Y D J := by
  intro U
  obtain ⟨u,p,q,r⟩ := c U
  exact ⟨u,p.raise (Nat.le_refl _) h,q,r⟩

theorem Hit.raise (c : Hit X Y D H) (h : H ≤ J) : Hit X Y D J := by
  obtain ⟨U,u,p,q,r,s⟩ := c
  exact ⟨U,u,p,q.raise (Nat.le_refl _) h,r,s⟩

private theorem finite_height (l : List (Iso X Y)) :
    ∃ H, ∀ U ∈ l, ∃ u : Transport (integral X) (integral Y),
      Chain X Y (d+e) H (integral Y) u ∧ u.Positive ∧
        ∀ i, 0 < i → u.val i = chi U i := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons U l ih =>
    obtain ⟨J,g⟩ := ih
    obtain ⟨w,act⟩ := Data.covers U
    obtain ⟨H,c⟩ := chain_of_transport (ofData w)
    refine ⟨H+J,fun V m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,c.raise (Nat.le_refl _) (by omega),positive_of_data w,
        fun i hi => (ofData_val w hi).trans (chi_ext _ _ act hi)⟩
    · obtain ⟨u,p,q,r⟩ := g V m
      exact ⟨u,p.raise (Nat.le_refl _) (by omega),q,r⟩

theorem some_cover (X : Mat d d) (Y : Mat e e) :
    ∃ H, Covers X Y (d+e) H := by
  by_cases g : Nonempty (Iso X Y)
  · obtain ⟨U⟩ := g
    obtain ⟨l,a⟩ := DenseImage.finite U
    obtain ⟨H,b⟩ := finite_height l
    refine ⟨H,fun V => ?_⟩
    obtain ⟨W,m,w⟩ := a V
    obtain ⟨u,c,p,h⟩ := b W m
    exact ⟨u,c,p,fun i hi => (h i (by have := hi.1; omega)).trans (w i hi).symm⟩
  · exact ⟨0,fun U => (g ⟨U⟩).elim⟩

theorem scan_hit (x : Primitive X) (y : Primitive Y) (one : 1 ≤ H) :
    scan X Y D H x y = true ↔ Hit X Y D H := by
  rw [scan_iff x y]
  let M := network X Y D H
  constructor
  · rintro ⟨w,hw,eq,ok⟩
    let v := M.finish w eq
    exact ⟨(v.ordinary x y).iso,(v.normalize x y).val,ok,
      (Chain.finish one hw eq).normalize one x y,(v.normalize x y).property.1,
      fun i hi => (positiveData_val _ _ (by have := hi.1; omega : 0 < i)).symm⟩
  rintro ⟨U,u,p,c,h,g⟩
  obtain ⟨w,hw,eq,align⟩ := c.word
  refine ⟨w,hw,eq,?_⟩
  obtain ⟨s,act⟩ := Data.covers U
  have v : Compatible s.iso := by
    obtain ⟨z,hz,f⟩ := p
    exact ⟨z,hz,fun i hi z0 => (chi_ext _ _ act (by omega)).trans (f i hi z0)⟩
  have good := (M.finish w eq).positive_of_ahead x y (ahead_aligned align.symm (pos_ahead h))
  refine JointSigned.same_compatible x y s _ ?_ v
  intro i hi
  have pi : 0 < i := by have := hi.1; omega
  rw [ordinary_exact _ x y good pi,align.val_eq pi,g i hi,chi_ext _ _ act pi]

theorem scan_eventual (x : Primitive X) (y : Primitive Y) :
    (∃ U : Iso X Y, Compatible U) ↔
      ∃ k, ∀ n ≥ k, scan X Y (d+e) (n+1) x y = true := by
  constructor
  · intro yes
    obtain ⟨H,c⟩ := some_cover X Y
    exact ⟨H,fun n le => (scan_hit x y (by omega)).mpr ((c.hit yes).raise (by omega))⟩
  · rintro ⟨k,w⟩
    obtain ⟨U,_,ok,_⟩ := (scan_hit x y (Nat.succ_pos k)).mp (w k (Nat.le_refl k))
    exact ⟨U,ok⟩

open LagModulus UniformBox

def stages : Stages := fun k =>
  restrict (fun {i j} A B x y => scan A B (i+j) (k+1) x y)

/-- For fixed ordinary lag L, a height sufficient for every pair
passing that lag is effectively obtainable by a uniform finite cover. -/
theorem stage_enough (L : Nat) : Enough (compatibleAt L) stages := by
  intro i j A B ok
  obtain ⟨⟨x,y⟩,pass⟩ := at_iff.mp ok
  obtain ⟨k,w⟩ := (scan_eventual x y).mp ((eventual x y).mp ⟨L,pass⟩)
  refine ⟨k,fun n le => restrict_iff.mpr ⟨x,y,?_⟩⟩
  exact w n le

def lagToHeight (i j c L : Nat) : Nat :=
  UniformBox.bound (compatibleAt L) stages (stage_enough L) i j c + 1

theorem height_works {c L : Nat} (x : Primitive X) (y : Primitive Y)
    (cx : cap X ≤ c) (cy : cap Y ≤ c) (ok : bounded X Y L = true) :
    Hit X Y (d+e) (lagToHeight d e c L) := by
  have s := bound_works (stage_enough L) cx cy (at_iff.mpr ⟨⟨x,y⟩,ok⟩)
  obtain ⟨x',y',h⟩ := restrict_iff.mp s
  exact (scan_hit x' y' (Nat.succ_pos _)).mp h

/-- This is the reverse algorithm to HeightRule.limit. Neither
direction requires an assumption about positive realization. -/
def fromLimit (l : Limit) : HeightRule where
  height i j c := lagToHeight i j c (l.lag i j c)
  valid A B x y cx cy h := height_works x y cx cy (l.valid A B x y cx cy h)

def fromSolver (f : Combine.Solver) (g : Combine.Correct f) : HeightRule :=
  fromLimit (ofSolver f g).limit

end SFTDimension.SignedBox
