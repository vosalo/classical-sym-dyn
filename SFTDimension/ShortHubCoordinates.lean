import SFTDimension.ShortHubMatch

/-!
Coordinate form of the short-return matching between distinct ORIGINAL
unit presentations. Its least-period point permutation commutes at
time one; no choice of phase origin enters the matching.
-/
namespace SFTDimension.Rectangle.Retiming.HubRenewal
open PeriodBound Periodic PeriodicAction
noncomputable section

variable {d e K n : Nat} {A : Counts d} {o : Fin d}
variable {M : Mat e e} {u : e≤d}

def HubIndex (p : TilingIso (unit M u) (lab A)) (o : Fin d) (n : Nat) :=
  {x : Index M n // ∃ t,Visit o (rawIndex p n x) t}

def HubIndex.step {p : TilingIso (unit M u) (lab A)} (x : HubIndex p o n) : HubIndex p o n :=
  ⟨Periodic.step x.val,by
    obtain ⟨t,h⟩:=x.property
    refine ⟨t-1,?_⟩
    unfold rawIndex
    rw [OrbitCount.decode_step,Supply.toRaw_shift]
    unfold Visit shift
    rwa [show t-1+1=t by omega]⟩

def toHubPoints {p : TilingIso (unit M u) (lab A)} (x : HubIndex p o n) : HubPoints A o n :=
  ⟨rawIndex p n x.val,rawIndex_tiled p n x.val,by
    unfold rawIndex
    rw [←Supply.toRaw_shift,(OrbitCount.decode M n x.val).property.2.1],x.property⟩

theorem toHubPoints_inj (p : TilingIso (unit M u) (lab A)) :
    Function.Injective (toHubPoints (p:=p) (o:=o) (n:=n)) := by
  intro x y he
  apply Subtype.ext
  apply OrbitCount.decode_injective M n
  apply Subtype.ext
  apply Supply.toRaw_inj p
  exact congrArg Subtype.val he

theorem toHubPoints_step {p : TilingIso (unit M u) (lab A)} (x : HubIndex p o n) :
    toHubPoints x.step=(toHubPoints x).translate 1 := by
  apply Subtype.ext
  unfold toHubPoints HubPoints.translate HubIndex.step rawIndex
  dsimp
  rw [OrbitCount.decode_step,Supply.toRaw_shift]

variable {f : Nat} {B : Counts d} {N : Mat f f} {v : f≤d}
variable (a : Good A) (Bgood : Good B)
variable (fa : IsolateShort.FiniteTable A) (fb : IsolateShort.FiniteTable B)
variable (s : ShortBijections A B o (K+1)) (hn : 0<n) (bound : n≤K+1)
variable (p : TilingIso (unit M u) (lab A)) (q : TilingIso (unit N v) (lab B))

include a Bgood fa fb hn bound in
theorem coordinate_exists (x : HubIndex p o n) :
    ∃ y : HubIndex q o n,
      toHubPoints y=matchAct a Bgood fa fb s hn bound (toHubPoints x) := by
  let X := toHubPoints x
  let Y := matchAct a Bgood fa fb s hn bound X
  obtain ⟨y,hy⟩:=Supply.toRaw_surj q Y.property.1
  have ly : Least y n := by
    refine ⟨hn,?_,?_⟩
    · apply Supply.toRaw_inj q
      rw [Supply.toRaw_shift,hy,Y.property.2.1]
    · intro k hk hkn h
      have z : shift (Y.val) k=Y.val := by rw [←hy,←Supply.toRaw_shift,h]
      have z' := (matchAct_period a Bgood fa fb s hn bound X k).mpr z
      have eq : ((OrbitCount.decode M n x.val).val).shift k=(OrbitCount.decode M n x.val).val := by
        apply Supply.toRaw_inj p
        rw [Supply.toRaw_shift]
        exact z'
      exact (OrbitCount.decode M n x.val).property.2.2 k hk hkn eq
  refine ⟨⟨locate ly,?_⟩,?_⟩
  · unfold rawIndex; rw [located ly,hy]; exact Y.property.2.2
  · apply Subtype.ext
    unfold toHubPoints rawIndex
    dsimp; rw [located ly,hy]; rfl

include a Bgood fa fb hn bound in
def coordinateMatch (x : HubIndex p o n) : HubIndex q o n :=
  Classical.choose (coordinate_exists a Bgood fa fb s hn bound p q x)

theorem coordinateMatch_spec (x : HubIndex p o n) :
    toHubPoints (coordinateMatch a Bgood fa fb s hn bound p q x)=
      matchAct a Bgood fa fb s hn bound (toHubPoints x) :=
  Classical.choose_spec (coordinate_exists a Bgood fa fb s hn bound p q x)

theorem coordinateMatch_corresponds (x : HubIndex p o n) :
    Corresponds s (rawIndex p n x.val)
      (rawIndex q n (coordinateMatch a Bgood fa fb s hn bound p q x).val) := by
  have e := congrArg Subtype.val (coordinateMatch_spec a Bgood fa fb s hn bound p q x)
  change rawIndex q n _=(matchAct a Bgood fa fb s hn bound (toHubPoints x)).val at e
  rw [e]
  exact matchAct_corresponds a Bgood fa fb s hn bound (toHubPoints x)

theorem coordinateMatch_flip (x : HubIndex p o n) :
    coordinateMatch Bgood a fb fa s.flip hn bound q p
      (coordinateMatch a Bgood fa fb s hn bound p q x)=x := by
  apply toHubPoints_inj p
  rw [coordinateMatch_spec,coordinateMatch_spec,matchAct_flip]

def coordinateBijection : Bijection (HubIndex p o n) (HubIndex q o n) :=
  ⟨coordinateMatch a Bgood fa fb s hn bound p q,coordinateMatch Bgood a fb fa s.flip hn bound q p,
    coordinateMatch_flip a Bgood fa fb s hn bound p q,by
      intro y
      have h := coordinateMatch_flip Bgood a fb fa s.flip hn bound q p y
      rwa [flip_flip] at h⟩

theorem coordinateMatch_step (x : HubIndex p o n) :
    coordinateMatch a Bgood fa fb s hn bound p q x.step=
      (coordinateMatch a Bgood fa fb s hn bound p q x).step := by
  apply toHubPoints_inj q
  rw [coordinateMatch_spec,toHubPoints_step,matchAct_shift,toHubPoints_step,coordinateMatch_spec]

#print axioms coordinateBijection
#print axioms coordinateMatch_step
#print axioms coordinateMatch_corresponds
end
end SFTDimension.Rectangle.Retiming.HubRenewal
