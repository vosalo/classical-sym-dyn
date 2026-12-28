import SFTDimension.ShortReturnMatch

/-!
The actual clock-preserving periodic bijection between any two weighted
charts having identical counts of based first returns through the
cutoff. No common global conjugacy is assumed. Unique corresponding
tilings imply shift equivariance and exact preservation of least period.
-/
namespace SFTDimension.Rectangle.Retiming.HubRenewal
open HubPaddingSupply.ReturnPrefix Periodic
noncomputable section

variable {d n K : Nat} {A B : Counts d} {o : Fin d}

theorem Corresponds.translate {s : ShortBijections A B o K}
    {X : Words A} {Y : Words B} (h : Corresponds s X Y) (t : Int) :
    Corresponds s (shift X t) (shift Y t) where
  visits i := h.visits (i+t)
  intervals := by
    intro i m G hm Z eqZ
    have H : Gap o X (i+t) m := by
      refine ⟨G.pos,G.left,?_,?_⟩
      · have := G.right
        unfold Visit shift at this
        unfold Visit
        rwa [show i+(m:Int)+t=i+t+(m:Int) by omega] at this
      · intro j jl jr h
        have E : Visit o (shift X t) (j-t) := by
          unfold Visit shift
          rwa [show j-t+t=j by omega]
        exact G.interior (j-t) (by omega) (by omega) E
    have eqW : ∀ l:Int,0≤l→l<(m:Int)→∀ z,Z.val l z↔X (i+t+l) z := by
      intro l lo hi z
      have := eqZ l lo hi z
      unfold shift at this
      rwa [show i+l+t=i+t+l by omega] at this
    intro l lo hi z
    have e := h.intervals H hm Z eqW l lo hi z
    unfold shift
    rwa [show i+l+t=i+t+l by omega]

/-- Short periodic points whose tiling actually hits this designated hub. -/
def HubPoints (A : Counts d) (o : Fin d) (n : Nat) :=
  {X : Words A // Tiled (lab A) X ∧ shift X (n:Int)=X ∧ ∃ t,Visit o X t}

def HubPoints.translate (X : HubPoints A o n) (t : Int) : HubPoints A o n :=
  ⟨shift X.val t,shift_tiled X.property.1 t,by
    funext l z
    have h := congrFun (congrFun X.property.2.1 (l+t)) z
    unfold shift at *
    rwa [show l+(n:Int)+t=l+t+(n:Int) by omega],by
    obtain ⟨j,h⟩:=X.property.2.2
    exact ⟨j-t,by unfold Visit shift; rwa [show j-t+t=j by omega]⟩⟩

variable (a : Good A) (Bgood : Good B)
variable (fa : IsolateShort.FiniteTable A) (fb : IsolateShort.FiniteTable B)
variable (s : ShortBijections A B o (K+1)) (hn : 0<n) (bound : n≤K+1)

include a Bgood fa fb hn bound in
theorem match_exists (X : HubPoints A o n) :
    ∃ Y : Words B, Tiled (lab B) Y ∧ Corresponds s X.val Y ∧
      (∀ t,shift X.val t=X.val↔shift Y t=Y) ∧
      (∀ Z : Words B,Tiled (lab B) Z→Corresponds s X.val Z→Z=Y) :=
  short_return_match o K a Bgood fa fb s X.property.1 hn bound X.property.2.1 X.property.2.2

include a Bgood fa fb s hn bound in
def matchAct (X : HubPoints A o n) : HubPoints B o n :=
  let witness := match_exists a Bgood fa fb s hn bound X
  ⟨Classical.choose witness,(Classical.choose_spec witness).1,
    (((Classical.choose_spec witness).2.2.1 (n:Int)).mp X.property.2.1),by
      obtain ⟨t,h⟩:=X.property.2.2
      exact ⟨t,((Classical.choose_spec witness).2.1.visits t).mpr h⟩⟩

theorem matchAct_corresponds (X : HubPoints A o n) :
    Corresponds s X.val (matchAct a Bgood fa fb s hn bound X).val :=
  (Classical.choose_spec (match_exists a Bgood fa fb s hn bound X)).2.1

theorem matchAct_period (X : HubPoints A o n) (t : Int) :
    shift X.val t=X.val↔shift (matchAct a Bgood fa fb s hn bound X).val t=
      (matchAct a Bgood fa fb s hn bound X).val :=
  (Classical.choose_spec (match_exists a Bgood fa fb s hn bound X)).2.2.1 t

theorem matchAct_unique (X : HubPoints A o n) (Y : Words B)
    (ty : Tiled (lab B) Y) (h : Corresponds s X.val Y) :
    Y=(matchAct a Bgood fa fb s hn bound X).val :=
  (Classical.choose_spec (match_exists a Bgood fa fb s hn bound X)).2.2.2 Y ty h

theorem matchAct_flip (X : HubPoints A o n) :
    matchAct Bgood a fb fa s.flip hn bound (matchAct a Bgood fa fb s hn bound X)=X := by
  apply Subtype.ext
  exact (matchAct_unique Bgood a fb fa s.flip hn bound _ _ X.property.1
    (Corresponds.flip X.property.1 (matchAct_corresponds a Bgood fa fb s hn bound X))).symm

theorem flip_flip (s : ShortBijections A B o (K+1)) : s.flip.flip=s := by
  funext j hj hK
  unfold ShortBijections.flip Bijection.flip
  cases s j hj hK
  rfl

def matchBijection : Bijection (HubPoints A o n) (HubPoints B o n) :=
  ⟨matchAct a Bgood fa fb s hn bound,matchAct Bgood a fb fa s.flip hn bound,
    matchAct_flip a Bgood fa fb s hn bound, by
      intro Y
      have h := matchAct_flip Bgood a fb fa s.flip hn bound Y
      rwa [flip_flip] at h⟩

theorem matchAct_shift (X : HubPoints A o n) (t : Int) :
    matchAct a Bgood fa fb s hn bound (X.translate t)=(matchAct a Bgood fa fb s hn bound X).translate t := by
  apply Subtype.ext
  exact (matchAct_unique a Bgood fa fb s hn bound _ _
    (shift_tiled (matchAct a Bgood fa fb s hn bound X).property.1 t)
    ((matchAct_corresponds a Bgood fa fb s hn bound X).translate t)).symm

#print axioms matchBijection
#print axioms matchAct_shift
#print axioms matchAct_period
end
end SFTDimension.Rectangle.Retiming.HubRenewal
