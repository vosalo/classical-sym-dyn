import SFTDimension.FlexSplitting

/-! Every prescribed arrow determines two explicit chains of neighboring
lattices, finite sums of images of the ordinary lattice. Only the local
change of short bases and the adjacent short frame problem remain. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance
open OrderGraph.Normalization (zero plus)
variable {n m : Nat} {T : Setup n} {a : RingQ T} {p q : Node m (count T)}
local notation "E" => End.encoding m
abbrev Lat (m : Nat) := VecQ m → Prop

def pull (F : End m) : Lat m := fun x=>Ordinary (F x)

theorem ordinary_add {x y : VecQ m} (h : Ordinary x) (g : Ordinary y) :
    Ordinary (plus x y) := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  exact ⟨fun i=>z i+w i,by funext i; simp only [plus,End.castVec,Rat.intCast_add]⟩

theorem pull_zero (F : End m) : pull F zero := by
  unfold pull
  rw [F.lin.zero]
  exact ⟨fun _=>0,by funext i; simp [zero,End.castVec]⟩

theorem pull_closed (F : End m) {x y : VecQ m} (hx : pull F x) (hy : pull F y) :
    pull F (plus x y) := by
  unfold pull
  rw [F.lin.add]
  exact ordinary_add hx hy

def Stable (t : End m) (A : Lat m) := ∀ x, A x→A (t x)

theorem pull_time (v : Arrow E p q) : Stable ((E).time p) (pull v.unit.val) := by
  intro x hx
  change Ordinary ((v.unit.val*(E).time p) x)
  rw [v.time]
  exact integral_preserves (F:=(E).time q) ⟨q.1,rfl⟩ hx

def chain (t : End m) (A B : Lat m) (i : Nat) : Lat m := fun z=>
  ∃ x y, A x ∧ B y ∧ plus x ((t^i) y)=z

def Adjacent (t : End m) (A B : Lat m) :=
  (∀ x,A x→B x) ∧ ∀ x,B x→A (t x)

theorem adjacent {t : End m} {A B : Lat m} (sa : Stable t A) (sb : Stable t B) (i : Nat) :
    Adjacent t (chain t A B (i+1)) (chain t A B i) := by
  constructor
  · rintro _ ⟨x,y,h,g,rfl⟩
    exact ⟨x,t y,h,sb _ g,by rw [pow_succ]; rfl⟩
  · rintro _ ⟨x,y,h,g,rfl⟩
    exact ⟨t x,y,sa _ h,g,by rw [t.lin.add,pow_succ,←End.pow_comm_self]; rfl⟩

theorem middle (t : End m) (A B : Lat m) : chain t A B 0=chain t B A 0 := by
  have swap (U V : Lat m) (z) (h : chain t U V 0 z) : chain t V U 0 z := by
    obtain ⟨x,y,hx,hy,rfl⟩ := h
    refine ⟨y,x,hy,hx,?_⟩
    rw [pow_zero,one_eval,one_eval]
    funext j; exact AddCommMonoid.add_comm _ _
  exact funext fun z=>propext ⟨swap _ _ z,swap _ _ z⟩

theorem ends (t F G : End m) (k : Nat) (h : ∀ x, pull G x→pull F ((t^k) x)) :
    chain t (pull F) (pull G) k=pull F := by
  funext z; apply propext
  constructor
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact pull_closed _ hx (h y hy)
  · intro hz
    refine ⟨z,zero,hz,pull_zero _,?_⟩
    rw [(t^k).lin.zero]; funext i; exact add_zero _

theorem common_stages (v : Arrow E p q) :
    (∃ i,chain ((E).time p) (pull 1) (pull v.unit.val) i=pull 1) ∧
    (∃ j,chain ((E).time p) (pull v.unit.val) (pull 1) j=pull v.unit.val) := by
  obtain ⟨i,hi⟩ := v.backward
  obtain ⟨j,hj⟩ := v.forward
  constructor
  · refine ⟨i,ends _ _ _ i ?_⟩
    intro x h
    have e := integral_preserves hi h
    change Ordinary (((((E).time p)^i*v.unit.back)*v.unit.val) x) at e
    rw [mul_assoc,v.unit.l,mul_one] at e
    simpa only [pull,one_eval] using e
  · refine ⟨j,ends _ _ _ j ?_⟩
    intro x h
    simp only [pull,one_eval] at h
    change Ordinary ((v.unit.val*((E).time p)^j) x)
    rw [inter_pow v.time]
    exact integral_preserves hj h

end SFTDimension.ClockTrace.Flex.Frame
