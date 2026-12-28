import SFTDimension.FlexNeighbors

/-! A purely local sufficient condition for coverage. A single predicate
specifies the eligible charts on each actual lattice, so the two ladders
meet at the same lattice without requiring a common preferred basis. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open FilteredRadical
variable {n m : Nat} {T : Setup n} {a : RingQ T} {p q : Node m (count T)}
local notation "E" => End.encoding m
variable (L : Frame T a p) (b : Nat) (v : Arrow (End.encoding m) p q)

def used (A : Lat m) := ∃ i,
  A=chain ((E).time p) (pull 1) (pull v.unit.val) i ∨
  A=chain ((E).time p) (pull v.unit.val) (pull 1) i

structure LocalGeometry where
  eligible : Lat m → (L.graph b).Node → Prop
  origin : eligible (pull 1) (L.graph b).root
  goal : eligible (pull v.unit.val) ⟨q,v⟩
  mesh : ∀ A, used v A → ∀ u w, eligible A u → eligible A w → (L.graph b).Mesh u w
  bridge : ∀ A B, used v A → used v B → Adjacent ((E).time p) A B →
    ∃ u w, eligible A u ∧ eligible B w ∧
      (L.graph b).Transition u w ∧ (L.graph b).Transition w u

namespace LocalGeometry
variable {L b v} (h : LocalGeometry L b v)

def live (A : Lat m) := ∃ u, h.eligible A u ∧ (L.graph b).Attained u

theorem reach {A : Lat m} (u : used v A) (s : h.live A)
    {w} (k : h.eligible A w) : (L.graph b).Attained w := by
  obtain ⟨x,g,t⟩ := s
  exact (h.mesh A u x w g k).advance t

theorem cross {A B : Lat m} (u : used v A) (w : used v B)
    (adj : Adjacent ((E).time p) A B) : h.live A ↔ h.live B := by
  obtain ⟨x,y,hx,hy,f,g⟩ := h.bridge A B u w adj
  exact ⟨fun l=>⟨y,hy,f.advance (h.reach u l hx)⟩,
    fun l=>⟨x,hx,g.advance (h.reach w l hy)⟩⟩

theorem descend (A B : Lat m) (sa : Stable ((E).time p) A) (sb : Stable ((E).time p) B)
    (u : ∀ i,used v (chain ((E).time p) A B i)) (k : Nat) :
    h.live (chain ((E).time p) A B k) ↔ h.live (chain ((E).time p) A B 0) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (h.cross (u _) (u _) (adjacent sa sb k)).trans ih

include h in
theorem walk : ∃ k, (L.graph b).Walk (L.graph b).start v k := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := common_stages v
  have t : Stable ((E).time p) (pull 1) := pull_time (T:=T) (Arrow.id p)
  have f := h.descend _ _ t (pull_time v) (fun k=>⟨k,.inl rfl⟩) i
  have g := h.descend _ _ (pull_time v) t (fun k=>⟨k,.inr rfl⟩) j
  rw [hi,middle] at f
  rw [hj] at g
  have b₀ : h.live (pull 1) := ⟨_,h.origin,(L.graph b).attained_root⟩
  have endPt := h.reach ⟨j,.inr hj.symm⟩ (g.mpr (f.mp b₀)) h.goal
  obtain ⟨w,sub,eq,he⟩ := ((L.graph b).attained_iff v).mp endPt
  exact ⟨w.length,he ▸ (L.graph b).directed_end w sub eq⟩

end LocalGeometry

theorem covers_of_local (h : ∀ u : Arrow E p q, Nonempty (LocalGeometry L b u)) :
    L.Covers b q := by
  intro u
  obtain ⟨g⟩ := h u
  exact g.walk

end SFTDimension.ClockTrace.Flex.Frame
