import SFTDimension.FlexPreparation

/-! A single layer of marked images suffices to generate the invariant
span. This uses the span of the entire rational order by the actual
marks, not merely generation of that order under products. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.CornerCoordinateEvaluation
open OrderGraph.Normalization (zero plus scale)
variable {m n : Nat} {T : Setup n} {a : RingQ T} {p : Node m (count T)}
local notation "E" => End.encoding m

def Orbit (p : Node m (count T)) (x y : VecQ m) :=
  y=x ∨ ∃ i, y=((E).mark p i) x

def orbitCore (p : Node m (count T)) (W : Lat m) : Lat m :=
  fun x=>∀ y, Orbit (T:=T) p x y → W y

theorem core_space {W : Lat m} (hw : Normalization.Space W) :
    Normalization.Space (orbitCore (T:=T) p W) := by
  constructor
  · rintro _ (rfl|⟨i,rfl⟩)
    · exact hw.zero
    · rw [((E).mark p i).lin.zero]; exact hw.zero
  · rintro x y hx hy _ (rfl|⟨i,rfl⟩)
    · exact hw.add (hx _ (.inl rfl)) (hy _ (.inl rfl))
    · rw [((E).mark p i).lin.add]
      exact hw.add (hx _ (.inr ⟨i,rfl⟩)) (hy _ (.inr ⟨i,rfl⟩))
  · rintro k x hx _ (rfl|⟨i,rfl⟩)
    · exact hw.mul k (hx _ (.inl rfl))
    · rw [((E).mark p i).lin.mul]
      exact hw.mul k (hx _ (.inr ⟨i,rfl⟩))

variable (L : Frame T a p)
theorem core_right {W : Lat m} (hw : Normalization.Space W)
    {x : VecQ m} (hx : orbitCore (T:=T) p W x) (b : RingQ T) :
    W (L.rightMap b x) := by
  obtain ⟨l,rfl⟩ := marksSpan T b
  rw [read_comb]
  induction l with
  | nil =>
    change W (End.scalar 0 x)
    rw [End.scalar_zero]; exact hw.zero
  | cons h l ih =>
    obtain ⟨c,i⟩ := h
    exact hw.add (hw.mul c (hx _ (.inr ⟨i,rfl⟩))) ih

include L in
theorem core_stable {W : Lat m} (hw : Normalization.Space W) (i : Fin (count T)) :
    Stable ((E).mark p i) (orbitCore (T:=T) p W) := by
  rintro x hx _ (rfl|⟨j,rfl⟩)
  · exact hx _ (.inr ⟨i,rfl⟩)
  · have eq : ((E).mark p j) (((E).mark p i) x) =
        L.rightMap (marks T i*marks T j) x := by
      apply L.inj
      rw [L.mark_read,L.mark_read,L.rightEval,mul_assoc]
    rw [eq]; exact L.core_right hw hx _

include L in
theorem orbit_span
    (simple : ∀ W : Lat m, Normalization.Space W →
      (∀ i, Stable ((E).mark p i) W) → (∃ y, W y ∧ y≠zero) → ∀ y, W y)
    {x : VecQ m} (ne : x≠zero) (W : Lat m) (hw : Normalization.Space W)
    (incl : ∀ y, Orbit (T:=T) p x y → W y) : ∀ y, W y := by
  have full := simple _ (core_space hw) (L.core_stable hw) ⟨x,incl,ne⟩
  exact fun y=>full y y (.inl rfl)

#print axioms orbit_span
end SFTDimension.ClockTrace.Flex.Frame
