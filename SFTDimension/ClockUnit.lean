import SFTDimension.ClockQuotient
import SFTDimension.FreeInverse
import SFTDimension.RationalLatticeBasis
import SFTDimension.LocalizedCornerReadout

/-! Computing the central unit and the actual image order. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring OrderGraph.RationalCoordinate FilteredRadical
open OrderGraph.LocalizedCornerReadout
open FreeCoordinateElimination (choosePreimage ZSpan)
open FreeCoordinateElimination.MatrixRows (shadowGenerators)
variable {n : Nat} (T : End n)

def timeUnit : U (RingQ T) := by
  let F := left T (time T)
  have ex : ∃ x, F x=coords T 1 := by
    obtain ⟨a,h⟩ := inverse_exists T
    refine ⟨coords T a,?_⟩
    change coords T (time T*decode T (coords T a))=coords T 1
    rw [decode_coords,h]
  let z := choosePreimage F.run F.lin (coords T 1) ex
  have e : time T * decode T z.val=1 := coords_inj T z.property
  exact ⟨time T,decode T z.val,(time_central T _).symm.trans e,e⟩

def ordinary : ClosedSpec (RingQ T) where
  mem a := ∃ x : Algebra T, (End.encoding n).IntEntry x.val ∧ proj T x=a
  zero := ⟨0,integer_zero,rfl⟩
  one := ⟨1,(End.encoding n).intEntry_one,rfl⟩
  add := by
    rintro _ _ ⟨x,h,rfl⟩ ⟨y,k,rfl⟩
    exact ⟨x+y,integer_add h k,Subtype.ext ((normal T).add x y)⟩
  neg := by
    rintro _ ⟨x,h,rfl⟩
    exact ⟨-x,integer_neg h,Subtype.ext ((normal T).neg x)⟩
  mul := by
    rintro _ _ ⟨x,h,rfl⟩ ⟨y,k,rfl⟩
    exact ⟨x*y,(End.encoding n).intEntry_mul h k,(quotient_image T).mul x y⟩

theorem ordinary_iff (a : RingQ T) :
    (ordinary T).mem a ↔ ZSpan (shadowGenerators T.entry) (coords T a) := by
  rw [projected_generators]
  exact ⟨fun ⟨x,h,e⟩=>⟨x,h,congrArg _ e⟩,fun ⟨x,h,e⟩=>⟨x,h,coords_inj T e⟩⟩

def idealList (e : RingQ T) := (shadowGenerators T.entry).map (left T e).run

theorem ideal_iff (e : RingQ T) (he : e*e=e) (oe : (ordinary T).mem e) (x : Flat n) :
    ZSpan (idealList T e) x ↔ ∃ a : RingQ T, (ordinary T).mem a ∧ e*a=a ∧ coords T a=x := by
  rw [idealList,ZSpan.map_iff (left T e).lin]
  constructor
  · rintro ⟨y,h,g⟩
    obtain ⟨a,ha,rfl⟩ := (projected_generators T _).mp h
    refine ⟨e*proj T a,(ordinary T).mul oe ⟨a,ha,rfl⟩,by rw [←mul_assoc,he],?_⟩
    change coords T (e*decode T (coords T (proj T a)))=x at g
    rwa [decode_coords] at g
  · rintro ⟨a,ha,h,rfl⟩
    refine ⟨coords T a,(ordinary_iff T a).mp ha,?_⟩
    change coords T (e*decode T (coords T a))=_
    rw [decode_coords,h]

end SFTDimension.ClockTrace
