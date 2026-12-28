import SFTDimension.ClockUnit
import SFTDimension.CornerCoordinateEvaluation

/-! Ordinary right ideals of the computed quotient order. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring OrderGraph.RationalCoordinate
open OrderGraph.Normalization (plus scale)
open OrderGraph.CornerCoordinateEvaluation (Scalars)
variable {n : Nat} (T : End n)

def rawScalar (k : Rat) : Algebra T :=
  ⟨End.scalar k,End.ext (funext fun x => T.lin.mul k x)⟩

def scalars : Scalars (RingQ T) where
  re k := proj T (rawScalar T k)
  central k b := by
    obtain ⟨y,rfl⟩ := (quotient_image T).onto b
    rw [←(quotient_image T).mul,←(quotient_image T).mul]
    exact congrArg _ (Subtype.ext (End.ext (funext fun x => (y.val.lin.mul k x).symm)))

theorem coords_scale (k : Rat) (a : RingQ T) :
    coords T ((scalars T).re k*a)=scale k (coords T a) := by
  obtain ⟨y,rfl⟩ := (quotient_image T).onto a
  change coords T (proj T (rawScalar T k)*proj T y)=_
  rw [←(quotient_image T).mul,coords_proj,coords_proj]
  exact (FreeCoordinateElimination.MatrixRows.shadow_linear _).mul k (pack y.val)

theorem coords_add (a b : RingQ T) :
    coords T (a+b)=plus (coords T a) (coords T b) := rfl

theorem scale_cancel {k : Rat} (h : k ≠ 0) {m : Nat} {x y : VecQ m}
    (eq : scale k x=scale k y) : x=y := by
  funext i
  have t := congrArg (fun z : Rat=> k⁻¹*z) (congrFun eq i)
  simpa only [scale,←mul_assoc,Rat.inv_mul_cancel _ h,one_mul] using t

structure Ideal where
  e : RingQ T
  idem : e*e=e
  ord : (ordinary T).mem e

namespace Ideal
variable {T} (D : Ideal T)

def basis := RationalLatticeBasis.basis (idealList T D.e)
abbrev rank := D.basis.rank

def value (x : Vec D.rank) := decode T (D.basis.embed x)

theorem properties (x : Vec D.rank) :
    (ordinary T).mem (D.value x) ∧ D.e*D.value x=D.value x ∧
      coords T (D.value x)=D.basis.embed x := by
  obtain ⟨a,ha,ea,h⟩ := (ideal_iff T D.e D.idem D.ord _).mp (D.basis.inside x)
  have eq : D.value x=a := by rw [value,←h,decode_coords]
  rw [eq]
  exact ⟨ha,ea,h⟩

theorem encoded (x : Vec D.rank) : coords T (D.value x)=D.basis.embed x :=
  (D.properties x).2.2

theorem injective : Function.Injective D.value := by
  intro x y h
  apply D.basis.injective
  rw [←D.encoded,←D.encoded,h]

theorem add (x y : Vec D.rank) :
    D.value (fun i=>x i+y i)=D.value x+D.value y := by
  apply coords_inj T
  rw [coords_add,D.encoded,D.encoded,D.encoded,D.basis.add]

def readZ (a : RingQ T) := D.basis.read (coords T a)

theorem roundtrip (a : RingQ T) (ha : (ordinary T).mem a) (ea : D.e*a=a) :
    D.value (D.readZ a)=a := by
  apply coords_inj T
  rw [D.encoded]
  exact D.basis.right _ ((ideal_iff T _ D.idem D.ord _).mpr ⟨a,ha,ea,rfl⟩)

theorem actZ (a : RingQ T) (ha : (ordinary T).mem a) (x : Vec D.rank) :
    D.value (D.readZ (D.value x*a))=D.value x*a := by
  apply D.roundtrip
  · exact (ordinary T).mul (D.properties x).1 ha
  · rw [←mul_assoc,(D.properties x).2.1]

def mark (a : RingQ T) (ha : (ordinary T).mem a) : Signed.ZMat D.rank D.rank where
  act x := D.readZ (D.value x*a)
  add x y i := by
    refine congrFun (f:=fun j=>D.readZ (D.value (fun k=>x k+y k)*a) j)
      (g:=fun j=>D.readZ (D.value x*a) j+D.readZ (D.value y*a) j) ?_ i
    apply D.injective
    rw [D.actZ _ ha,D.add,D.add,D.actZ _ ha,D.actZ _ ha,right_distrib]

def node {r : Nat} (ht : (ordinary T).mem (time T)) (b : Fin r → RingQ T)
    (hb : ∀ i, (ordinary T).mem (b i)) : OrderGraph.Node D.rank r :=
  (D.mark _ ht,fun i=>D.mark _ (hb i))

end Ideal
end SFTDimension.ClockTrace
