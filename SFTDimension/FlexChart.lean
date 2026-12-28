import SFTDimension.FlexMarks
import SFTDimension.RationalLatticeExtension

/-! A rational chart with exact ordinary lattice, constructed from an
ordinary idempotent and an integral clock alone. -/
namespace SFTDimension.ClockTrace.Flex
open Lean.Grind Semiring OrderGraph.RationalCoordinate
open OrderGraph.Normalization (plus scale)
open OrderGraph.CornerCoordinateEvaluation (Chart)
open OrderGraph.CoordinateClearance (Ordinary)
variable {n : Nat} {T : Setup n}
namespace Ideal
variable (D : Ideal T)

def readQ (x : VecQ D.rank) := decode T (D.basis.extend x)

theorem read_cast (x : Vec D.rank) : D.readQ (End.castVec x)=D.value x := by
  rw [readQ,D.basis.extend_cast]; rfl

theorem extended (a : RingQ T) (h : ∀ x, a*D.value x=D.value x)
    (x : VecQ D.rank) : coords T (a*D.readQ x)=D.basis.extend x := by
  obtain ⟨d,z,hd,hz⟩ := RationalLatticeBasis.clear x
  change left T a (D.basis.extend x)=_
  apply scale_cancel hd
  rw [←(left T a).lin.mul,←D.basis.extend_scale,hz,D.basis.extend_cast]
  change coords T (a*D.value z)=_
  rw [h,D.encoded]

theorem represented (x : VecQ D.rank) : coords T (D.readQ x)=D.basis.extend x := by
  simpa only [one_mul] using D.extended 1 (fun _=>one_mul _) x

theorem supported (x : VecQ D.rank) : D.e*D.readQ x=D.readQ x :=
  coords_inj T ((D.extended _ (fun z=>(D.properties z).2.1) x).trans (D.represented x).symm)

theorem injQ : Function.Injective D.readQ := by
  intro x y h
  apply D.basis.extend_inj
  rw [←D.represented,←D.represented,h]

theorem addQ (x y : VecQ D.rank) : D.readQ (plus x y)=D.readQ x+D.readQ y := by
  apply coords_inj T
  rw [coords_add,D.represented,D.represented,D.represented,D.basis.extend_add]

theorem scaleQ (a : Rat) (x : VecQ D.rank) :
    D.readQ (scale a x)=(scalars T).re a*D.readQ x := by
  apply coords_inj T
  rw [coords_scale,D.represented,D.represented,D.basis.extend_scale]

theorem integralQ (x : VecQ D.rank) : Ordinary x ↔ (ordinary T).mem (D.readQ x) := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [D.read_cast]
    exact (D.properties z).1
  · intro h
    exact ⟨D.readZ (D.readQ x),D.injQ (by rw [D.read_cast,D.roundtrip _ h (D.supported x)])⟩

def recover (y : RingQ T) :=
  let d := factor T y
  scale d⁻¹ (End.castVec (D.readZ ((scalars T).re d*y)))

theorem recover_eq (y : RingQ T) (hy : D.e*y=y) : D.readQ (D.recover y)=y := by
  have he : D.e*((scalars T).re (factor T y)*y)=(scalars T).re (factor T y)*y := by
    rw [←mul_assoc,←(scalars T).central,mul_assoc,hy]
  unfold recover
  rw [D.scaleQ,D.read_cast,D.roundtrip _ (clearOrdinary T y) he]
  apply coords_inj T
  rw [coords_scale,coords_scale]
  funext i
  simp only [scale,←mul_assoc,Rat.inv_mul_cancel _ (factor_nz T y),one_mul]

def project (y : RingQ T) := D.recover (D.e*y)

theorem project_eq (y : RingQ T) : D.readQ (D.project y)=D.e*y :=
  D.recover_eq _ (by rw [←mul_assoc,D.idem])

theorem mark_eval (a : RingQ T) (ha : (ordinary T).mem a) (x : VecQ D.rank) :
    D.readQ (End.integralMap (D.mark a ha) x)=D.readQ x*a := by
  obtain ⟨d,z,hd,hz⟩ := RationalLatticeBasis.clear x
  apply coords_inj T
  apply scale_cancel hd
  rw [←coords_scale,←coords_scale,←D.scaleQ,←(End.integralMap _).lin.mul,←mul_assoc,
    ←D.scaleQ,hz,End.integral_eval,D.read_cast,D.read_cast]
  exact congrArg _ (D.actZ a ha z)

def chart (ht : (ordinary T).mem (time T)) :
    Chart (scalars T) (ordinary T) (timeUnit T) (marks T) D.e
      (D.node ht (marks T) (marksOrd T)) where
  read := D.readQ
  coords := D.project
  read_add := D.addQ
  coords_add x y := D.injQ (by rw [D.project_eq,D.addQ,D.project_eq,D.project_eq,left_distrib])
  read_scale := D.scaleQ
  coords_scale a x := D.injQ (by
    rw [D.project_eq,D.scaleQ,D.project_eq,←mul_assoc,←(scalars T).central,mul_assoc])
  support := D.supported
  left x := D.injQ (by rw [D.project_eq,D.supported])
  right h := (D.project_eq _).trans h
  idem := D.idem
  eOrd := D.ord
  ordinary := D.integralQ
  time_read := D.mark_eval _ ht
  mark_read i := D.mark_eval _ (marksOrd T i)

end Ideal
end SFTDimension.ClockTrace.Flex
