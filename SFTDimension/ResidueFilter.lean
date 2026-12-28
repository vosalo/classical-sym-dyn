import SFTDimension.PowerFilter
import SFTDimension.ResidueDepth

/-! Exact finite test for the second clock, using just the two matrices
modulo the denominator. The graph walk itself need not be stored. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open BetweenLattices LatticeResidues ResidueDepth
variable {m D : Nat} [NeZero D]
local notation "E" => End.encoding m

def residueTest (D : Nat) [NeZero D] (R Z : ZMat m m) : Bool :=
  (List.finRange m).all fun i =>
    decide (modMat R (iter (modMat Z) (depth m D) (LatticeResidues.reduce (m:=D) (unitVec i))) = 0)

private theorem mod_power (Z : ZMat m m) (k : Nat) (x : Vec m) :
    iter (modMat Z) k (LatticeResidues.reduce (m:=D) x) = LatticeResidues.reduce (Z.iter k x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter,ih,modMat_reduce]; rfl

variable {R Z : ZMat m m} {M : End m}

private theorem divisible (h : End.scalar ((D:Int):Rat) * M = End.integralMap R)
    (x : Vec m) :
    Ordinary (M (End.castVec x)) ↔ LatticeResidues.reduce (m:=D) (R x) = 0 := by
  have eq (i : Fin m) : ((D:Int):Rat) * M (End.castVec x) i = (R x i : Rat) := by
    change (End.scalar ((D:Int):Rat) * M : End m) (End.castVec x) i = _
    rw [h,End.integral_eval]; rfl
  rw [reduce_zero_iff]
  constructor
  · rintro ⟨y,e⟩
    refine ⟨y,?_⟩
    funext i
    apply Rat.intCast_inj.mp
    rw [←eq,e,Rat.intCast_mul]; rfl
  · rintro ⟨y,e⟩
    refine ⟨y,?_⟩
    funext i
    have a := eq i
    rw [e,Rat.intCast_mul] at a
    have nz : ((D:Int):Rat) ≠ 0 :=
      fun g => NeZero.ne D (Int.ofNat_inj.mp (Rat.intCast_eq_zero_iff.mp g))
    have a := congrArg (fun t : Rat => t / ((D:Int):Rat)) a
    dsimp only at a
    rw [Rat.mul_comm,Rat.mul_div_cancel nz,Rat.mul_comm,Rat.mul_div_cancel nz] at a
    exact a

private theorem mod_stage (h : End.scalar ((D:Int):Rat) * M = End.integralMap R)
    (Z : ZMat m m) (k : Nat) (x : Vec m) :
    Ordinary ((M * End.integralMap Z ^ k) (End.castVec x)) ↔
      modMat R (iter (modMat Z) k (LatticeResidues.reduce (m:=D) x)) = 0 := by
  rw [mod_power,modMat_reduce,←End.integral_power]
  change Ordinary (M (End.integralMap (Z.iter k) (End.castVec x))) ↔ _
  rw [End.integral_eval,divisible h]

theorem residueTest_iff (h : End.scalar ((D:Int):Rat) * M = End.integralMap R)
    (Z : ZMat m m) :
    residueTest D R Z = true ↔ (E).IntEntry (M * End.integralMap Z ^ depth m D) := by
  rw [residueTest,List.all_eq_true,integral_basis_iff]
  simp only [List.mem_finRange,decide_eq_true_eq,forall_const]
  exact forall_congr' (fun i => by rw [←End.cast_basis,mod_stage h])

theorem residueTest_exact (h : End.scalar ((D:Int):Rat) * M = End.integralMap R)
    (Z : ZMat m m) :
    residueTest D R Z = true ↔ ∃ k : Nat, (E).IntEntry (M * End.integralMap Z ^ k) := by
  rw [residueTest_iff h]
  refine ⟨fun g => ⟨_,g⟩,?_⟩
  rintro ⟨k,g⟩
  have u : ∀ x : Residues m D, modMat R (iter (modMat Z) k x) = 0 := by
    intro x
    rw [←reduce_rep x,←mod_stage h]
    exact integral_preserves g ⟨_,rfl⟩
  have t := (residue Z (fun x : Residues m D => modMat R x = 0)).mp ⟨k,u⟩
  apply (integral_basis_iff _).mpr
  intro i
  rw [←End.cast_basis,mod_stage h]
  exact t _

theorem clears_test (z : End m) (F G : U (End m))
    (h : End.scalar ((D:Int):Rat) * (G.val * F.back) = End.integralMap R)
    (clock : End.integralMap Z * F.val = F.val * z) :
    Clears z (pull F.val) (pull G.val) ↔ residueTest D R Z = true := by
  rw [clears_iff_integral,residueTest_exact h]
  apply exists_congr
  intro k
  have e : F.back * End.integralMap Z = z * F.back := by
    have a := congrArg (fun t => F.back*t*F.back) clock
    dsimp only at a
    rw [←mul_assoc, mul_assoc (F.back * _),F.r,mul_one,←mul_assoc,F.l,one_mul] at a
    exact a
  rw [mul_assoc G.val F.back,inter_pow e,←mul_assoc]

#print axioms residueTest_iff
#print axioms residueTest_exact
#print axioms clears_test
end SFTDimension.ClockTrace.Flex.Frame
