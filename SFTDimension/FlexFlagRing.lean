import SFTDimension.FlexParts

/-! Intersect a centralizer with the endomorphisms preserving the image
of a specified projector. The projector need not commute with time. -/
namespace SFTDimension.ClockTrace.Flex
open Lean.Grind Semiring OrderGraph.RationalCoordinate OrderGraph.LocalizedCornerReadout
open FreeCoordinateElimination FreeCoordinateElimination.MatrixRows
open OrderGraph.Normalization (Linear plus scale)
open IntegralRounding (sum_add)
open Signed
variable {n : Nat}

def Keeps (J x : End n) := J*(x*J)=x*J

def restrictRing (C J : End n) (id : J*J=J) : ClosedSpec (End n) where
  mem x := C*x=x*C ∧ Keeps J x
  zero := ⟨(centralizer C).zero,by simp only [Keeps,zero_mul,mul_zero]⟩
  one := ⟨(centralizer C).one,by rw [Keeps,one_mul,id]⟩
  add := by
    rintro a b ⟨ha,u⟩ ⟨hb,v⟩
    refine ⟨(centralizer C).add ha hb,?_⟩
    unfold Keeps at *
    rw [right_distrib,left_distrib,u,v]
  neg := by
    rintro a ⟨ha,u⟩
    refine ⟨(centralizer C).neg ha,?_⟩
    unfold Keeps at *
    rw [Ring.neg_mul,Ring.mul_neg,u]
  mul := by
    rintro a b ⟨ha,u⟩ ⟨hb,v⟩
    refine ⟨(centralizer C).mul ha hb,?_⟩
    unfold Keeps at u v ⊢
    rw [mul_assoc a b,←v,←mul_assoc a,←mul_assoc J,u]

theorem fixed_linear (y : Flat n) : Linear (fun x => product y x) where
  add := by
    intro x z; funext k
    simp only [product,flatten,entries,plus,left_distrib,sum_add]
  mul := by
    intro a x; funext k
    have e (i j : Fin n) : (fun t=>entries y i t*(a*entries x t j)) =
        (fun t=>a*(entries y i t*entries x t j)) := by funext; grind
    simp only [product,flatten,show entries (scale a x) = fun i j=>a*entries x i j from rfl,
      e,Row.sum_mul,scale]

def flagRows (C J : End n) :=
  commRows C.entry ++ (commRows J.entry).map
    (fun r => r.pull _ (fixed_linear (pack J)))

theorem flag_spec (C J : End n) (id : J*J=J) (x : End n) :
    Chart.Solves (flagRows C J) (pack x) ↔ (restrictRing C J id).mem x := by
  have eq : Chart.Solves (commRows J.entry) (product (pack J) (pack x)) ↔ Keeps J x := by
    rw [←pack_mul,centralizes_iff,central_iff,mul_assoc x,id,Keeps]
  change _ ↔ C*x=x*C ∧ Keeps J x
  rw [←eq,←central_iff,←centralizes_iff]
  constructor
  · intro h
    exact ⟨fun r hr=>h _ (List.mem_append_left _ hr),
      fun r hr=>h _ (List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩))⟩
  · rintro ⟨h,g⟩ r hr
    rcases List.mem_append.mp hr with e|e
    · exact h r e
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp e
      exact g _ hu

def flagCut (C J : ZMat n n) (id : J.mul J=J) (good : (J.mul C).mul J=J.mul C) : Cut C :=
  let Z := End.integralMap C
  let I := End.integralMap J
  have h : I*I=I := by unfold I; rw [←End.integral_comp,id]
  { ring := restrictRing Z I h
    scalar := by
      intro a
      have c (W : End n) : W*End.scalar a=End.scalar a*W := End.ext (funext fun x=>W.lin.mul a x)
      exact ⟨c _,by rw [Keeps,←mul_assoc,c I,mul_assoc,h]⟩
    rows := flagRows Z I
    spec := flag_spec Z I h
    inside := ⟨rfl,by unfold Keeps I; rw [←End.integral_comp,←End.integral_comp,good]⟩
    comm := fun _ h=>h.1 }

theorem flag_mem {C J : ZMat n n} (id : J.mul J=J) (good : (J.mul C).mul J=J.mul C)
    (X : ZMat n n) (c : End.integralMap C*End.integralMap X=End.integralMap X*End.integralMap C) :
    (flagCut C J id good).ring.mem (End.integralMap X) ↔ (J.mul X).mul J=J.mul X := by
  change _ ∧ Keeps _ _ ↔ _
  rw [and_iff_right c,Keeps,←End.integral_comp,←End.integral_comp]
  exact ⟨fun e=>End.integralMap_inj e,congrArg _⟩

end SFTDimension.ClockTrace.Flex
