import SFTDimension.UnipotentRep

/-!
Repeated addition is faithful on nonzero elements of a dimension group.
No injectivity hypothesis on the connecting matrix is needed. A relation
can be moved to a later stage, where cancellation is integral.
-/
namespace SFTDimension.Signed
open Dim
variable {d : Nat} {X : Mat d d}

def copies : Nat → Dim X → Dim X
  | 0, _ => 0
  | m+1, x => copies m x + x

theorem copies_stage (m k : Nat) (v : Vec d) :
    copies m (stage X k v) = stage X k (fun i => (m : Int) * v i) := by
  induction m with
  | zero => simp [copies]
  | succ m ih => simp only [copies,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,stage_add]

private theorem matrix_scale (B : Mat d d) (m : Nat) (v : Vec d) (i : Fin d) :
    B (fun j => (m : Int) * v j) i = (m : Int) * B v i := by
  induction m with
  | zero => simp
  | succ m ih => simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,B.add,ih]

theorem copies_free {m : Nat} {x : Dim X} (hm : 0 < m) (h : copies m x = 0) : x = 0 := by
  obtain ⟨k,v,rfl⟩ := stage_surj x
  rw [copies_stage,← stage_zero (A:=X) k,eq_stage] at h
  obtain ⟨t,ht⟩ := h
  rw [← stage_zero (A:=X) k,eq_stage]
  refine ⟨t,fun n hn => ?_⟩
  funext i
  have he := congrFun (ht n hn) i
  rw [matrix_scale,Mat.zero] at he
  rw [Mat.zero]
  exact (Int.mul_eq_zero.mp he).resolve_left (by omega)

theorem sum_zero (X : Mat d d) : (0 : Dim X) + 0 = 0 := by
  rw [← stage_zero (A:=X) 0,← stage_add]
  simp

theorem diff_zero (U : Iso X X) : UDiff U 1 0 = 0 := by
  have nz : -(0 : Dim X) = 0 := by
    rw [← stage_zero (A:=X) 0,← stage_neg]
    simp
  rw [UDiff,UDiff,U.forward.zero,nz,sum_zero]

private theorem distribute (a b x y : Dim X) :
    (a+b) + -(x+y) = (a + -x) + (b + -y) := by
  refine Quotient.inductionOn a (fun p : Tail X => ?_)
  refine Quotient.inductionOn b (fun q : Tail X => ?_)
  refine Quotient.inductionOn x (fun r : Tail X => ?_)
  refine Quotient.inductionOn y (fun s : Tail X => ?_)
  apply eq_mk.mpr
  refine ⟨0,fun n _ => ?_⟩
  funext i
  simp only [Tail.plus,Tail.minus]
  omega

theorem diff_add (U : Iso X X) (x y : Dim X) :
    UDiff U 1 (x+y) = UDiff U 1 x + UDiff U 1 y := by
  simp only [UDiff,U.forward.add]
  exact distribute _ _ _ _

end SFTDimension.Signed
