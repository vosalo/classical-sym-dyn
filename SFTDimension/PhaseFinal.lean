import SFTDimension.PhaseDescent

namespace SFTDimension.RawMatrixDecision
open Bipartite Signed Shear
variable {d e : Nat}

def ShiftEquivalent (A : Rect d d) (B : Rect e e) :=
  ∃ (R : Rect d e) (S : Rect e d) (k : Nat),
    mul A R = mul R B ∧ mul B S = mul S A ∧ mul R S = pow A k ∧ mul S R = pow B k

theorem write_pow (A : Rect d d) (k : Nat) :
    matrix (pow A k) = (matrix A).pow k := by rw [← read_pow,write_mult]

theorem shift_iff (A : Rect d d) (B : Rect e e) :
    ShiftEquivalent A B ↔ Ordinary (matrix A) (matrix B) := by
  constructor
  · rintro ⟨R,S,k,f,g,u,v⟩
    refine ⟨matrix R,matrix S,k,?_⟩
    constructor
    · have h : (matrix A).thenM (matrix R) = (matrix R).thenM (matrix B) := by
        rw [← write_mul,← write_mul,f]
      exact fun x => congrArg (fun M => M.act x) h
    · have h : (matrix B).thenM (matrix S) = (matrix S).thenM (matrix A) := by
        rw [← write_mul,← write_mul,g]
      exact fun x => congrArg (fun M => M.act x) h
    · have h : (matrix R).thenM (matrix S) = (matrix A).pow k := by
        rw [← write_mul,u,write_pow]
      exact fun x => congrArg (fun M => M.act x) h
    · have h : (matrix S).thenM (matrix R) = (matrix B).pow k := by
        rw [← write_mul,v,write_pow]
      exact fun x => congrArg (fun M => M.act x) h
  · rintro ⟨R,S,k,h⟩
    have f : (matrix A).thenM R = R.thenM (matrix B) := Mat.ext (funext h.forward)
    have g : (matrix B).thenM S = S.thenM (matrix A) := Mat.ext (funext h.backward)
    have u : R.thenM S = (matrix A).pow k := Mat.ext (funext h.rs)
    have v : S.thenM R = (matrix B).pow k := Mat.ext (funext h.sr)
    refine ⟨mult R,mult S,k,?_,?_,?_,?_⟩
    · simpa only [read_mul,read_matrix] using congrArg mult f
    · simpa only [read_mul,read_matrix] using congrArg mult g
    · simpa only [read_mul,read_pow] using congrArg mult u
    · simpa only [read_mul,read_pow] using congrArg mult v

def ordinaryRun (A : Rect d d) (B : Rect e e) := decideSE (matrix A) (matrix B)

theorem ordinary_spec (A : Rect d d) (B : Rect e e) :
    ordinaryRun A B = true ↔ ShiftEquivalent A B :=
  (decideSE_iff _ _).trans (shift_iff A B).symm

end SFTDimension.RawMatrixDecision

namespace SFTDimension.Shear
open Signed WanderReturn
variable {d e : Nat}

def frontier (A : Mat d d) (B : Mat e e) : Option Bool :=
  match combined A B with
  | some t => some t
  | none => if alignedTest A B && alignedTest (part A false) (part B false)
            then none else some false

theorem frontier_spec (A : Mat d d) (B : Mat e e) :
    match frontier A B with
    | none => Unresolved A B ∧ OneForward A B ∧ OneForward (part A false) (part B false)
    | some b => b = true ↔ Topology.Conjugate A B := by
  have x := combined_spec A B
  unfold frontier
  cases h : combined A B <;> rw [h] at x
  case some => exact x
  dsimp only
  by_cases u : (alignedTest A B && alignedTest (part A false) (part B false)) = true
  · rw [if_pos u]
    rw [Bool.and_eq_true,alignedTest_iff,alignedTest_iff,single_witness,single_witness] at u
    exact ⟨x,u⟩
  · rw [if_neg u]
    rw [Bool.and_eq_true,alignedTest_iff,alignedTest_iff] at u
    exact iff_of_false (by decide) (fun v => u ⟨aligned_of_strong (AllSFT.conjugate_iff.mp v),
      aligned_of_strong (AllSFT.conjugate_iff.mp (part_conjugate v false))⟩)

def frontierRun (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e) :=
  frontier (matrix P) (matrix Q)

theorem frontierRun_spec (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e) :
    match frontierRun P Q with
    | none => Unresolved (matrix P) (matrix Q) ∧ OneForward (matrix P) (matrix Q) ∧
        OneForward (part (matrix P) false) (part (matrix Q) false)
    | some b => (b = true ↔ Topology.Conjugate (matrix P) (matrix Q)) ∧
        (b = true ↔ RawMatrixDecision.SSE P Q) := by
  have h := frontier_spec (matrix P) (matrix Q)
  unfold frontierRun
  cases t : frontier (matrix P) (matrix Q) <;> rw [t] at h
  · exact h
  · exact ⟨h,h.trans RawMatrixDecision.conjugate_iff⟩

#print axioms RawMatrixDecision.ordinary_spec
#print axioms frontierRun_spec
end SFTDimension.Shear
