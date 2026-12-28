import SFTDimension.PairFrontier
import SFTDimension.PairRaw

/-! Public raw-array interface. Only the sum of the two input delays
enters the literal paired-product question. -/
namespace SFTDimension.ExactPair
open RawMatrixDecision Signed Signed.Effective
variable {d e : Nat} (A : Rect d d) (B : Rect e e) (R : Rect d e) (S : Rect e d) (n : Nat)

def Valid :=
  mul A R = mul R B ∧ mul B S = mul S A ∧ mul R S = pow A n ∧ mul S R = pow B n

theorem valid_iff :
    Valid A B R S n ↔ SE (matrix A) (matrix B) (matrix R) (matrix S) n := by
  constructor
  · rintro ⟨p,q,r,s⟩
    replace p := congrArg matrix p
    replace q := congrArg matrix q
    replace r := congrArg matrix r
    replace s := congrArg matrix s
    rw [write_mul,write_mul] at p q
    rw [write_mul,←read_pow,write_mult] at r s
    exact ⟨fun x => congrArg (fun M => M.act x) p,fun y => congrArg (fun M => M.act y) q,
      fun x => congrArg (fun M => M.act x) r,fun y => congrArg (fun M => M.act y) s⟩
  · intro h
    have p : (matrix A).thenM (matrix R) = (matrix R).thenM (matrix B) := Mat.ext (funext h.forward)
    have q : (matrix B).thenM (matrix S) = (matrix S).thenM (matrix A) := Mat.ext (funext h.backward)
    have r : (matrix R).thenM (matrix S) = (matrix A).pow n := Mat.ext (funext h.rs)
    have s : (matrix S).thenM (matrix R) = (matrix B).pow n := Mat.ext (funext h.sr)
    unfold Valid
    simpa only [read_mul,read_matrix,read_pow] using
      And.intro (congrArg Bipartite.mult p) (And.intro (congrArg Bipartite.mult q)
        (And.intro (congrArg Bipartite.mult r) (congrArg Bipartite.mult s)))

def Feasible (i j : Nat) :=
  RawPair A B (mul R (pow B i)) (mul S (pow A j)) (n+i+j)

def rawFrontier : Option (List (Nat × Nat)) :=
  if h : SE (matrix A) (matrix B) (matrix R) (matrix S) n then
    some (frontier ⟨_,_,n,0,h⟩)
  else none

theorem rawFrontier_spec :
    match rawFrontier A B R S n with
    | none => ¬ Valid A B R S n
    | some L => Valid A B R S n ∧
        (∀ i j, Feasible A B R S n i j ↔ ∃ x y, (x,y) ∈ L ∧ x ≤ i ∧ y ≤ j) ∧
        (∀ i j, (i,j) ∈ L ↔ Feasible A B R S n i j ∧
          ∀ x y, x ≤ i → y ≤ j → Feasible A B R S n x y → i ≤ x ∧ j ≤ y) := by
  unfold rawFrontier
  by_cases h : SE (matrix A) (matrix B) (matrix R) (matrix S) n
  · rw [dif_pos h]
    let v : Data (matrix A) (matrix B) := ⟨_,_,n,0,h⟩
    have eq (i j : Nat) : Feasible A B R S n i j ↔ Padded v i j := by
      unfold Feasible
      rw [←pair_iff,write_mul,write_mul,←read_pow,←read_pow,write_mult,write_mult]
      rfl
    refine ⟨(valid_iff _ _ _ _ _).mpr h,fun i j => (eq i j).trans (frontier_spec v i j),?_⟩
    intro i j
    simp only [eq]
    exact frontier_iff
  · rw [dif_neg h]
    exact mt (valid_iff _ _ _ _ _).mp h

theorem conjugacy_spec :
    (Shear.Full.run A B = true ↔ Topology.Conjugate (matrix A) (matrix B)) ∧
    (Shear.Full.run A B = true ↔ ∃ X, rawForward A B X = true) ∧
    (Shear.Full.run A B = true ↔ ∃ X Y m, rawTest A B X Y m = true) := by
  obtain ⟨p,q⟩ := Shear.Full.run_spec A B
  refine ⟨p,q.trans sse_iff_forward,?_⟩
  simp only [rawTest_iff,←rawForward_iff]
  exact q.trans sse_iff_forward

#print axioms rawFrontier_spec
#print axioms conjugacy_spec
end SFTDimension.ExactPair
