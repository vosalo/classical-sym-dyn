import SFTDimension.PairForward
import SFTDimension.RawMatrixDecision

/-! Exact products on raw rectangular arrays of natural numbers. The
witness records one pair of factors at every step in temporal order. -/
namespace SFTDimension.ExactPair
open RawMatrixDecision Bipartite Signed
variable {d e k : Nat} {A : Rect d d} {B : Rect e e} {R : Rect d e} {S : Rect e d}

inductive RawPair : {d e : Nat} → Rect d d → Rect e e → Rect d e → Rect e d → Nat → Prop where
  | nil {d} (A : Rect d d) : RawPair A A (pow A 0) (pow A 0) 0
  | cons {d f e k} (U : Rect d f) (V : Rect f d) {B : Rect e e} {G : Rect f e} {H : Rect e f} :
      RawPair (mul V U) B G H k → RawPair (mul U V) B (mul U G) (mul H V) (k+1)

theorem RawPair.chain (p : RawPair A B R S k) : Chain A B k := by
  induction p with
  | nil => exact .nil _
  | cons U V _ ih => exact .cons U V ih

theorem RawPair.toPaired (p : RawPair A B R S k) :
    PairedProduct (matrix A) (matrix B) (matrix R) (matrix S) k := by
  induction p with
  | nil A =>
    have eq : matrix (pow A 0) = Mat.id _ := by
      rw [← read_pow,write_mult]
      rfl
    rw [eq]
    exact .nil _
  | cons U V _ ih =>
    rw [write_mul] at ih
    rw [write_mul,write_mul,write_mul,Nat.add_comm]
    exact (PairedProduct.edge (elementary_of_factors _ _ rfl rfl)).append ih

theorem raw_of_paired {P : Mat d d} {Q : Mat e e} {X : Mat d e} {Y : Mat e d}
    (p : PairedProduct P Q X Y k) : RawPair (mult P) (mult Q) (mult X) (mult Y) k := by
  induction k generalizing d e with
  | zero =>
    cases strip p with
    | nil =>
      have eq : mult (Mat.id _) = pow (mult P) 0 := read_pow (mult P) 0
      rw [eq]
      exact .nil _
  | succ k ih =>
    obtain ⟨f,U,V,G,H,rfl,rfl,rfl,w⟩ := peel p
    have t := ih w
    rw [read_mul] at t
    rw [read_mul,read_mul,read_mul]
    exact .cons (mult U) (mult V) t

theorem pair_iff :
    PairedProduct (matrix A) (matrix B) (matrix R) (matrix S) k ↔ RawPair A B R S k :=
  ⟨fun p => by simpa only [read_matrix] using raw_of_paired p, RawPair.toPaired⟩

def rawTest (A : Rect d d) (B : Rect e e) (R : Rect d e) (S : Rect e d) (k : Nat) : Bool :=
  test k (matrix A) (matrix B) (matrix R) (matrix S)

def rawForward (A : Rect d d) (B : Rect e e) (R : Rect d e) : Bool :=
  forward (matrix A) (matrix B) (matrix R)

theorem rawTest_iff (A : Rect d d) (B : Rect e e) (R : Rect d e) (S : Rect e d) (k : Nat) :
    rawTest A B R S k = true ↔ RawPair A B R S k :=
  (test_iff _ _ _ _ _).trans pair_iff

theorem rawForward_iff (A : Rect d d) (B : Rect e e) (R : Rect d e) :
    rawForward A B R = true ↔ ∃ S k, RawPair A B R S k := by
  rw [rawForward,forward_iff]
  constructor
  · intro p
    obtain ⟨T,n,w⟩ := PairedProduct.enrich p
    exact ⟨mult T,n,pair_iff.mp (by rw [write_mult]; exact w)⟩
  · rintro ⟨T,n,w⟩
    exact w.toPaired.forget

theorem chain_iff_pair : Chain A B k ↔ ∃ R S, RawPair A B R S k := by
  constructor
  · intro p
    induction p with
    | nil A => exact ⟨_,_,.nil A⟩
    | cons U V _ ih =>
      obtain ⟨G,H,t⟩ := ih
      exact ⟨_,_,.cons U V t⟩
  · rintro ⟨R,S,p⟩
    exact p.chain

theorem sse_iff_forward : SSE A B ↔ ∃ R, rawForward A B R = true := by
  constructor
  · rintro ⟨k,p⟩
    obtain ⟨R,S,z⟩ := chain_iff_pair.mp p
    exact ⟨R,(rawForward_iff _ _ _).mpr ⟨S,k,z⟩⟩
  · rintro ⟨R,t⟩
    obtain ⟨S,k,z⟩ := (rawForward_iff _ _ _).mp t
    exact ⟨k,z.chain⟩

#print axioms pair_iff
#print axioms rawTest_iff
#print axioms rawForward_iff
#print axioms sse_iff_forward
end SFTDimension.ExactPair
