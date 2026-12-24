import SFTDimension.TraceZero
import SFTDimension.AllSFT

/-!
For two-by-two presentations with a unimodular source, every ordered
time isomorphism admits a nonnegative unimodular representative.
This file also gives finite enumeration with a proved entry cutoff
parameter. The reduction of that parameter to input data is separate.
-/
namespace SFTDimension.ArithMix
open TraceZero

def UnitDet (M : Two) : Prop := det M = 1 ∨ det M = -1

instance (M : Two) : Decidable (UnitDet M) := by
  unfold UnitDet
  infer_instance

open Bipartite
variable {A B R S : Two} {k : Nat}

theorem unit_abs (A : Two) : UnitDet A ↔ (det A).natAbs = 1 := by
  rw [Int.natAbs_eq_iff]
  rfl

theorem unit_pow (ha : UnitDet A) (k : Nat) : UnitDet (A.pow k) := by
  rw [unit_abs, det_pow, Int.natAbs_pow, (unit_abs A).mp ha, Nat.one_pow]

theorem unit_left (ha : UnitDet A) (h : R.thenM S = A) : UnitDet R := by
  rw [unit_abs, ← h, det_mul, Int.natAbs_mul] at ha
  exact (unit_abs R).mpr (Nat.eq_one_of_dvd_one ⟨_,ha.symm⟩)

theorem unit_right (ha : UnitDet A) (h : R.thenM S = A) : UnitDet S := by
  rw [unit_abs, ← h, det_mul, Int.natAbs_mul, Nat.mul_comm] at ha
  exact (unit_abs S).mpr (Nat.eq_one_of_dvd_one ⟨_,ha.symm⟩)

theorem unit_of_se (ha : UnitDet A) (h : SE A B R S k) : UnitDet R :=
  unit_left (unit_pow ha k) (Mat.ext (funext h.rs))

theorem se_of_conjugate (c : Topology.Conjugate A B) : ∃ R S k, SE A B R S k := by
  obtain ⟨U,_⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp c)
  obtain ⟨_,_,_,_,_,_,h⟩ := U.shift_equivalence
  exact ⟨_,_,_,h⟩

theorem necessary (ha : UnitDet A) (c : Topology.Conjugate A B) :
    ∃ R : Two, UnitDet R ∧ A.thenM R = R.thenM B := by
  obtain ⟨_,_,_,h⟩ := se_of_conjugate c
  exact ⟨_,unit_of_se ha h,Mat.ext (funext h.forward)⟩

/-- The largest entry of a presentation. -/
def bound (A : Two) : Nat :=
  max (max (mult A 0 0) (mult A 0 1)) (max (mult A 1 0) (mult A 1 1))

theorem mult_bound (A : Two) (i j : Fin 2) : mult A i j ≤ bound A := by
  unfold bound
  rcases two_cases i with rfl|rfl <;> rcases two_cases j with rfl|rfl <;> omega

private theorem row_live (ha : UnitDet A) (i : Fin 2) : ∃ j, 0 < mult A i j := by
  by_cases h : 0 < mult A i 0
  · exact ⟨0,h⟩
  refine ⟨1, Nat.pos_of_ne_zero (fun hz => ?_)⟩
  have h₀ : entry A i 0 = 0 := by
    exact (mult_cast _ _ _).symm.trans (by rw [Nat.eq_zero_of_not_pos h]; rfl)
  have h₁ : entry A i 1 = 0 := by
    exact (mult_cast _ _ _).symm.trans (by rw [hz]; rfl)
  rcases two_cases i with rfl|rfl <;> simp [UnitDet,det,h₀,h₁] at ha

private theorem col_live (ha : UnitDet A) (j : Fin 2) : ∃ i, 0 < mult A i j := by
  by_cases h : 0 < mult A 0 j
  · exact ⟨0,h⟩
  refine ⟨1, Nat.pos_of_ne_zero (fun hz => ?_)⟩
  have h₀ : entry A 0 j = 0 := by
    exact (mult_cast _ _ _).symm.trans (by rw [Nat.eq_zero_of_not_pos h]; rfl)
  have h₁ : entry A 1 j = 0 := by
    exact (mult_cast _ _ _).symm.trans (by rw [hz]; rfl)
  rcases two_cases j with rfl|rfl <;> simp [UnitDet,det,h₀,h₁] at ha

private theorem term (R S : Two) (i j r : Fin 2) :
    mult R i j * mult S j r ≤ mult (R.thenM S) i r := by
  rw [mul_sum, show List.finRange 2 = [0,1] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rcases two_cases j with rfl|rfl <;> omega

/-- No entry of either factor can exceed the largest entry of the
product. Nonzero rows and columns ensure each entry is used. -/
theorem bound_factors (ha : UnitDet A) (h : R.thenM S = A) :
    (∀ i j, mult R i j ≤ bound A) ∧ (∀ i j, mult S i j ≤ bound A) := by
  constructor
  · intro i j
    obtain ⟨r,hr⟩ := row_live (unit_right ha h) j
    have le := term R S i j r
    rw [h] at le
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ hr) (Nat.le_trans le (mult_bound A i r))
  · intro i j
    obtain ⟨r,hr⟩ := col_live (unit_left ha h) i
    have le := term R S r i j
    rw [h] at le
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hr) (Nat.le_trans le (mult_bound A r j))

/-- Entrywise equality, including every zero entry. -/
def same (A B : Two) : Bool :=
  decide (∀ i j, mult A i j = mult B i j)

theorem same_iff (A B : Two) : same A B = true ↔ A = B := by
  rw [same, decide_eq_true_eq]
  constructor
  · intro h
    apply Mat.ext
    apply funext
    apply Mat.by_rows
    intro i
    funext j
    rw [← mult_cast, ← mult_cast, h]
  · rintro rfl i j
    rfl

private def box (a b c d : Nat) : Two :=
  Mat.fromRows (fun i j =>
    ((if i = 0 then if j = 0 then a else b else if j = 0 then c else d : Nat) : Int))
    (fun _ _ => Int.natCast_nonneg _)

private theorem box_entry (a b c d : Nat) (i j : Fin 2) :
    mult (box a b c d) i j =
      (if i = 0 then if j = 0 then a else b else if j = 0 then c else d) := by
  rw [mult, box, Mat.fromRows_unit, Int.toNat_natCast]

/-- Quantify over all nonnegative two-by-two matrices with a common
entry bound, without constructing the full set of matrix pairs. -/
def anyMatrix (b : Nat) (P : Two → Bool) : Bool :=
  let l := List.range (b+1)
  l.any fun x => l.any fun y => l.any fun z => l.any fun w => P (box x y z w)

theorem anyMatrix_iff (b : Nat) (P : Two → Bool) :
    anyMatrix b P = true ↔ ∃ R : Two, (∀ i j, mult R i j ≤ b) ∧ P R = true := by
  simp only [anyMatrix, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,w,hw,h⟩
    refine ⟨_,?_,h⟩
    intro i j
    rw [box_entry]
    split <;> split <;> omega
  · rintro ⟨R,hr,h⟩
    have eq : box (mult R 0 0) (mult R 0 1) (mult R 1 0) (mult R 1 1) = R := by
      apply (same_iff _ _).mp
      rw [same,decide_eq_true_eq]
      intro i j
      rw [box_entry]
      rcases two_cases i with rfl|rfl <;> rcases two_cases j with rfl|rfl <;> simp
    exact ⟨_, Nat.lt_succ_of_le (hr 0 0), _, Nat.lt_succ_of_le (hr 0 1),
      _, Nat.lt_succ_of_le (hr 1 0), _, Nat.lt_succ_of_le (hr 1 1), by rwa [eq]⟩

/-- Finite test for a single elementary equivalence with both factors
square and bounded. -/
def test (A B : Two) (bound : Nat) : Bool :=
  anyMatrix bound fun R => anyMatrix bound fun S =>
    same (R.thenM S) A && same (S.thenM R) B

theorem test_iff (A B : Two) (bound : Nat) :
    test A B bound = true ↔ ∃ R S : Two, R.thenM S = A ∧ S.thenM R = B ∧
      (∀ i j, mult R i j ≤ bound) ∧ (∀ i j, mult S i j ≤ bound) := by
  simp only [test, anyMatrix_iff, Bool.and_eq_true, same_iff]
  constructor
  · rintro ⟨R,r,S,s,h,g⟩
    exact ⟨R,S,h,g,r,s⟩
  · rintro ⟨R,S,h,g,r,s⟩
    exact ⟨R,r,S,s,h,g⟩

theorem test_bound (ha : UnitDet A) :
    test A B (bound A) = true ↔ ∃ R S : Two, R.thenM S = A ∧ S.thenM R = B := by
  rw [test_iff]
  constructor
  · rintro ⟨R,S,h,g,_⟩
    exact ⟨R,S,h,g⟩
  · rintro ⟨R,S,h,g⟩
    exact ⟨R,S,h,g,bound_factors ha h⟩

end SFTDimension.ArithMix
