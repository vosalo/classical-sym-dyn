import SFTDimension.PairRange

/-! Edges on closed walks survive a bipartite factorization. The two
rectangular factors are restricted independently by testing for a
return in the bipartite graph. -/
namespace SFTDimension.Peak
open Bipartite Components BridgeTransport MultiBridgeImage

variable {d e : Nat} {A : Mat d d} {R : Mat d e} {S : Mat e d}

def Cyclic (A : Mat d d) := ∀ i j, 0 < mult A i j → Reach A j i

instance (A : Mat d d) : Decidable (Cyclic A) := by
  unfold Cyclic
  infer_instance

theorem of_primitive (p : Primitive A) : Cyclic A := by
  intro i j _
  obtain ⟨_,n,hn,h⟩ := p
  apply positive_power_reach hn
  have t := h j i
  rw [←mult_cast] at t
  omega

def core (A : Mat d d) : Mat d d :=
  Mat.fromRows (fun i j => ((if Reach A j i then mult A i j else 0 : Nat) : Int))
    (fun _ _ => Int.natCast_nonneg _)

theorem core_mult (A : Mat d d) (i j) :
    mult (core A) i j = if Reach A j i then mult A i j else 0 := by
  rw [core,mult,Mat.fromRows_unit,Int.toNat_natCast]

theorem core_eq (h : Cyclic A) : core A = A := by
  apply mult_ext
  intro i j
  rw [core_mult]
  split
  · rfl
  · next g => exact (Nat.eq_zero_of_not_pos (fun p => g (h i j p))).symm

theorem core_reach {i j : Fin d} (p : Reach A i j) (q : Reach A j i) :
    Reach (core A) i j := by
  induction p with
  | edge h => exact .edge (by rw [core_mult,if_pos q]; exact h)
  | @step i j r h m t ih =>
    have w : Reach A r i := Reach.trans t q
    exact .step (by rw [core_mult,if_pos w]; exact h) m (ih (q.trans (.edge h)))

theorem core_cyclic (A : Mat d d) : Cyclic (core A) := by
  intro i j h
  rw [core_mult] at h
  split at h
  · next p => exact core_reach p (.edge h)
  · contradiction

/-- A bipartite half-edge lies on a cycle if the opposite rectangle
can take its end to a predecessor of its start. For a positive edge,
even an immediate return gives a positive-length walk in the square. -/
def Back (R : Mat d e) (S : Mat e d) (i : Fin d) (t : Fin e) :=
  ∃ j, 0 < mult S t j ∧ Reach (R.thenM S) j i

instance (R : Mat d e) (S : Mat e d) (i t) : Decidable (Back R S i t) := by
  unfold Back
  infer_instance

/-- Read the same odd return path with its final half-edge exposed. -/
theorem back_iff {i : Fin d} {t : Fin e} :
    Back R S i t ↔ ∃ u, 0 < mult S u i ∧ Reach (S.thenM R) t u := by
  have rotate (n : Nat) :
      ((S.thenM R).pow n).thenM S = S.thenM ((R.thenM S).pow n) :=
    Mat.ext (funext (Dim.commute_pow (A:=S.thenM R) (B:=R.thenM S) S (fun _ => rfl) n))
  constructor
  · rintro ⟨j,s,w⟩
    obtain ⟨n,hn,p⟩ := w.pow
    have q := then_pos s p
    rw [←rotate] at q
    obtain ⟨u,h,v⟩ := split_pos q
    exact ⟨u,v,positive_power_reach hn h⟩
  · rintro ⟨u,s,w⟩
    obtain ⟨n,hn,p⟩ := w.pow
    have q := then_pos p s
    rw [rotate] at q
    obtain ⟨j,h,v⟩ := split_pos q
    exact ⟨j,h,positive_power_reach hn v⟩

def part (R : Mat d e) (S : Mat e d) : Mat d e :=
  Mat.fromRows (fun i t => ((if Back R S i t then mult R i t else 0 : Nat) : Int))
    (fun _ _ => Int.natCast_nonneg _)

theorem part_mult (R : Mat d e) (S : Mat e d) (i t) :
    mult (part R S) i t = if Back R S i t then mult R i t else 0 := by
  rw [part,mult,Mat.fromRows_unit,Int.toNat_natCast]

theorem back_pair {i j : Fin d} {t : Fin e} (a : Back R S i t) (b : Back S R t j) :
    Reach (R.thenM S) j i := by
  obtain ⟨l,s,w⟩ := a
  obtain ⟨k,r,v⟩ := back_iff.mp b
  exact v.trans (Reach.trans (.edge (then_pos r s)) w)

theorem part_mul (R : Mat d e) (S : Mat e d) :
    (part R S).thenM (part S R) = core (R.thenM S) := by
  apply mult_ext
  intro i j
  rw [core_mult,mul_sum,mul_sum]
  by_cases w : Reach (R.thenM S) j i
  · rw [if_pos w]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    rw [part_mult,part_mult]
    by_cases r : 0 < mult R i t
    · by_cases s : 0 < mult S t j
      · rw [if_pos (show Back R S i t from ⟨j,s,w⟩),
            if_pos (show Back S R t j from back_iff.mpr ⟨i,r,w⟩)]
      · simp [Nat.eq_zero_of_not_pos s]
    · simp [Nat.eq_zero_of_not_pos r]
  · rw [if_neg w]
    have z (t : Fin e) : mult (part R S) i t * mult (part S R) t j = 0 := by
      rw [part_mult,part_mult]
      by_cases a : Back R S i t
      · rw [if_neg (show ¬Back S R t j from fun b => w (back_pair a b)), Nat.mul_zero]
      · rw [if_neg a, Nat.zero_mul]
    induction List.finRange e with
    | nil => rfl
    | cons t l ih => rw [List.map_cons,List.sum_cons,z,ih,Nat.zero_add]

theorem part_used (R : Mat d e) (S : Mat e d) : ArithMixLength.Used (part R S) (part S R) := by
  constructor
  · intro i t h
    rw [part_mult] at h
    split at h
    · next a =>
        obtain ⟨j,s,w⟩ := a
        exact ⟨j,by rw [part_mult,if_pos (back_iff.mpr ⟨i,h,w⟩)]; exact s⟩
    · contradiction
  · intro t j h
    rw [part_mult] at h
    split at h
    · next a =>
        obtain ⟨i,r,w⟩ := back_iff.mp a
        exact ⟨i,by rw [part_mult,if_pos (show Back R S i t from ⟨j,h,w⟩)]; exact r⟩
    · contradiction

theorem core_step (R : Mat d e) (S : Mat e d) :
    ∃ (U : Mat d e) (V : Mat e d),
      U.thenM V = core (R.thenM S) ∧ V.thenM U = core (S.thenM R) ∧ ArithMixLength.Used U V :=
  ⟨part R S,part S R,part_mul R S,part_mul S R,part_used R S⟩

#print axioms of_primitive
#print axioms core_eq
#print axioms core_cyclic
#print axioms core_step
end SFTDimension.Peak
