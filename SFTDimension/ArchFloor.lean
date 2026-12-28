import SFTDimension.AnalyticMatrix

/-! Standard Archimedean ordered fields have all scalar interfaces needed
by the analytic rounding and finite mesh. No floor or extra small-number
axiom needs to be imposed separately. -/
namespace SFTDimension.ArchFloor
open Lean.Grind Semiring Std AnalyticMatrix
open Field.IsOrdered
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K]

/-- Ordinary Archimedean condition: integer upper bounds exist. -/
def NatUnbounded (K : Type) [Field K] [LT K] : Prop :=
  ∀ x : K, ∃ n : Nat, x < (n:K)

theorem arch_of_unbounded (h : NatUnbounded K) : Arch K := by
  constructor
  · intro e ep b
    obtain ⟨n,hn⟩ := h (b/e)
    refine ⟨n,?_⟩
    have le := OrderedRing.mul_lt_mul_of_pos_right hn ep
    rwa [Field.div_mul_cancel (by grind)] at le
  · intro e ep C cp
    have dpos : 0<C+1 := by grind
    refine ⟨e/(C+1),?_,?_⟩
    · rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_pos ep (inv_pos_iff.mpr dpos)
    · have hq : 0≤e/(C+1) := by
        rw [Field.div_eq_mul_inv]
        exact OrderedRing.mul_nonneg (by grind) (inv_nonneg_iff.mpr (by grind))
      have t := OrderedRing.mul_le_mul_of_nonneg_right (show C≤C+1 by grind) hq
      have e : (C+1)*(e/(C+1))=e := by
        rw [CommSemiring.mul_comm,Field.div_mul_cancel (by grind)]
      rwa [e] at t

omit [LawfulOrderLT K] in
theorem unbounded_of_arch (h : Arch K) : NatUnbounded K := by
  intro x
  obtain ⟨n,hn⟩ := h.unbounded 1 OrderedRing.zero_lt_one x
  exact ⟨n,by rwa [mul_one] at hn⟩

theorem intCast_mono {i j : Int} (h : i≤j) : (i:K)≤(j:K) := by
  have t := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (j-i) (by omega)
  rw [Ring.intCast_sub] at t
  grind

/-- Finite induction within a bounded integer interval provides a floor
candidate. This is a proof of existence, not an external floor axiom. -/
theorem floor_interval (x : K) (l : Int) (n : Nat)
    (lo : (l:K)≤x) (hi : x<((l+(n:Int):Int):K)) :
    ∃ z : Int, (z:K)≤x ∧ x<((z+1:Int):K) := by
  induction n generalizing l with
  | zero =>
    simp only [Int.natCast_zero,Int.add_zero] at hi
    grind
  | succ n ih =>
    by_cases q : x<((l+1:Int):K)
    · exact ⟨l,lo,q⟩
    · apply ih (l+1) (by grind)
      have e : l+1+(n:Int)=l+((n+1:Nat):Int) := by omega
      rwa [e]

/-- Existence of an integer z with z≤x<z+1 follows from the Archimedean
upper bounds for x and -x. -/
theorem floor_exists (arch : Arch K) (x : K) :
    ∃ z : Int, (z:K)≤x ∧ x<((z+1:Int):K) := by
  obtain ⟨n,hn⟩ := unbounded_of_arch arch x
  obtain ⟨m,hm⟩ := unbounded_of_arch arch (-x)
  have lo : ((-(m:Int):Int):K)≤x := by
    rw [Ring.intCast_neg,Ring.intCast_natCast]
    grind
  have hi : x<((-(m:Int)+((m+n:Nat):Int):Int):K) := by
    rw [show -(m:Int)+((m+n:Nat):Int)=(n:Int) by omega,Ring.intCast_natCast]
    exact hn
  exact floor_interval x (-m) (m+n) lo hi

theorem floor_le_iff {x : K} {z : Int} (hz : (z:K)≤x ∧ x<((z+1:Int):K))
    (i : Int) : i≤z ↔ (i:K)≤x := by
  constructor
  · intro h
    exact IsPreorder.le_trans _ _ _ (intCast_mono h) hz.1
  · intro h
    by_cases e : i≤z
    · exact e
    · have q : ((z+1:Int):K)≤(i:K) := intCast_mono (by omega)
      grind

theorem floor_lt_iff {x : K} {z : Int} (hz : (z:K)≤x ∧ x<((z+1:Int):K))
    (i : Int) : z<i ↔ x<(i:K) := by
  constructor
  · intro h
    have q : ((z+1:Int):K)≤(i:K) := intCast_mono (by omega)
    grind
  · intro h
    by_cases e : z<i
    · exact e
    · have q : (i:K)≤(z:K) := intCast_mono (by omega)
      grind

/-- A noncomputable floor structure on any Archimedean ordered field.
Its exact two inequalities and its half scalar are proved. -/
noncomputable def floor (arch : Arch K) : IntegralRounding.Floor K where
  half := 1/2
  twice := by
    have e := Field.div_mul_cancel (x:=(1:K)) (y:=2) (by grind : (2:K)≠0)
    grind
  floor x := Classical.choose (floor_exists arch x)
  le x i := floor_le_iff (Classical.choose_spec (floor_exists arch x)) i
  lt x i := floor_lt_iff (Classical.choose_spec (floor_exists arch x)) i

end SFTDimension.ArchFloor
