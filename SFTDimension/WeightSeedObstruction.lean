import SFTDimension.WeightFilteredAlgebra
import SFTDimension.MarkedBorderMass

/-! A precise limitation of the blanket weight-filtered supply
criterion with the existing explicit threshold. The seed used in
physical supply is itself a logical adjacency coefficient. Therefore
the WA condition limits its source weight. Requiring every such source
to lie above the explicit threshold then bounds the entire weight
profile, excluding rank-uniform summability. This is not an
obstruction to actual conjugacy or to source-relative error budgets. -/
namespace SFTDimension.Supply.Family

theorem threshold_seed_gap (F : Supply.Family) (seed exitLen : Nat) :
    seed+1+2^seed≤F.threshold 1 seed exitLen := by
  have up : 2≤F.u := by have := F.pos; have := F.rate; omega
  have Dp : 0<F.D := by have := F.pair.2.1; omega
  have cp : 0<F.consec := F.pair.1
  have cc : 0<F.consec*F.consec := Nat.mul_pos cp cp
  have warm : seed+1≤F.warm seed := by unfold warm; omega
  have exp : 2^seed≤F.u^(F.warm seed+F.D) := Nat.le_trans
    (Nat.pow_le_pow_left up _) (Nat.pow_le_pow_right F.up (by omega))
  let C := (F.s+1)*(1*F.u+1)
  have Cp : 0<C := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have scale : 2^seed≤F.W*F.u^(F.warm seed+F.D)*C*F.D := by
    exact Nat.le_trans exp (Nat.le_trans (Nat.le_mul_of_pos_left _ F.wp)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ Cp) (Nat.le_mul_of_pos_right _ Dp)))
  have l : seed+1+2^seed≤F.limitAt seed C := by
    unfold limitAt; omega
  exact Nat.le_trans l (Nat.le_max_left _ _)

/-- The explicit threshold plus a seed-compatible WA bound forces
bounded seeds even when one was supposed to choose variable depths. -/
theorem blanket_seed_bound (F : Supply.Family) (h wHub w seed exitLen : Nat)
    (compatible : w≤seed+1+wHub)
    (threshold : F.threshold 1 seed exitLen≤h+w) :
    2^seed≤h+wHub ∧ seed≤h+wHub ∧ w≤h+wHub+wHub+1 := by
  have gap := F.threshold_seed_gap seed exitLen
  have pow : seed<2^seed := Nat.lt_two_pow_self
  omega

#print axioms threshold_seed_gap
#print axioms blanket_seed_bound
end SFTDimension.Supply.Family

namespace SFTDimension.MarkedBorder
open Rectangle Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open WeightFilteredAlgebra
attribute [local instance] Semiring.natCast Ring.intCast
variable {d : Nat} {A : Counts d} {o : Fin d}

/-- In the transposed weighted relation the source is the matrix
column. A positive named seed into the actual logical hub forces
the stated inequality on its source weight. -/
theorem seed_weight_guard (w : Fin d→Nat) (fit : WA w (sub I (fun i j=>fullAdj (K:=Int) A j i)))
    (v : Fin d) (seed : Nat) (pos : 0<A ⟨v,o,seed⟩) :
    w v≤seed+1+w o := by
  by_cases q : w v≤seed+1+w o
  · exact q
  · have e := fit o v (seed+1) (by omega)
    have z : I (K:=Int) o v (seed+1)=0 := by unfold I identity; split <;> rfl
    change I o v (seed+1)+ -(fullAdj (K:=Int) A v o (seed+1))=0 at e
    rw [z] at e
    change 0+ -(if True then ((A ⟨v,o,seed⟩:Int):Int) else 0)=0 at e
    simp at e
    omega

/-- Uniform h and hub weight imply a uniform cap on every seeded
logical source at which this blanket threshold is asserted. -/
theorem blanket_weight_bound (F : Supply.Family) (h : Nat)
    (w seed exitLen : Fin d→Nat) (fit : WA w (sub I (fun i j=>fullAdj (K:=Int) A j i)))
    (seed_pos : ∀ i,i≠o→0<A ⟨i,o,seed i⟩)
    (threshold : ∀ i,i≠o→F.threshold 1 (seed i) (exitLen i)≤h+w i) :
    ∀ i,w i≤h+w o+w o+1 := by
  intro i
  by_cases eq : i=o
  · subst i; omega
  · exact (F.blanket_seed_bound h (w o) (w i) (seed i) (exitLen i)
      (seed_weight_guard w fit i (seed i) (seed_pos i eq)) (threshold i eq)).2.2

#print axioms seed_weight_guard
#print axioms blanket_weight_bound
end SFTDimension.MarkedBorder

namespace SFTDimension.MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
set_option linter.unusedSectionVars false

/-- A uniformly capped weight profile cannot have uniformly bounded
total weighted mass across increasing numbers of actual coordinates. -/
theorem capped_weight_sum {α : Type} (L : List α) (w : α→Nat) (W : Nat)
    (r : K) (rp : 0≤r) (r1 : r≤1) (cap : ∀ i∈L,w i≤W) :
    (L.length:K)*r^W≤(L.map fun i=>r^(w i)).sum := by
  induction L with
  | nil => simp [natCast_zero,zero_mul,IsPreorder.le_refl]
  | cons a L ih =>
    rw [List.length_cons,natCast_succ,right_distrib,one_mul,List.map_cons,List.sum_cons]
    have b := ih (fun i hi=>cap i (by simp [hi]))
    have c := StableTrackingNorm.power_antitone r rp r1 (cap a (by simp))
    grind

theorem capped_rank_limit (arch : Arch K) (W : Nat)
    (r B : K) (rp : 0<r) (r1 : r≤1) :
    ∃ n : Nat, ∀ {α : Type} (L : List α) (w : α→Nat),
      n≤L.length → (∀ i∈L,w i≤W) → B<(L.map fun i=>r^(w i)).sum := by
  have powpos : ∀ n : Nat,0<r^n := by
    intro n; induction n with
    | zero => rw [pow_zero]; exact OrderedRing.zero_lt_one
    | succ n ih => rw [pow_succ]; exact OrderedRing.mul_pos ih rp
  obtain ⟨n,hn⟩ := arch.unbounded (r^W) (powpos W) B
  refine ⟨n,?_⟩
  intro α L w le cap
  have e := OrderedRing.natCast_le_natCast_of_le (R:=K) _ _ le
  have b := OrderedRing.mul_le_mul_of_nonneg_right e (IntegralRounding.power_nonneg (by grind : 0≤r) W)
  have c := capped_weight_sum L w W r (by grind) r1 cap
  grind

#print axioms capped_rank_limit
end SFTDimension.MarkedBorder
