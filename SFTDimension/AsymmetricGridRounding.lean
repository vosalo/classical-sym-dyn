import SFTDimension.AnalyticRounding

/-! Multiplicative rounding with a separate nonnegative delay weight
for every source and destination. The rounding error obeys the same two-sided weighted
entry delays as the original perturbation. Thus the relevant mass
bound uses a sum of the exponentially discounted vertex weights, not
the ambient rank. -/
namespace SFTDimension.AsymmetricGridRounding
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d a : Nat}
    [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

def WD (u v : Fin d → Nat) (a : Nat) (P : IntegralRounding.Series K d) : Prop :=
  ∀ n i j, n<a+u i+v j → P n i j=0

omit [DecidableLE K] in
/-- The triangular multiplication by the old coefficients respects
all entry-specific delay bounds. No restriction is put on rank. -/
theorem weighted_delayed (F : IntegralRounding.Floor K) (u v : Fin d → Nat)
    {P : IntegralRounding.Series K d} (h : WD u v a P) :
    WD u v a (IntegralRounding.error F (IntegralRounding.plus P)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j late
    rw [IntegralRounding.error.eq_def]
    have vanish (k : Fin n) :
        IntegralRounding.mul (IntegralRounding.plus P (n-k.val))
          (IntegralRounding.error F (IntegralRounding.plus P) k.val) i j=0 := by
      unfold IntegralRounding.mul
      apply sum_zero
      intro l
      by_cases hl : n-k.val<a+u i+v l
      · have pn := h (n-k.val) i l hl
        have nz : n-k.val≠0 := by omega
        rw [IntegralRounding.plus,IntegralRounding.one,if_neg nz,pn,add_zero,zero_mul]
      · rw [ih k.val k.isLt l j (by omega),mul_zero]
    unfold IntegralRounding.before
    rw [sum_zero _ vanish,add_zero,IntegralRounding.plus,h n i j late,add_zero]
    unfold IntegralRounding.one
    split
    · unfold IntegralRounding.ident
      split
      · rw [←Ring.intCast_one (α:=K)]
        exact F.fixed _
      · change F.adjust 0=0
        simpa only [Ring.intCast_zero] using F.fixed 0
    · change F.adjust 0=0
      simpa only [Ring.intCast_zero] using F.fixed 0

variable {r : K}

/-- Entrywise estimate, with the delay of this entry instead of a
common global delay. -/
theorem weighted_entry_mass (F : IntegralRounding.Floor K) (u v : Fin d → Nat)
    {P : IntegralRounding.Series K d} (h : WD u v a P) (hr : 0≤r) (rl : r<1)
    (i j : Fin d) (n : Nat) :
    let E := entries (IntegralRounding.error F (IntegralRounding.plus P))
    (mass r (E i j) n+mass r (E i j) n)*(1-r)≤r^(a+u i+v j) := by
  let q : IntegralRounding.Series K d := fun k _ _ =>
    IntegralRounding.error F (IntegralRounding.plus P) k i j
  have qd : IntegralRounding.Delay (a+u i+v j) q := by
    intro k hk _ _
    exact weighted_delayed F u v h k i j hk
  have qs : ∀ k (u v : Fin d), -F.half < q k u v ∧ q k u v≤F.half := by
    intro k _ _
    exact IntegralRounding.small F (IntegralRounding.plus P) k i j
  exact IntegralRounding.mass_bound F q qd qs hr rl i j n

/-- A per-row bound, uniform whenever the weighted vertex sum is
uniformly bounded. -/
theorem weighted_row_mass (F : IntegralRounding.Floor K) (u v : Fin d → Nat)
    {P : IntegralRounding.Series K d} (h : WD u v a P) (hr : 0≤r) (rl : r<1)
    (i : Fin d) (n : Nat) :
    let E := entries (IntegralRounding.error F (IntegralRounding.plus P))
    let M := rowMass r E i n
    (M+M)*(1-r)≤r^(a+u i)*sum d (fun j => r^(v j)) := by
  dsimp only
  unfold rowMass
  rw [←sum_add,←sum_mul_scalar]
  have t := sum_mono (f:=fun j : Fin d =>
    (mass r (entries (IntegralRounding.error F (IntegralRounding.plus P)) i j) n+
      mass r (entries (IntegralRounding.error F (IntegralRounding.plus P)) i j) n)*(1-r))
    (g:=fun j => r^(a+u i+v j)) (fun j=>weighted_entry_mass F u v h hr rl i j n)
  simp only [pow_add] at t ⊢
  rw [sum_scalar_mul] at t
  exact t

/-- Total entry mass, suitable for rank-free determinant perturbation
bounds. The estimate does not hide a factor of d: the RHS is the
product of the two weighted vertex sums. -/
theorem weighted_total_mass (F : IntegralRounding.Floor K) (u v : Fin d → Nat)
    {P : IntegralRounding.Series K d} (h : WD u v a P) (hr : 0≤r) (rl : r<1)
    (n : Nat) :
    let E := entries (IntegralRounding.error F (IntegralRounding.plus P))
    let M := sum d (fun i=>rowMass r E i n)
    let U := sum d (fun i=>r^(u i))
    let V := sum d (fun j=>r^(v j))
    (M+M)*(1-r)≤r^a*U*V := by
  dsimp only
  rw [←sum_add,←sum_mul_scalar]
  have t := sum_mono (f:=fun i : Fin d =>
    (rowMass r (entries (IntegralRounding.error F (IntegralRounding.plus P))) i n+
     rowMass r (entries (IntegralRounding.error F (IntegralRounding.plus P))) i n)*(1-r))
    (g:=fun i => r^(a+u i)*sum d (fun j=>r^(v j))) (fun i=>weighted_row_mass F u v h hr rl i n)
  simp only [pow_add] at t
  rw [sum_mul_scalar d (fun i=>r^a*r^(u i)),sum_scalar_mul d (fun i=>r^(u i))] at t
  exact t

#print axioms weighted_delayed
#print axioms weighted_entry_mass
#print axioms weighted_row_mass
#print axioms weighted_total_mass
end SFTDimension.AsymmetricGridRounding
