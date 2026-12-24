import SFTDimension.SeriesPivot
import SFTDimension.SeriesDiagonal
import SFTDimension.SeriesRows

/-!
Elimination at any positive depth. Each row shear is still zero to
that depth, so all diagonal entries remain units and no permutation
or auxiliary coordinate is needed. The length bound d² includes
idle steps. It is independent of the input coefficients.
-/
namespace SFTDimension.SeriesDeterminant
open Lean.Grind Semiring Std SeriesInverse
open IntegralRounding (sum_zero)
variable {K : Type} [CommRing K] {d a n m : Nat}

def DeepMatrix (a : Nat) (M : Mat K d) :=
  ∀ i j n, n < a → M i j n = if i = j then unit K n else 0

theorem delayed_mul {x : Nat → K} (h : Delay a x) (y : Nat → K) :
    Delay a (mul x y) := by
  intro l hl
  apply sum_zero
  intro i
  dsimp only
  rw [h _ (by omega),zero_mul]

theorem deep_shear {M : Mat K d} (f : DeepMatrix a M) {x : Nat → K}
    (h : Delay a x) (i j : Fin d) : DeepMatrix a (addRow M i j x) := by
  intro k b n l
  simp only [addRow,delayed_mul h _ n l,add_zero,ite_self,f _ _ _ l]

inductive Sweep (a : Nat) : Nat → Mat K d → Mat K d → Prop where
  | stay (M) : Sweep a 0 M M
  | idle (M) : Sweep a 1 M M
  | root (M : Mat K d) {i j : Fin d} (ne : i ≠ j) (h : Delay a (M i j)) :
    Sweep a 1 M (addRow M i j (pivot (M i j) (M j j)))
  | trans {M N D : Mat K d} {u v} : Sweep a u M N → Sweep a v N D → Sweep a (u+v) M D

theorem Sweep.deep {M D : Mat K d} (s : Sweep a n M D)
    (p : DeepMatrix a M) : DeepMatrix a D := by
  induction s with
  | stay | idle => exact p
  | root _ _ h => exact deep_shear p (pivot_delay _ h) _ _
  | trans _ _ i j => exact j (i p)

def Cleared (M : Mat K d) (n m : Nat) :=
  ∀ i j : Fin d, i ≠ j → (j.val < n ∨ (j.val = n ∧ i.val < m)) → M i j = fun _ => 0

theorem step {M : Mat K d} (h : DeepMatrix a M) (ha : 0 < a)
    (hn : n < d) (hm : m < d) (c : Cleared M n m) :
    ∃ D, Sweep a 1 M D ∧ Cleared D n (m+1) := by
  by_cases same : m=n
  · refine ⟨_,.idle M,fun i j ne w => c i j ne ?_⟩
    have z : i.val ≠ j.val := fun e => ne (Fin.ext e)
    omega
  let i : Fin d := ⟨m,hm⟩
  let j : Fin d := ⟨n,hn⟩
  have ne : i ≠ j := fun e => same (congrArg Fin.val e)
  have p : Delay a (M i j) := by intro l hl; rw [h _ _ _ hl,if_neg ne]
  have u : M j j 0 = 1 := by rw [h _ _ _ ha,if_pos rfl]; rfl
  refine ⟨_,.root M ne p,?_⟩
  intro k b diff z
  have hi : i.val = m := rfl
  have hj : j.val = n := rfl
  by_cases hit : k = i
  · subst k
    change (fun t => if i = i then M i b t + mul (pivot (M i j) (M j j)) (M j b) t else M i b t) = _
    simp only [if_true]
    by_cases col : b = j
    · subst b; exact pivot_cancel _ _ u
    have w : b.val ≠ j.val := fun e => col (Fin.ext e)
    rw [c j b (Ne.symm col) (Or.inl (by omega)),add_zero_mul,c i b diff (Or.inl (by omega))]
  · have w : k.val ≠ i.val := fun e => hit (Fin.ext e)
    change (fun t => if k = i then M k b t + mul (pivot (M i j) (M j j)) (M j b) t else M k b t) = _
    simp only [if_neg hit]
    exact c k b diff (by omega)

theorem finish_column {M : Mat K d} (h : DeepMatrix a M) (ha : 0 < a)
    (hn : n < d) (c : Cleared M n 0) (hm : m ≤ d) :
    ∃ D, Sweep a m M D ∧ Cleared D n m := by
  induction m with
  | zero => exact ⟨M,.stay _,c⟩
  | succ m ih =>
    obtain ⟨D,s,g⟩ := ih (by omega)
    obtain ⟨E,t,u⟩ := step (s.deep h) ha hn hm g
    exact ⟨E,s.trans t,u⟩

theorem finish_columns {M : Mat K d} (h : DeepMatrix a M) (ha : 0 < a) (hn : n ≤ d) :
    ∃ D, Sweep a (n*d) M D ∧ Cleared D n 0 := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨M,.stay _,fun i j _ z => by omega⟩
  | succ n ih =>
    obtain ⟨D,s,g⟩ := ih (by omega)
    obtain ⟨E,t,u⟩ := finish_column (s.deep h) ha hn g (Nat.le_refl d)
    rw [Nat.succ_mul]
    exact ⟨E,s.trans t,fun i j ne w => u i j ne (by omega)⟩

theorem eliminate {M : Mat K d} (h : DeepMatrix a M) (ha : 0 < a) :
    ∃ D, Sweep a (d*d) M D ∧ (∀ i j, i ≠ j → D i j = fun _ => 0) := by
  obtain ⟨D,z,p⟩ := finish_columns h ha (Nat.le_refl d)
  exact ⟨D,z,fun i j l => p i j l (Or.inl j.isLt)⟩

theorem Sweep.invariant {M D : Mat K d} (s : Sweep a n M D) (Y : Mat K d) :
    det D = det M ∧ det (compose D Y) = det (compose M Y) := by
  induction s with
  | stay | idle => exact ⟨rfl,rfl⟩
  | root _ ne _ =>
    rw [compose_addRow,det_addRow _ _ _ _ ne,det_addRow _ _ _ _ ne]
    exact ⟨rfl,rfl⟩
  | trans _ _ i j => exact ⟨j.1.trans i.1,j.2.trans i.2⟩

theorem deep_mul {M : Mat K d} (h : DeepMatrix a M) (ha : 0 < a) (Y : Mat K d) :
    det (compose M Y) = mul (det M) (det Y) := by
  obtain ⟨D,z,p⟩ := eliminate h ha
  have v := z.invariant Y
  rw [←v.2,←v.1,diagonal_mul _ _ p]

theorem Sweep.integral {M D : Mat K d} (s : Sweep a n M D)
    (p : ∀ i j, Integral (M i j)) : ∀ i j, Integral (D i j) := by
  induction s with
  | stay | idle => exact p
  | trans _ _ i j => exact j (i p)
  | @root X i j ne _ =>
    intro k b l
    rw [addRow]
    split
    · obtain ⟨z,f⟩ := p k b l
      obtain ⟨w,g⟩ := integral_product (pivot_integral (p i j) (p j j)) (p j b) l
      exact ⟨z+w,by rw [Ring.intCast_add,f,g]⟩
    exact p k b l

theorem deep_initial {P : IntegralRounding.Series K d} (h : IntegralRounding.Delay a P) :
    DeepMatrix a (entries (IntegralRounding.plus P)) := by
  rw [←near_entries]
  intro i j k l
  unfold near entries
  rw [h k l,add_zero]

attribute [local instance] Semiring.natCast Ring.intCast
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
  [DecidableLE K] {r b : K}

/-- Right rounding in determinant one, with no bound on the matrix or
its inverse. All error estimates are uniform over finite cutoffs. -/
theorem round_SL (F : IntegralRounding.Floor K)
    {P : IntegralRounding.Series K (d+1)} (ha : 0 < a) (h : IntegralRounding.Delay a P)
    (sl : det (entries (IntegralRounding.plus P)) = unit K)
    (hr : 0 ≤ r) (lt : r < 1) (bp : 0 ≤ b) (hb : b ≤ 1)
    (costOK : r^a ≤ (b+b)*(1-r))
    (tiny : (cost (d+1):K)*b + (cost (d+1):K)*b ≤ 1) :
    let A := entries (IntegralRounding.plus P)
    let E := entries (IntegralRounding.error F (IntegralRounding.plus P))
    Delayed a (correct E) ∧ (∀ n, Bounded r (allowance (d+1) b) n (correct E)) ∧
      det (near (correct E)) = unit K ∧
      det (compose A (near (correct E))) = unit K ∧
      ∀ i j, Integral (compose A (near (correct E)) i j) := by
  apply finish F ha h hr lt bp hb costOK tiny
  rw [deep_mul (deep_initial h) ha,sl,unit_mul]

end SFTDimension.SeriesDeterminant
