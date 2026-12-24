import SFTDimension.Range
import SFTDimension.Sign

/-!
The sign–gyration character is additive under composition on the labelled
periodic system. Orbit permutations reindex the second phase sum. Signs
from shorter periods add after multiplication by the half-period.
-/

namespace SFTDimension.Periodic

/-- Composition in path order, first p, then q. -/
def composePerm {α : Type} (p q : Perm α) : Perm α where
  act x := q.act (p.act x)
  undo y := p.undo (q.undo y)
  left x := by rw [q.left, p.left]
  right y := by rw [p.right, q.right]

variable {m n : Nat}

theorem composePerm_commutes (p q : Perm (Points m n)) (hp : Commutes p)
    (hq : Commutes q) : Commutes (composePerm p q) := by
  intro x
  change q.act (p.act (step x)) = step (q.act (p.act x))
  rw [hp, hq]

/-! ### Reindex the sum over orbit labels -/

private theorem prefixCongr {k : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < k → f i = g i) : sumFirst f k = sumFirst g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumFirst, sumFirst, ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem prefixMod {k : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < k → f i = g i % n) : sumFirst f k % n = sumFirst g k % n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumFirst, sumFirst, ← Nat.mod_add_mod, ih (fun i hi => h i (by omega)),
        h k (by omega), Nat.mod_add_mod, Nat.add_mod_mod]

private theorem prefixAdd (f g : Nat → Nat) (k) :
    sumFirst (fun i => f i + g i) k = sumFirst f k + sumFirst g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFirst, ih]
    omega

private theorem prefixHit (k r d : Nat) :
    sumFirst (fun i => if i = k then d else 0) r = if k < r then d else 0 := by
  induction r with
  | zero => simp [sumFirst]
  | succ r ih =>
    rw [sumFirst, ih]
    (repeat' split) <;> omega

private def labelSum (f : Fin m → Nat) := sumFirst (extend f) m

private theorem labelSum_zero : labelSum (fun _ : Fin m => 0) = 0 := by
  have h := prefixHit m m 0
  simp only [ite_self, Nat.lt_irrefl] at h
  refine Eq.trans ?_ h
  apply prefixCongr
  intro i hi
  simp [extend, hi]

private theorem labelSum_add (f g : Fin m → Nat) :
    labelSum (fun i => f i + g i) = labelSum f + labelSum g := by
  unfold labelSum
  rw [← prefixAdd]
  apply prefixCongr
  intro i hi
  simp [extend, hi]

private theorem labelSum_hit (f : Fin m → Nat) (k : Fin m) (d : Nat)
    (hf : ∀ i, f i = if i = k then d else 0) : labelSum f = d := by
  have h := prefixHit k.val m d
  rw [if_pos k.isLt] at h
  refine Eq.trans ?_ h
  apply prefixCongr
  intro i hi
  simp [extend, hi, hf, Fin.ext_iff]

private theorem interchangeAux (f : Fin m → Nat → Nat) (k : Nat) :
    labelSum (fun i => sumFirst (f i) k) =
    sumFirst (fun j => labelSum (fun i => f i j)) k := by
  induction k with
  | zero => exact labelSum_zero
  | succ k ih =>
    simp only [sumFirst]
    rw [labelSum_add, ih]

private theorem interchange (f : Fin m → Fin n → Nat) :
    labelSum (fun i => labelSum (f i)) =
    labelSum (fun j => labelSum (fun i => f i j)) := by
  refine (interchangeAux (fun i => extend (f i)) n).trans ?_
  apply prefixCongr
  intro j hj
  simp [extend, hj]

/-- Count a permutation matrix weighted by f, first by rows, then by columns. -/
private theorem labelSum_reindex (σ : Perm (Fin m)) (f : Fin m → Nat) :
    labelSum (fun i => f (σ.act i)) = labelSum f := by
  let b := fun i j : Fin m => if j = σ.act i then f j else 0
  have row : (fun i => labelSum (b i)) = (fun i => f (σ.act i)) := by
    funext i
    apply labelSum_hit _ (σ.act i)
    intro j
    by_cases h : j = σ.act i <;> simp [b, h]
  have col : (fun j => labelSum (fun i => b i j)) = f := by
    funext j
    apply labelSum_hit _ (σ.undo j)
    intro i
    have e : j = σ.act i ↔ i = σ.undo j := by
      constructor
      · intro h
        rw [h, σ.left]
      · intro h
        rw [h, σ.right]
    simp only [b, e]
  exact row.symm ▸ col ▸ interchange b

/-! ### Gyration, the sign carry, and their sum -/

private def phase (p : Perm (Points m n)) (hn : 0 < n) (i : Fin m) : Nat :=
  (p.act (atZero hn i)).2.val

private theorem phaseSum_eq (p : Perm (Points m n)) (hn : 0 < n) :
    phaseSum p = labelSum (phase p hn) := by
  unfold phaseSum
  rw [dif_pos hn]
  rfl

theorem gyration_comp (p q : Perm (Points m n)) (hp : Commutes p)
    (hq : Commutes q) (hn : 0 < n) :
    gyration (composePerm p q) = (gyration p + gyration q) % n := by
  unfold gyration
  rw [phaseSum_eq _ hn, phaseSum_eq p hn, phaseSum_eq q hn, ← Nat.add_mod,
      ← labelSum_reindex (induced p hp hn) (phase q hn), ← labelSum_add]
  apply prefixMod
  intro i hi
  simp only [extend, hi, dite_true, phase, composePerm]
  rw [coordinates q hq hn (p.act (atZero hn ⟨i,hi⟩))]
  rfl

private theorem offset_carry_add (b d : Nat → Bool) (n : Nat) (hn : 0 < n) :
    offset n (carry (fun i => b i ^^ d i) n) =
      (offset n (carry b n) + offset n (carry d n)) % n := by
  rw [carry_xor]
  by_cases he : n % 2 = 0
  · have hh : n / 2 < n := by omega
    have hd : n / 2 + n / 2 = n := by omega
    cases carry b n <;> cases carry d n <;>
      simp [offset, hd, Nat.mod_eq_of_lt hh]
  · have hz (ε : Nat → Bool) : carry ε n = false := by
      rw [carry, if_neg (by omega), if_neg he]
    simp [offset, hz]

theorem sign_comp (p q : Perm (Points m n)) (hp : Commutes p)
    (hq : Commutes q) :
    sign (composePerm p q) = (sign p ^^ sign q) := by
  by_cases hn : 0 < n
  · have eq : (fun i => ((composePerm p q).act (atZero hn i)).1) =
        (fun i => (induced q hq hn).act ((induced p hp hn).act i)) := by
      funext i
      have h := congrArg Prod.fst (coordinates q hq hn (p.act (atZero hn i)))
      exact h
    simp only [sign, dif_pos hn, eq]
    exact oddSign_comp (induced p hp hn) (induced q hq hn)
  · simp [sign, hn]

/-- Additivity in every positive degree, including absent orbit lengths. -/
theorem sg_comp {a : Nat → Nat} (p q : System a)
    (hp : ∀ i, Commutes (p i)) (hq : ∀ i, Commutes (q i))
    (n : Nat) (hn : 0 < n) :
    sg (fun i => composePerm (p i) (q i)) n = (sg p n + sg q n) % n := by
  have eq : (fun i => sign (composePerm (p i) (q i))) =
      (fun i => sign (p i) ^^ sign (q i)) :=
    funext fun i => sign_comp _ _ (hp i) (hq i)
  unfold sg
  rw [gyration_comp (p n) (q n) (hp n) (hq n) hn, eq,
    offset_carry_add (fun i => sign (p i)) (fun i => sign (q i)) n hn]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1
  omega

end SFTDimension.Periodic
