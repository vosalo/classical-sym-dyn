import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
## Replacing conjugates by ordinary delayed elementary matrices

Everything down to the last corollary works over every commutative ring.
A delay is specified by a single element d. Later d is X^l in ℤ[X].
The intermediate factors in an ordinary word have parameters divisible
by d even when the conjugating matrix has no such divisibility.
-/

namespace IntegralCorrection
open Matrix
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Sq (ι R : Type) := Matrix ι ι R
def basisV (i : ι) : ι → R := Pi.single i 1

def transv (a : R) (u v : ι → R) : Sq ι R := 1 + a • vecMulVec u v
def root (i j : ι) (a : R) : Sq ι R := transv a (basisV i) (basisV j)

omit [Fintype ι] in
theorem root_entries (i j : ι) (a : R) :
    root i j a = 1 + Matrix.single i j a := by
  unfold root transv
  congr 1
  ext p q
  by_cases hp : p = i <;> by_cases hq : q = j <;>
    simp [basisV, single_apply, vecMulVec_apply, hp, hq] <;> grind

inductive Word (d : R) : Sq ι R → Prop
  | one : Word d 1
  | atom (i j : ι) (a : R) (ne : i ≠ j) (div : d ∣ a) : Word d (root i j a)
  | mul {A B} : Word d A → Word d B → Word d (A*B)

inductive Normal (d : R) : Sq ι R → Prop
  | one : Normal d 1
  | conjugate (i j : ι) (a : R) (ne : i ≠ j) (div : d ∣ a)
      (G H : Sq ι R) (elem : Word 1 G) (gh : G*H=1) (hg : H*G=1) :
      Normal d (G * root i j a * H)
  | mul {A B} : Normal d A → Normal d B → Normal d (A*B)

variable {u v w z : ι → R} {a b d : R}

theorem transv_mul (hz : v ⬝ᵥ w = 0) :
    transv a u v * transv b w z =
      1 + (a • vecMulVec u v + b • vecMulVec w z) := by
  unfold transv
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm,
      vecMulVec_mul_vecMulVec, hz]
  simp [add_assoc,add_comm]

theorem root_mul (i j : ι) (ne : i ≠ j) (a b : R) :
    root i j a * root i j b = root i j (a+b) := by
  unfold root
  rw [transv_mul (by simp [basisV, ne.symm])]
  rw [transv, add_smul]

omit [Fintype ι] in
@[simp] theorem root_zero (i j : ι) : root i j (0:R) = 1 := by
  simp [root,transv]

theorem t_add_right (h : v ⬝ᵥ u = 0) :
    transv a u (v + w) = transv a u v * transv a u w := by
  rw [transv_mul h, transv, vecMulVec_add, smul_add]

theorem t_add_left (h : v ⬝ᵥ w = 0) :
    transv a (u + w) v = transv a u v * transv a w v := by
  rw [transv_mul h, transv, add_vecMulVec, smul_add]

theorem right_sum {κ : Type} (s : Finset κ) (f : κ → ι → R)
    (h : ∀ i, f i ⬝ᵥ u = 0)
    (p : ∀ i, Word d (transv a u (f i))) :
    Word d (transv a u (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [transv] using (Word.one (ι := ι) (R := R) (d := d))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,t_add_right (h i)]
    exact .mul (p i) ih

theorem left_sum {κ : Type} (s : Finset κ) (f : κ → ι → R)
    (h : ∀ i, v ⬝ᵥ f i = 0)
    (p : ∀ i, Word d (transv a (f i) v)) :
    Word d (transv a (∑ i ∈ s, f i) v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [transv] using (Word.one (ι := ι) (R := R) (d := d))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm (f i),t_add_left (h i)]
    exact .mul ih (p i)

theorem basis_expansion (u : ι → R) : (∑ i, u i • basisV i) = u := by
  funext k
  simp [Finset.sum_apply, basisV, Pi.single_apply]

theorem row_word (k : ι) (h : v k = 0) (da : d ∣ a) :
    Word d (transv a (basisV k) v) := by
  rw [← basis_expansion v]
  apply right_sum
  · intro j
    by_cases hj : k = j
    · subst j; simp [h]
    · simp [basisV, hj]
  · intro j
    by_cases hj : k = j
    · subst j; simpa [h, transv] using (Word.one (ι := ι) (d := d))
    · rw [transv, vecMulVec_smul, ← SemigroupAction.mul_smul]
      exact Word.atom k j _ hj (dvd_mul_of_dvd_left da _)

theorem col_word (k : ι) (h : u k = 0) (da : d ∣ a) :
    Word d (transv a u (basisV k)) := by
  rw [← basis_expansion u]
  apply left_sum
  · intro j
    by_cases hj : j = k
    · subst j; simp [h]
    · simp [basisV, dotProduct_smul,hj]
  · intro j
    by_cases hj : j = k
    · subst j; simpa [h, transv] using (Word.one (ι := ι) (d := d))
    · rw [transv, smul_vecMulVec, ← SemigroupAction.mul_smul]
      exact Word.atom j k _ hj (dvd_mul_of_dvd_left da _)

private theorem comm_sq (A B : Sq ι R) (ha : A*A=0) (hb : B*B=0) (hc : B*A=0) :
    (1+A)*(1+B)*(1 + -A)*(1 + -B) = 1+A*B := by
  simp only [add_mul, mul_add, mul_one, one_mul, neg_mul, mul_neg,
    mul_assoc, ha, hb, hc, zero_mul, mul_zero]
  abel

theorem cross (k : ι) (hu : u k = 0) (hv : v k = 0) (h : v ⬝ᵥ u = 0) (a b : R) :
    transv a u (basisV k) * transv b (basisV k) v *
      transv (-a) u (basisV k) * transv (-b) (basisV k) v = transv (a*b) u v := by
  simp only [transv, neg_smul]
  rw [comm_sq]
  · rw [smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec]
    simp [basisV, SemigroupAction.mul_smul]
  · rw [smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec]
    simp [basisV,hu]
  · rw [smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec]
    simp [basisV,hv]
  · rw [smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec,h]
    simp

/-- A zero in the row provides the extra coordinate. The column need not
vanish there. First remove exactly that coordinate from the column. -/
theorem one_spare (k : ι) (hv : v k = 0) (h : v ⬝ᵥ u = 0)
    (da : d ∣ a) (db : d ∣ b) : Word d (transv (a*b) u v) := by
  let x := u - u k • basisV k
  have hx : x k = 0 := by simp [x,basisV]
  have hz : v ⬝ᵥ x = 0 := by simp [x,dotProduct_sub,dotProduct_smul,basisV,h,hv]
  have hu : u = u k • basisV k + x := by simp [x]
  conv => arg 2; arg 2; rw [hu]
  rw [t_add_left hz, ← cross k hx hv hz]
  apply Word.mul
  · rw [transv, smul_vecMulVec, ← SemigroupAction.mul_smul]
    exact row_word k hv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da _) _)
  · exact .mul (.mul (.mul (col_word k hx da) (row_word k hv db))
      (col_word k hx (dvd_neg.mpr da))) (row_word k hv (dvd_neg.mpr db))

def piece (u v w : ι → R) (p q : ι) : ι → R :=
  (v p * w q) • (u q • basisV p - u p • basisV q)

theorem piece_kills (p q : ι) : piece u v w p q ⬝ᵥ u = 0 := by
  simp [piece, smul_dotProduct,sub_dotProduct,basisV, mul_comm]

theorem piece_sum (hv : v ⬝ᵥ u = 0) (hw : w ⬝ᵥ u = 1) :
    (∑ p, ∑ q, piece u v w p q) = v := by
  funext k
  have term (p q : ι) : piece u v w p q k =
      (if k = p then v k * (w q * u q) else 0) -
      (if k = q then w k * (v p * u p) else 0) := by
    by_cases hp : p = k <;> by_cases hq : q = k <;>
      simp [piece,basisV,hp,hq,eq_comm (a:=k)] <;> ring
  simp only [Finset.sum_apply, term, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun p q => if k = p then v k * (w q * u q) else 0)]
  unfold dotProduct at hw hv
  simp [← Finset.mul_sum, hw,hv]

/-- The extra slot may be chosen separately for every summand. -/
def Spare (ι : Type) := ∀ p q : ι, ∃ k : ι, k ≠ p ∧ k ≠ q

theorem spare_fin {n : ℕ} (h : 3 ≤ n) : Spare (Fin n) := by
  intro p q
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  by_cases hi : i ≠ p ∧ i ≠ q
  · exact ⟨i,hi⟩
  by_cases hj : j ≠ p ∧ j ≠ q
  · exact ⟨j,hj⟩
  exact ⟨k,by simp only [i,j,k,ne_eq,Fin.ext_iff] at hi hj ⊢; omega⟩

theorem transv_word (hs : Spare ι) (hv : v ⬝ᵥ u = 0) (hw : w ⬝ᵥ u = 1)
    (da : d ∣ a) (db : d ∣ b) : Word d (transv (a*b) u v) := by
  conv => arg 2; arg 3; rw [← piece_sum hv hw]
  apply right_sum
  · intro p
    rw [sum_dotProduct]
    simp [piece_kills]
  intro p
  apply right_sum
  · intro q; exact piece_kills p q
  intro q
  obtain ⟨k,hp,hq⟩ := hs p q
  exact one_spare k (by simp [piece,basisV,hp,hq]) (piece_kills p q) da db

theorem conjugate_word (hs : Spare ι) (G H : Sq ι R) (gh : G*H=1) (hg : H*G=1)
    (i j : ι) (ne : i ≠ j) (da : d ∣ a) (db : d ∣ b) :
    Word d (G * root i j (a*b) * H) := by
  rw [root,transv,mul_add,mul_one,mul_smul_comm,mul_vecMulVec,
    add_mul, gh, smul_mul_assoc,vecMulVec_mul]
  apply transv_word (w := basisV i ᵥ* H) hs _ _ da db
  · rw [← dotProduct_mulVec,mulVec_mulVec,hg,one_mulVec]
    simp [basisV,ne.symm]
  · rw [← dotProduct_mulVec,mulVec_mulVec,hg,one_mulVec]
    simp [basisV]

theorem normal_to_word (hs : Spare ι) {U : Sq ι R} (p : Normal (d*d) U) :
    Word d U := by
  induction p with
  | one => exact .one
  | mul _ _ e f => exact .mul e f
  | conjugate i j a ne div G H _ gh hg =>
    obtain ⟨c,rfl⟩ := div
    rw [mul_assoc d d c]
    exact conjugate_word hs G H gh hg i j ne (dvd_refl _) (dvd_mul_right _ _)

/-- The inclusion N_{2l} ⊆ ⟨x_{ij}(t^l p)⟩ in the original rank. -/
theorem polynomial_delay {n : ℕ} (hn : 3 ≤ n) (l : ℕ)
    {U : Matrix (Fin n) (Fin n) (Polynomial ℤ)}
    (p : Normal (Polynomial.X ^ (2*l)) U) : Word (Polynomial.X ^ l) U := by
  rw [two_mul, pow_add] at p
  exact normal_to_word (spare_fin hn) p

end IntegralCorrection

