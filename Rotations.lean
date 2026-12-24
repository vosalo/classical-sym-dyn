import Aligned
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
## A normalized rotation on a single cyclic presentation

The construction uses no localization. Its output is a pair of elementary
matrices over the original ring. It does not assert that these matrices
are products of positive graph moves.
-/

namespace IntegralCorrection.Rotation
open Matrix
variable {R : Type} [CommRing R]
abbrev Two (R : Type) := Sq (Fin 2) R

def F (q : R) : Two R := !![q,0;0,1]
def E (x : R) : Two R := root 0 1 x
def H (x : R) : Two R := root 1 0 x

theorem E_eq (x : R) : E x = !![1,x;0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E, root_entries]

theorem H_eq (x : R) : H x = !![1,0;x,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, root_entries]

theorem we (x : R) : Word 1 (E x) := .atom _ _ _ (by decide) (one_dvd _)
theorem wh (x : R) : Word 1 (H x) := .atom _ _ _ (by decide) (one_dvd _)

variable {a b d q p : R} {A B C D : Two R}

/-- The induced first-coordinate action modulo q, in column convention. -/
def Acts (q b : R) (A : Two R) := q ∣ A 0 0 - b ∧ q ∣ A 0 1

theorem Acts.mul (x : Acts q a A) (y : Acts q b B) : Acts q (a*b) (A*B) := by
  simp only [Acts, mul_apply, Fin.sum_univ_two]
  constructor
  · rw [show A 0 0 * B 0 0 + A 0 1 * B 1 0 - a*b =
        (A 0 0 - a)*B 0 0 + a*(B 0 0-b) + A 0 1 * B 1 0 by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left x.1 _) (dvd_mul_of_dvd_right y.1 _))
      (dvd_mul_of_dvd_left x.2 _)
  · exact dvd_add (dvd_mul_of_dvd_right y.2 _) (dvd_mul_of_dvd_left x.2 _)

theorem sandwich (x : A * F q = F q * B) (y : C * F q = F q * D) :
    A * C * F q = F q * (B * D) := by
  rw [mul_assoc, y, ← mul_assoc,x,mul_assoc]

theorem refl (d : R) (A : Two R) : Congr d A A := by intro i j; simp

/-- Modify a word to act trivially on the quotient while retaining
its entire left jet, assuming only that q has an inverse modulo d. -/
theorem lift_word (pinv : d ∣ q*p-1) (w : Word 1 A) :
    ∃ C D : Two R, Word 1 C ∧ Word 1 D ∧ C * F q = F q * D ∧
      Acts q 1 C ∧ Aligned d C A ∧ Aligned (q-1) C D := by
  induction w with
  | one => exact ⟨_,_,.one,.one,by simp,by simp [Acts], .one,.one⟩
  | atom i j x ne _ =>
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | skip
    · refine ⟨_,_,we (q*p*x),we (p*x),?_,?_,?_,?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [F, E_eq, mul_apply, Fin.sum_univ_two, mul_assoc]
      · simp [Acts,E_eq,mul_assoc]
      · apply Aligned.atom 0 1 (by decide)
        rw [show q*p*x-x = (q*p-1)*x by ring]
        exact dvd_mul_of_dvd_left pinv _
      · apply Aligned.atom 0 1 (by decide)
        rw [show q*p*x-p*x = (q-1)*(p*x) by ring]
        exact dvd_mul_right _ _
    · refine ⟨_,_,wh x,wh (q*x),?_,?_,.refl (wh x),?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [F, H_eq, mul_apply, Fin.sum_univ_two, mul_comm]
      · simp [Acts,H_eq]
      · apply Aligned.atom 1 0 (by decide)
        rw [show x-q*x = (q-1)*(-x) by ring]
        exact dvd_mul_right _ _
  | mul _ _ h k =>
    obtain ⟨A,B,wA,wB,m,t,v,l⟩ := h
    obtain ⟨C,D,wC,wD,n,u,e,k'⟩ := k
    exact ⟨_,_,wA.mul wC,wB.mul wD,sandwich m n,by simpa using t.mul u,v.mul e,l.mul k'⟩

theorem trans {X Y Z : Two R} (h : Congr d X Y) (k : Congr d Y Z) : Congr d X Z := by
  intro i j
  rw [← sub_add_sub_cancel (X i j) (Y i j) (Z i j)]
  exact dvd_add (h i j) (k i j)

theorem other_jet (pinv : d ∣ q*p-1) (rel : A * F q = F q * B)
    (jet : Congr d A 1) : Congr d B 1 := by
  have pq : Congr d (F p * F q) 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [F, mul_apply, Fin.sum_univ_two]
    rwa [mul_comm]
  have h := (refl d (F p)).mul (jet.mul (refl d (F q)))
  rw [rel,one_mul,← mul_assoc] at h
  have k := pq.mul (refl d B)
  rw [one_mul] at k
  exact trans (Y := F p * F q * B) (fun i j => by rw [← neg_sub]; exact dvd_neg.mpr (k i j))
    (trans h pq)

/-- Take a cyclic automorphism to any depth where its presentation
is a unit. The multiplier on the first coordinate is unchanged. -/
theorem normalize (pinv : d ∣ q*p-1) (x : Word 1 A) (y : Word 1 B)
    (rel : A * F q = F q * B) (act : Acts q b A)
    {Z : Two R} (ratio : Z * B = A) :
    ∃ U V : Two R, Word 1 U ∧ Word 1 V ∧ U * F q = F q * V ∧
      Acts q b U ∧ Congr d U 1 ∧ Congr d V 1 ∧ Normal d U ∧ Aligned (1-q) U (Z*V) := by
  obtain ⟨I,wI,ai,_⟩ := x.inverse
  obtain ⟨C,D,wC,wD,h,u,v,l⟩ := lift_word pinv wI
  have k := (Aligned.refl x).mul v
  rw [ai] at k
  have nk : Normal d (A*C) := by simpa using k.normal (one_mul _)
  refine ⟨_,_,x.mul wC,y.mul wD,sandwich rel h,by simpa using act.mul u,
    k.congr,other_jet pinv (sandwich rel h) k.congr,nk,?_⟩
  rw [← mul_assoc,ratio]
  exact (Aligned.refl x).mul (l.weaken (by rw [← neg_sub 1 q]; exact dvd_neg.mpr (dvd_refl _)))

def S : Two R := E 1 * H (-1) * E 1
theorem ws : Word 1 (S : Two R) := ((we _).mul (wh _)).mul (we _)

theorem rotL (a b : R) : S * H b * E (-a) = !![b,1-a*b;-1,a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S,E_eq,H_eq,mul_apply,Fin.sum_univ_two]; ring

theorem rotR (a b : R) : H a * S * H b = !![b,1;-(1-a*b),a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S,E_eq,H_eq,mul_apply,Fin.sum_univ_two]; ring

/-- The signed swap conjugates the opposite-root commutator. -/
def ratioWord (a b : R) : Two R :=
  S * (H b * E (-a) * H (-b) * E a) * (E (-1) * H 1 * E (-1))

theorem ratio_eq (a b : R) : ratioWord a b * (H a * S * H b) = S * H b * E (-a) := by
  rw [rotR,rotL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ratioWord,S,E_eq,H_eq,mul_apply,Fin.sum_univ_two] <;> ring

theorem rotation (a b : R) (pinv : d ∣ (1-a*b)*p-1) :
    ∃ U V : Two R, Word 1 U ∧ Word 1 V ∧ U * F (1-a*b) = F (1-a*b) * V ∧
      Acts (1-a*b) b U ∧ Congr d U 1 ∧ Congr d V 1 ∧
      Normal d U ∧ Aligned (1-(1-a*b)) U (ratioWord a b * V) := by
  apply normalize pinv ((ws.mul (wh b)).mul (we (-a))) (((wh a).mul ws).mul (wh b))
  · rw [rotL,rotR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, mul_apply,Fin.sum_univ_two]; ring
  · rw [rotL]
    simp [Acts]
  · exact ratio_eq a b

theorem geometric (x : R) (m : ℕ) : ∃ p : R, (1-x)*p = 1-x^m := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨p,h⟩ := ih
    refine ⟨p+x^m,?_⟩
    rw [mul_add,h,pow_succ]
    ring

/-- The diagonal presentation of an i-cycle admits a rotation by −r
at every prescribed jet depth m, over the integral polynomial ring. -/
theorem cycle (m i r : ℕ) (hi : 0 < i) (hr : r ≤ i) :
    let t : Polynomial ℤ := Polynomial.X
    let q := 1-t^i
    ∃ U V : Two (Polynomial ℤ), Word 1 U ∧ Word 1 V ∧ U * F q = F q * V ∧
      Acts q (t^(i-r)) U ∧ Congr (t^m) U 1 ∧ Congr (t^m) V 1 ∧
      Normal (t^m) U ∧ Aligned (t^i) U (ratioWord (t^r) (t^(i-r)) * V) := by
  let t : Polynomial ℤ := Polynomial.X
  obtain ⟨p,h⟩ := geometric (t^i) m
  have pinv : t^m ∣ (1-t^r*t^(i-r))*p-1 := by
    rw [← pow_add,Nat.add_sub_of_le hr,h,sub_right_comm,sub_self,zero_sub,← pow_mul]
    exact dvd_neg.mpr (pow_dvd_pow t (by simpa using Nat.mul_le_mul_right m hi))
  have g := rotation _ _ pinv
  rw [← pow_add,Nat.add_sub_of_le hr,sub_sub_cancel] at g
  exact g

end IntegralCorrection.Rotation
