import Central

/-!
## Simultaneous elementary words and exact comparison of classes

This is stronger than coefficientwise congruence. Two elementary matrices
admit a single common sequence of indices with congruent parameters if
and only if their relative word is in the normal closure. In particular
this allows normalization without assuming an injective reduction map.
-/

namespace IntegralCorrection
open Matrix
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B C D G H : Sq ι R} {d e : R}

def Aligned (d : R) (A B : Sq ι R) :=
  ∃ X : Sq ι (pairs d), Word 1 X ∧ (left d).mapMatrix X = A ∧ (right d).mapMatrix X = B

theorem Aligned.one : Aligned d (1 : Sq ι R) 1 :=
  ⟨_,.one,map_one _,map_one _⟩

theorem Aligned.atom (i j : ι) (ne : i ≠ j) {a b : R} (h : d ∣ a-b) :
    Aligned d (root i j a) (root i j b) :=
  ⟨_,.atom i j (⟨(a,b),h⟩ : pairs d) ne (one_dvd _), root_map _ _ _ _, root_map _ _ _ _⟩

theorem Aligned.mul (x : Aligned d A B) (y : Aligned d C D) : Aligned d (A*C) (B*D) := by
  obtain ⟨X,p,rfl,rfl⟩ := x
  obtain ⟨Y,q,rfl,rfl⟩ := y
  exact ⟨_,p.mul q,map_mul _ _ _, map_mul _ _ _⟩

theorem Aligned.refl (p : Word 1 A) : Aligned d A A := by
  induction p with
  | one => exact .one
  | atom i j a ne _ => exact .atom i j ne (by simp)
  | mul _ _ x y => exact x.mul y

theorem Aligned.normal (x : Aligned d A B) (inv : B*C=1) : Normal d (A*C) := by
  obtain ⟨X,p,rfl,rfl⟩ := x
  exact agree (left d) (right d) (fun u => u.property) p C inv

theorem Aligned.congr (x : Aligned d A B) : Congr d A B := by
  obtain ⟨X,_,rfl,rfl⟩ := x
  exact fun i j => (X i j).property

theorem Word.inv_of (w : Word d A) (inv : A*B=1) : Word d B := by
  obtain ⟨C,p,_,ca⟩ := w.inverse
  rwa [← one_mul B, ← ca, mul_assoc,inv,mul_one]

theorem Normal.aligned (h : Normal d A) : Aligned d A 1 := by
  induction h with
  | one => exact .one
  | conjugate i j a ne da G H w gh _ =>
    have h := Aligned.atom i j ne (d:=d) (a:=a) (b:=0) (by rwa [sub_zero])
    have u := ((Aligned.refl w).mul h).mul (.refl (w.inv_of gh))
    rwa [root_zero,mul_one,gh] at u
  | mul _ _ x y => simpa only [one_mul] using x.mul y

theorem aligned_iff (w : Word 1 B) (bc : B*C=1) (cb : C*B=1) :
    Aligned d A B ↔ Normal d (A*C) := by
  refine ⟨fun h => h.normal bc, fun h => ?_⟩
  have t := h.aligned.mul (.refl w)
  rwa [mul_assoc,cb,mul_one,one_mul] at t

theorem Normal.weaken (sub : e ∣ d) (h : Normal d A) : Normal e A := by
  induction h with
  | one => exact .one
  | conjugate i j a ne da G H w gh hg =>
    exact .conjugate i j a ne (sub.trans da) _ _ w gh hg
  | mul _ _ x y => exact .mul x y

theorem Aligned.weaken (sub : e ∣ d) (x : Aligned d A B) : Aligned e A B := by
  obtain ⟨X,p,rfl,rfl⟩ := x
  have q := p.map (right d)
  obtain ⟨_,_,bc,cb⟩ := q.inverse
  exact (aligned_iff q bc cb).mpr (((aligned_iff q bc cb).mp ⟨X,p,rfl,rfl⟩).weaken sub)

theorem doubled_delay {n : ℕ} (hn : 3 ≤ n) (l : ℕ)
    {A B C : Matrix (Fin n) (Fin n) (Polynomial ℤ)}
    (x : Aligned (Polynomial.X^(2*l)) A B) (bc : B*C=1) :
    Word (Polynomial.X^l) (A*C) := polynomial_delay hn l (x.normal bc)

end IntegralCorrection
