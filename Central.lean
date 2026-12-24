import Delayed

/-!
## Centrality of the congruence kernel

Work in the subring of pairs that agree modulo d. A single factorization
over the pair ring automatically synchronizes every letter. Congruent
matrices alone would not ensure matching classes.
-/
namespace IntegralCorrection
open Matrix
variable {R S : Type} [CommRing R] [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B C D G H : Sq ι R} {d : R}

theorem Word.inverse (h : Word d A) : ∃ B, Word d B ∧ A*B=1 ∧ B*A=1 := by
  induction h with
  | one => exact ⟨1,.one,one_mul _,one_mul _⟩
  | atom i j a ne da =>
    exact ⟨_,.atom i j (-a) ne (dvd_neg.mpr da), by rw [root_mul i j ne]; simp,
      by rw [root_mul i j ne]; simp⟩
  | @mul a b _ _ ha hb =>
    obtain ⟨c,wc,ac,ca⟩ := ha
    obtain ⟨d,wd,bd,db⟩ := hb
    exact ⟨_,.mul wd wc, by rw [mul_assoc, ← mul_assoc b, bd, one_mul,ac],
      by rw [mul_assoc, ← mul_assoc c,ca,one_mul,db]⟩

theorem Normal.conj (p : Normal d A) (wg : Word 1 G) (gh : G*H=1) (hg : H*G=1) :
    Normal d (G*A*H) := by
  induction p with
  | one => rw [mul_one,gh]; exact .one
  | conjugate i j a ne da X Y wx xy yx =>
    rw [← mul_assoc, ← mul_assoc, mul_assoc (G*X*_) Y H]
    exact .conjugate i j a ne da _ _ (.mul wg wx)
      (by rw [mul_assoc, ← mul_assoc X, xy,one_mul,gh])
      (by rw [mul_assoc, ← mul_assoc H,hg,one_mul,yx])
  | @mul x y _ _ hx hy =>
    have e : G*x*H*(G*y*H) = G*(x*y)*H := by
      simp only [mul_assoc]; rw [← mul_assoc H G, hg, one_mul]
    rw [← e]
    exact .mul hx hy

theorem Normal.root_mem {i j : ι} {a : R} (ne : i ≠ j) (da : d ∣ a) :
    Normal d (root i j a) := by
  simpa only [one_mul,mul_one] using
    Normal.conjugate i j a ne da 1 1 .one (one_mul _) (one_mul _)

theorem Normal.factor (x : Word 1 C) (y : C*D=1) (z : D*C=1)
    (p : Normal d (A*D)) (q : Normal d (B*H)) :
    Normal d (A*B*(H*D)) := by
  have h := p.mul (q.conj x y z)
  rwa [mul_assoc, ← mul_assoc D, ← mul_assoc D, z, one_mul, mul_assoc B, ← mul_assoc] at h

theorem root_map (f : R →+* S) (i j : ι) (a : R) :
    f.mapMatrix (root i j a) = root i j (f a) := by
  rw [root_entries,root_entries,map_add,map_one,RingHom.mapMatrix_apply, Matrix.map_single]

theorem Word.map (f : R →+* S) (h : Word 1 A) : Word 1 (f.mapMatrix A) := by
  induction h with
  | one => rw [map_one]; exact .one
  | atom i j a ne _ => rw [root_map]; exact .atom _ _ _ ne (one_dvd _)
  | mul _ _ ha hb => rw [map_mul]; exact .mul ha hb
theorem agree (f g : S →+* R) (congruent : ∀ a, d ∣ f a - g a)
    {X : Sq ι S} (p : Word 1 X) (Y : Sq ι R) (inv : g.mapMatrix X * Y = 1) :
    Normal d (f.mapMatrix X * Y) := by
  induction p generalizing Y with
  | one =>
    rw [map_one,one_mul] at inv
    rw [map_one,one_mul,inv]
    exact .one
  | atom i j a ne _ =>
    rw [root_map] at inv
    have inv' : Y = root i j (-(g a)) := by
      calc
        _ = root i j (-(g a)) * root i j (g a) * Y := by rw [root_mul _ _ ne]; simp
        _ = _ := by rw [mul_assoc,inv,mul_one]
    rw [inv',root_map,root_mul _ _ ne,← sub_eq_add_neg]
    exact Normal.root_mem ne (congruent _)
  | @mul x y px py hx hy =>
    obtain ⟨u,_,xu,ux⟩ := (px.map g).inverse
    obtain ⟨v,_,yv,vy⟩ := (py.map g).inverse
    rw [map_mul] at inv
    have inv' : Y = v * u := by
      calc
        _ = (v*u)*(g.mapMatrix x*g.mapMatrix y)*Y := by
          rw [mul_assoc v, ← mul_assoc u, ux, one_mul,vy,one_mul]
        _ = _ := by rw [mul_assoc,inv,mul_one]
    rw [inv',map_mul]
    exact Normal.factor (px.map g) xu ux (hx _ xu) (hy _ yv)

/-- Fibre product over reduction by the principal ideal (d). -/
def pairs (d : R) : Subring (R × R) where
  carrier := {x | d ∣ x.1 - x.2}
  zero_mem' := by change d ∣ (0:R) - 0; simp
  one_mem' := by change d ∣ (1:R) - 1; simp
  add_mem' := by
    intro x y hx hy
    change d ∣ x.1+y.1-(x.2+y.2)
    rw [show x.1+y.1-(x.2+y.2) = (x.1-x.2)+(y.1-y.2) by ring]
    exact dvd_add hx hy
  mul_mem' := by
    intro x y hx hy
    change d ∣ x.1*y.1-x.2*y.2
    rw [show x.1*y.1-x.2*y.2 = (x.1-x.2)*y.1+x.2*(y.1-y.2) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)
  neg_mem' := by
    intro x hx
    change d ∣ -x.1 - -x.2
    rw [show -x.1 - -x.2 = -(x.1-x.2) by ring]
    exact dvd_neg.mpr hx

def left (d : R) := (RingHom.fst R R).comp (pairs d).subtype
def right (d : R) := (RingHom.snd R R).comp (pairs d).subtype

def Congr (d : R) (A B : Sq ι R) : Prop := ∀ i j, d ∣ A i j - B i j

def paired (h : Congr d A B) : Sq ι (pairs d) :=
  Matrix.of fun i j => ⟨(A i j,B i j),h i j⟩

theorem paired_left (h : Congr d A B) : (left d).mapMatrix (paired h) = A := rfl
theorem paired_right (h : Congr d A B) : (right d).mapMatrix (paired h) = B := rfl

theorem pair_inverse {X Y : Sq ι (pairs d)}
    (l : (left d).mapMatrix X * (left d).mapMatrix Y = 1)
    (r : (right d).mapMatrix X * (right d).mapMatrix Y = 1) : X*Y = 1 := by
  rw [← map_mul, ← map_one (left d).mapMatrix] at l
  rw [← map_mul, ← map_one (right d).mapMatrix] at r
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  exact Prod.ext (congrArg (fun M => M i j) l) (congrArg (fun M => M i j) r)

theorem Congr.mul (x : Congr d A B) (y : Congr d C D) : Congr d (A*C) (B*D) := by
  let M := (paired x * paired y)
  have f : (left d).mapMatrix M = A*C :=
    (map_mul (left d).mapMatrix _ _).trans (by rw [paired_left,paired_left])
  have g : (right d).mapMatrix M = B*D :=
    (map_mul (right d).mapMatrix _ _).trans (by rw [paired_right,paired_right])
  intro i j
  rw [← f,← g]
  exact (M i j).property

theorem Congr.inv_one (a : Congr d G 1) (hg : H*G=1) : Congr d H 1 := by
  have h := Congr.mul (A:=H) (B:=H) (by intro i j; simp) a
  rw [hg,mul_one] at h
  intro i j
  rw [← neg_sub]
  exact dvd_neg.mpr (h i j)

theorem Word.conjugated (hs : Spare ι) (G H : Sq ι R) (gh : G*H=1) (hg : H*G=1)
    (p : Word 1 A) : Word 1 (G * A * H) := by
  induction p with
  | one => rw [mul_one,gh]; exact .one
  | atom i j a ne _ =>
    simpa only [one_mul] using conjugate_word hs G H gh hg i j ne (one_dvd (1:R)) (one_dvd a)
  | @mul x y _ _ hx hy =>
    have e : G*x*H*(G*y*H) = G*(x*y)*H := by
      simp only [mul_assoc]; rw [← mul_assoc H G, hg, one_mul]
    rw [← e]
    exact .mul hx hy

/-- Only invertibility and congruence are needed for the conjugator. -/
theorem central (hs : Spare ι) (gh : G*H=1) (hg : H*G=1)
    (cong : Congr d G 1) (w : Word 1 A) (inv : A*B=1) :
    Normal d (G*A*H*B) := by
  have h := cong.inv_one hg
  have xy : paired cong * paired h = 1 :=
    pair_inverse (by rw [paired_left,paired_left,gh]) (by rw [paired_right,paired_right,one_mul])
  have yx : paired h * paired cong = 1 :=
    pair_inverse (by rw [paired_left,paired_left,hg]) (by rw [paired_right,paired_right,one_mul])
  let diag : R →+* pairs d :=
    { toFun := fun x => ⟨(x,x),by change d ∣ x-x; simp⟩
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have m := (w.map diag).conjugated hs _ _ xy yx
  have l : (left d).mapMatrix (diag.mapMatrix A) = A := rfl
  have r : (right d).mapMatrix (diag.mapMatrix A) = A := rfl
  have step := agree (left d) (right d) (d := d) (fun x => x.property) m B
    (by rw [map_mul,map_mul,paired_right,paired_right,r,one_mul,mul_one,inv])
  rwa [map_mul,map_mul,paired_left,paired_left,l] at step

/-- Commutators at depth 2l have an ordinary factorization at depth l. -/
theorem delayed_commutator {n : ℕ} (hn : 3 ≤ n) (l : ℕ)
    {G H A B : Matrix (Fin n) (Fin n) (Polynomial ℤ)}
    (gh : G*H=1) (hg : H*G=1) (cong : Congr (Polynomial.X^(2*l)) G 1)
    (w : Word 1 A) (inv : A*B=1) : Word (Polynomial.X^l) (G*A*H*B) :=
  polynomial_delay hn l (central (spare_fin hn) gh hg cong w inv)

end IntegralCorrection

