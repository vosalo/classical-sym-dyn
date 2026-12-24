import SFTDimension.LayerLocal

namespace SFTDimension.LayerSymbol.Poly
open Laws
variable {J : Type} [DecidableEq J] {n : Nat}
variable {i j k l : J}

/-- Three chosen positions inside a free module of arbitrary rank. -/
structure Triple (J : Type) where
  a : J
  b : J
  c : J
  ab : a ≠ b
  bc : b ≠ c
  ac : a ≠ c

def Triple.idx (t : Triple J) (v : I) := if v=0 then t.a else if v=1 then t.b else t.c

omit [DecidableEq J] in
theorem Triple.sep (t : Triple J) {p q : I} (h : p ≠ q) : t.idx p ≠ t.idx q := by
  have := t.ab
  have := t.bc
  have := t.ac
  simp only [idx]
  grind

def roots (t : Triple J) (n : Nat) : Roots (Q J n false) (n+1) where
  x u v p := pr n false (E (t.idx u) (t.idx v) p)
  high _ _ _ _ h := (pe (y:=1)).mpr (.high _ _ _ h)
  chain _ _ _ p q ij jk ik := chain (t.sep ij) (t.sep jk) (t.sep ik) p q
  row _ _ _ p q ij _ ik := commute (t.sep ij) (t.sep ik) (t.sep ik) (t.sep ij.symm) p q
  col _ _ _ p q ij jk _ := commute (t.sep ij) (t.sep jk.symm) (t.sep ij) (t.sep jk) p q

def c (n : Nat) (i j : J) := bracket (pr n false (E i j n)) (pr n false (E j i 1))

theorem sameRow (ij : i ≠ j) (ik : i ≠ k) : c n i j = c n i k := by
  by_cases jk : j=k
  · rw [jk]
  exact (roots ⟨i,j,k,ij,jk,ik⟩ n).sameRow (i:=0) (j:=1) (k:=2)
    (p:=n) (q:=1) (by decide) (by decide) (by decide) (Nat.le_refl _)

theorem sameCol (ij : i ≠ j) (kj : k ≠ j) : c n i j = c n k j := by
  by_cases ik : i=k
  · rw [ik]
  exact (roots ⟨i,j,k,ij,kj.symm,ik⟩ n).sameCol (i:=0) (j:=1) (k:=2)
    (p:=n) (q:=1) (by decide) (by decide) (by decide) (Nat.le_refl _)

theorem sameC (hw : Width J) (ij : i ≠ j) (kl : k ≠ l) : c n i j = c n k l := by
  by_cases il : i=l
  · subst l
    obtain ⟨u,iu,ku⟩ := hw i k kl.symm
    exact (sameRow ij iu).trans ((sameCol iu ku).trans (sameRow ku kl))
  exact (sameRow ij il).trans (sameCol il kl)

theorem ccentral (hw : Width J) (ij : i ≠ j) (x : W J) :
    c n i j * pr n false x = pr n false x * c n i j := by
  have base (u v : J) (p : Nat) :
      c n i j * pr n false (E u v p) = pr n false (E u v p) * c n i j := by
    by_cases h : u=v
    · subst v; rw [eq_index,one_mul,mul_one]
    obtain ⟨w,uw,vw⟩ := hw u v h
    rw [sameC hw ij h]
    exact (roots ⟨u,v,w,h,vw,uw⟩ n).central (i:=0) (j:=1) (u:=0) (v:=1) (p:=n) (q:=1)
      (by decide) (by decide) (Nat.le_refl _) p
  induction x with
  | one => change _ * 1 = 1 * _; rw [one_mul,mul_one]
  | e u v p s =>
    cases s
    · exact base u v p
    · exact (passInv (base u v p).symm).symm
  | mul _ _ ih ik => exact (passBoth ih.symm ik.symm).symm

theorem swap_cost (hw : Width J) (ij : i ≠ j) (k l u v : J) {p : Nat} (hp : 0 < p) :
    ∃ a : Nat, pr n false (E k l n * E u v p) =
      power (c n i j) a * pr n false (E u v p * E k l n) := by
  suffices hh : pr n false (E k l n) * pr n false (E u v p) =
      pr n false (E u v p) * pr n false (E k l n) ∨
      pr n false (E k l n) * pr n false (E u v p) =
      c n i j * (pr n false (E u v p) * pr n false (E k l n)) by
    cases hh with
    | inl t => exact ⟨0,by rw [power,one_mul]; exact t⟩
    | inr t => exact ⟨1,by rw [power,power,one_mul]; exact t⟩
  by_cases kl : k=l
  · subst l; left; rw [eq_index,one_mul,mul_one]
  by_cases uv : u=v
  · subst v; left; rw [eq_index,one_mul,mul_one]
  by_cases lu : l=u
  · subst u
    by_cases kv : k=v
    · subst v
      obtain ⟨w,kw,lw⟩ := hw k l kl
      rw [exchange]
      by_cases e : p=1
      · subst p
        right
        rw [sameC hw ij kl]; rfl
      have z : bracket (pr n false (E k l n)) (pr n false (E l k p)) = 1 :=
        (roots ⟨k,l,w,kl,lw,kw⟩ n).below (i:=0) (j:=1) (p:=n) (q:=p) (by decide) (by omega)
      left; rw [z,one_mul]
    left
    rw [chain kl uv kv,pe.mpr (Rel.high k v (n+p) (by omega)),pone,one_mul]
  by_cases kv : k=v
  · subst v
    left
    symm
    rw [chain uv kl (Ne.symm lu),pe.mpr (Rel.high u l (p+n) (by omega)),pone,one_mul]
  exact .inl (commute kl uv kv lu n p)


theorem spares (t : Triple J) : Width J := by
  intro u v _
  have := t.ab
  have := t.bc
  have := t.ac
  by_cases h : u ≠ t.a ∧ v ≠ t.a
  · exact ⟨_,h⟩
  by_cases d : u ≠ t.b ∧ v ≠ t.b
  · exact ⟨_,d⟩
  exact ⟨t.c,by grind,by grind⟩

theorem collect_swaps (t : Triple J) {x y : W J} (h : Rel n true x y) :
    ∃ a : Nat, pr n false x = power (roots t n).generator a * pr n false y := by
  let R := roots t n
  have m : ∀ a z, power R.generator a * pr n false z = pr n false z * power R.generator a := by
    intro a z
    induction a with
    | zero => rw [power,one_mul,mul_one]
    | succ a i => rw [power]; exact passBoth i (ccentral (spares t) t.ab _)
  have f : ∀ u v, Rel n false u v → ∃ a : Nat, pr n false u = power R.generator a * pr n false v :=
    fun u v e => ⟨0,by rw [power,one_mul,pe]; exact e⟩
  induction h with
  | exactEq e => exact f _ _ (.exactEq e)
  | high i j p e => exact f _ _ (.high _ _ _ e)
  | swap k l u v _ _ hp => exact swap_cost (spares t) t.ab k l u v hp
  | sym _ i =>
    obtain ⟨a,ha⟩ := i
    let r := a%(n+1)
    have le : r ≤ n+1 := Nat.le_of_lt (Nat.mod_lt _ (by omega))
    exact ⟨n+1-r,by rw [ha,power_mod R.order_bound a,←assoc,←power_add,
      Nat.sub_add_cancel le,R.order_bound,one_mul]⟩
  | join _ _ i j =>
    obtain ⟨a,ha⟩ := i
    obtain ⟨u,hu⟩ := j
    exact ⟨a+u,by rw [ha,hu,power_add,assoc]⟩
  | mul _ _ i j =>
    obtain ⟨a,ha⟩ := i
    obtain ⟨u,hu⟩ := j
    refine ⟨a+u,?_⟩
    rw [pmul,pmul,ha,hu,power_add,assoc,assoc,←pass (m u _)]

/-- Concrete cyclic kernel at precision n+1. The input equality is
modulo individual letters of degree at least n. All other relations
in that input are exact matrix identities. To lift to precision n+1,
one must also know vanishing of the degree n matrix coefficient.
No extra relation or cyclic-generation hypothesis is used. -/
theorem cyclic (t : Triple J) (hn : 0 < n) {x y : W J}
    (h : Rel (n-1) false x y)
    (last : ∀ i j, x.act (y⁻¹.act (unit j)) i n = unit j i n) :
    ∃ a : Nat, a < n+1 ∧ pr n false x * (pr n false y)⁻¹ =
      power (roots t n).generator a := by
  obtain ⟨a,e⟩ := collect_swaps t (lift_swap t.a hn (spares t) h last)
  refine ⟨_, Nat.mod_lt a (Nat.succ_pos n),?_⟩
  rw [e,assoc,right_inv,mul_one,power_mod (roots t n).order_bound a]

/-- At each lift the bound on the order gives an actual cut choice. -/
theorem cut (t : Triple J) (hn : 0 < n) {x y : W J}
    (h : Rel (n-1) false x y)
    (last : ∀ i j, y⁻¹.act (x.act (unit j)) i n = unit j i n) :
    ∃ r : Nat, r < n+1 ∧
      let M := (roots t n).updated (n+1-r) r (pr n false x) (pr n false y)
      M.2⁻¹ * M.1 = 1 := by
  apply (roots t n).kill (Nat.succ_pos n)
  have e : Rel (n-1) false (y⁻¹*x) 1 :=
    .join (.mul (.r y⁻¹) h) (.exactEq (rev_act y))
  obtain ⟨a,_,he⟩ := cyclic t hn e (by intro i j; exact last i j)
  rw [pone,←inv_unique (mul_one (1:Q J n false)),mul_one] at he
  exact ⟨a,he⟩

end SFTDimension.LayerSymbol.Poly

namespace SFTDimension.LayerSymbol.Poly
open Laws
variable {J : Type} [DecidableEq J] {n : Nat}

/-- A concrete polynomial word carrying just the last obstruction.
The symbol uses the two selected positions. -/
def symbol (t : Triple J) (n : Nat) :=
  E t.a t.b n * E t.b t.a 1 * (E t.a t.b n)⁻¹ * (E t.b t.a 1)⁻¹

theorem symbol_exact (t : Triple J) :
    pr n false (symbol t n) = (roots t n).generator := rfl

theorem symbol_drop (t : Triple J) (h : 0 < n) :
    Rel (n-1) false (symbol t n) 1 := by
  apply pe.mp
  simp only [symbol,pmul,pinv,pe.mpr (Rel.high t.a t.b n (show n-1<n by omega)),pone,
    one_mul,←inv_unique (mul_one (1:Q J (n-1) false)),mul_one,right_inv]

theorem symbol_agree (t : Triple J) (v : V J) :
    Same n ((symbol t n).act v) v := by
  have e : pr n true (symbol t n) = 1 := by
    simp only [symbol,pmul,pinv]
    rw [swap _ _ _ _ (by decide : 0 < 1),assoc _ _ (pr n true (E t.a t.b n))⁻¹,
      right_inv,mul_one,right_inv]
  exact agree ((pe (y:=1)).mp e) v

/-- Entirely in terms of finite words and the relation deleting high
monomials. The residue comes with both an order bound and a lower-level
triviality witness. -/
theorem lift_word (t : Triple J) (hn : 0 < n) {x y : W J}
    (h : Rel (n-1) false x y)
    (last : ∀ i j, x.act (y⁻¹.act (unit j)) i n = unit j i n) :
    ∃ a : Nat, a < n+1 ∧ Rel n false x (power (symbol t n) a * y) ∧
      Rel (n-1) false (power (symbol t n) a) 1 ∧
      (∀ v, Same n ((power (symbol t n) a).act v) v) := by
  obtain ⟨a,ha,e⟩ := cyclic t hn h last
  have r : pr n false (power (symbol t n) a) = power (roots t n).generator a := by
    clear ha e
    induction a with
    | zero => rfl
    | succ k i => rw [power,pmul,i,symbol_exact,power]
  refine ⟨a,ha,pe.mp ?_,?_,?_⟩
  · rw [pmul,r,←e,assoc,left_inv,mul_one]
  · clear ha e r
    induction a with
    | zero => exact .r _
    | succ _ i => exact .join (.mul i (symbol_drop t hn)) (.exactEq fun _ => rfl)
  · clear ha e r
    induction a with
    | zero => exact fun _ _ _ _ => rfl
    | succ a i =>
      intro v u d hd
      rw [power,act_mul,i _ _ _ hd,symbol_agree t v u d hd]

end SFTDimension.LayerSymbol.Poly

namespace SFTDimension.LayerSymbol.Poly
open Laws
variable {J : Type} [DecidableEq J] {n : Nat}

/-- Specialization of a polynomial elementary word at t = 0. -/
def constant : W J → W J
  | .one => 1
  | .e i j p s => if p=0 then .e i j p s else 1
  | .mul x y => constant x * constant y

theorem drop_const (x : W J) : Rel 0 false x (constant x) := by
  induction x with
  | one => exact .r _
  | mul _ _ i j => exact .mul i j
  | e i j p b =>
    simp only [constant]
    split
    · exact .r _
    · have h := Rel.high (extra:=false) i j p (show 0<p by omega)
      cases b
      · exact h
      · exact h.neg

theorem specialize (x : W J) (v : V J) (i : J) (d : Nat) :
    (constant x).act v i d = x.act (fun u _ => v u d) i 0 := by
  induction x generalizing v i d with
  | one => rfl
  | e i j p b =>
    by_cases h : p=0
    · subst p; simp [constant,W.act]
    simp [constant,W.act,h]
  | mul a b e f =>
    rw [constant,act_mul,e]
    exact same_act a (u:= fun u _ => (constant b).act v u d)
      (v:= b.act (fun u _ => v u d)) (n:=0)
      (fun u t ht => by rw [Nat.eq_zero_of_le_zero ht];exact f v u d) i 0 (Nat.le_refl _)

/-- The base of the cyclic filtration. -/
theorem initial {x y : W J} (h : ∀ v i, x.act v i 0 = y.act v i 0) : Rel 0 false x y := by
  refine (drop_const x).join (.join (.exactEq ?_) (drop_const y).sym)
  intro v
  funext i d
  rw [specialize,specialize,h]

/-- At each higher degree, agreement of matrices and triviality of
the previous word class allow an elementary correction in two slots. -/
theorem correct_last (t : Triple J) (hn : 0 < n) {x y : W J}
    (h : Rel (n-1) false x y)
    (last : ∀ v i, x.act v i n = y.act v i n) :
    ∃ r : Nat, r < n+1 ∧ Rel n false (power (symbol t n) r * x) y ∧
      Rel (n-1) false (power (symbol t n) r) 1 ∧
      (∀ v, Same n ((power (symbol t n) r).act v) v) := by
  obtain ⟨r,lt,e,low,a⟩ := lift_word t hn h.sym
    (by intro i j; rw [← last,act_rev])
  exact ⟨r,lt,e.sym,low,a⟩

end SFTDimension.LayerSymbol.Poly
