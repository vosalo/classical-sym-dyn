import SFTDimension.LayerWords

namespace SFTDimension.LayerSymbol.Poly
open Kernel Laws
variable {J : Type} [DecidableEq J] {n : Nat} {b : Bool}

def Y (i j : J) (n : Nat) := E i j 0 * E j i n * (E i j 0)⁻¹
def F (o : J) (n : Nat) : Family (Q J n true) J where
  y i j := pr n true (E i j n)
  t i j := pr n true (E i j 0)
  Y i j := pr n true (Y i j n)
  coeff := cf
  o := o

theorem Enear (i j : J) : Near (pr n b (E i j n)) := by
  refine near (fun v a d h => ?_)
  simp [E,W.act,show ¬ n ≤ d by omega]

theorem yact {i j : J} (ij : i ≠ j) (n : Nat) (v : V J) (a : J) (d : Nat) :
    (Y i j n).act v a d = v a d +
    if (a=i ∨ a=j) ∧ n ≤ d then v i (d-n) - v j (d-n) else 0 := by
  simp only [Y,act_mul,epos ij,epos ij.symm] 

  simp only [eneg ij,Nat.zero_le,Nat.sub_zero]
  grind

theorem near_span {o : J} {x : Q J n true} (h : (F o n).S x) : Near x := by
  induction h with
  | one => exact near_one
  | gen s =>
    obtain ⟨⟨i,j⟩,e⟩ := s
    simp only [Family.basis]
    split
    · have io : i ≠ o := by dsimp [F] at e; grind
      apply near (x:=Y i o n)
      intro v a d hd
      simp [yact io,show ¬ n ≤ d by omega]
    · exact Enear _ _
  | mul _ _ i j => exact i.mul j
  | inv _ i => exact i.inv

theorem action_cf {i j : J} (ij : i ≠ j) {x : Q J n b} :
    cf (conj (pr n b (E i j 0)) x) = adj i j (cf x) := by
  induction x using Quotient.ind with | _ x =>
    funext a k
    change (E i j 0).act (x.act ((E i j 0)⁻¹.act (unit k))) a n - unit k a n =
      adj i j (fun u v => x.act (unit v) u n - unit v u n) a k
    rw [epos ij]
    by_cases kj : k=j
    · subst k
      have t : (E i j 0)⁻¹.act (unit j) = fun u d => unit j u d - unit i u d := by
        funext u d
        rw [eneg ij]; simp [unit]; grind
      rw [t,act_sub]
      simp only [Nat.zero_le,Nat.sub_zero,adj,unit]
      grind
    · have t : (E i j 0)⁻¹.act (unit k) = unit k := by
        funext u d
        rw [eneg ij]; simp [unit,Ne.symm kj]
      rw [t]
      simp only [Nat.zero_le,Nat.sub_zero,adj,unit]
      grind

theorem flip {i j : J} (ij : i ≠ j) : pr n b (Y j i n) = (pr n b (Y i j n))⁻¹ := by
  apply inv_unique
  apply (pe (x:=Y j i n * Y i j n) (y:=1)).mpr
  apply Rel.exactEq
  intro v
  funext a d
  simp only [act_mul,act_one,yact ij,yact ij.symm]
  grind

theorem tri {i j k : J} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (n : Nat) :
    (Y i j n * (E k i n * (E k j n)⁻¹) * (Y j k n * (E i j n * (E i k n)⁻¹))).act =
      (Y i k n * (E j i n * (E j k n)⁻¹)).act := by
  have lift {u v w : J} (uv : u ≠ v) (vw : v ≠ w) (uw : u ≠ w)
      (z : V J) (a : J) (d : Nat) :
      (Y u v n * (E w u n * (E w v n)⁻¹)).act z a d =
        z a d + if (a=u ∨ a=v ∨ a=w) ∧ n ≤ d then z u (d-n) - z v (d-n) else 0 := by
    simp only [act_mul,yact uv,epos uw.symm,eneg vw.symm]
    grind
  funext v a d
  rw [act_mul,lift ij jk ik,lift jk ik.symm ij.symm,lift jk ik.symm ij.symm,
     lift jk ik.symm ij.symm,lift ik jk.symm ij]
  grind

theorem commute {i j k l : J} (ij : i ≠ j) (kl : k ≠ l)
    (il : i ≠ l) (jk : j ≠ k) (p q : Nat) :
    pr n b (E i j p) * pr n b (E k l q) = pr n b (E k l q) * pr n b (E i j p) := by
  rw [←pmul,←pmul,pe]
  apply Rel.exactEq; intro v; funext a d
  simp only [act_mul,epos ij,epos kl]
  grind

theorem chain {i j k : J} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (p q : Nat) :
    pr n b (E i j p) * pr n b (E j k q) =
      pr n b (E i k (p+q)) * (pr n b (E j k q) * pr n b (E i j p)) := by
  simp only [←pmul,pe]
  apply Rel.exactEq; intro v; funext a d
  simp only [act_mul,epos ij,epos jk,epos ik]
  rw [Nat.sub_sub]
  grind

theorem root_closed (o : J) {i j : J} (ij : i ≠ j) :
    (F o n).E (pr n true (E i j n)) :=
  Span.gen (b:=(F o n).root) ⟨(i,j),ij⟩

theorem move {i j k l : J} (ij : i ≠ j) (kl : k ≠ l) (r : (i,j) ≠ (l,k)) (o : J) :
    (F o n).E (conj (pr n true (E i j 0)) (pr n true (E k l n))) := by
  by_cases a : j=k
  · subst k
    have e : i ≠ l := by grind
    rw [conj,chain ij kl e,Nat.zero_add,assoc,assoc,right_inv,mul_one]
    exact .mul (root_closed o e) (root_closed o kl)
  by_cases u : i=l
  · subst l
    have t := chain (n:=n) (b:=true) kl ij (Ne.symm a) n 0
    rw [Nat.add_zero] at t
    have e := congrArg (fun z => (pr n true (E k j n))⁻¹ * z * (pr n true (E i j 0))⁻¹) t
    simp only [←assoc,left_inv,one_mul] at e
    rw [assoc _ (pr n true (E i j 0)),right_inv,mul_one] at e
    rw [conj,← e]; exact .mul (.inv (root_closed o (Ne.symm a))) (root_closed o kl)
  rw [conj_pass (commute ij kl u a _ _)]
  exact root_closed o kl


def sign (x : W J) (s : Bool) : W J := if s then x⁻¹ else x

theorem signed {i j : J} (ij : i ≠ j) (p : Nat) (s : Bool) (v : V J) (a : J) (d : Nat) :
    (sign (E i j p) s).act v a d = v a d +
    if a=i ∧ p ≤ d then (if s then -v j (d-p) else v j (d-p)) else 0 := by
  cases s <;> simp [sign,epos ij,eneg ij] <;> grind

omit [DecidableEq J] in
theorem sign_inv (x : W J) (s : Bool) :
    (sign x s)⁻¹ = sign x (!s) := by cases s <;> simp [sign,rev_rev]

theorem signed_root (o : J) {i j : J} (ij : i ≠ j) (s : Bool) :
    (F o n).E (pr n true (sign (E i j n) s)) := by
  cases s
  · exact root_closed o ij
  · exact .inv (root_closed o ij)

theorem shiftY (o : J) {i j k l : J} (ij : i ≠ j) (kl : k ≠ l)
    (d : (i,j) ≠ (k,l)) (r : (i,j) ≠ (l,k)) (s : Bool) :
    ∃ w, (F o n).E w ∧ conj (pr n true (sign (E i j 0) s)) (pr n true (Y k l n)) =
      pr n true (Y k l n) * w := by
  by_cases a : j=k ∨ j=l
  · have ik : i ≠ k := by grind
    have il : i ≠ l := by grind
    let t := s
    refine ⟨_, .mul (signed_root o ik t) (signed_root o il (!t)),?_⟩
    simp only [conj,←pinv,←pmul,pe,sign_inv]
    apply Rel.exactEq; intro v; funext u p
    simp only [act_mul,signed ij,signed ik,signed il,yact kl,Nat.zero_le,Nat.sub_zero,t]
    cases s <;> simp <;> grind
  have jk : j ≠ k := by grind
  have jl : j ≠ l := by grind
  by_cases c : i=k ∨ i=l
  · let t := if i=k then !s else s
    refine ⟨_, .mul (signed_root o jk.symm t) (signed_root o jl.symm t),?_⟩
    simp only [conj,←pinv,←pmul,pe,sign_inv]
    apply Rel.exactEq; intro v; funext u p
    simp only [act_mul,signed ij,signed jk.symm,signed jl.symm,yact kl,Nat.zero_le,Nat.sub_zero,t]
    cases s <;> simp <;> grind
  refine ⟨1,.one,?_⟩
  rw [mul_one]
  simp only [conj,←pinv,←pmul,pe,sign_inv]
  apply Rel.exactEq; intro v; funext u p
  simp only [act_mul,signed ij,yact kl,Nat.zero_le,Nat.sub_zero]
  cases s <;> simp <;> grind

theorem swap (i j k l : J) {p : Nat} (hp : 0 < p) :
    pr n true (E i j n) * pr n true (E k l p) = pr n true (E k l p) * pr n true (E i j n) :=
  (pe (x:=E i j n * E k l p) (y:=E k l p * E i j n)).mpr (.swap _ _ _ _ _ rfl hp)

theorem withY {i j k l : J} (ij : i ≠ j) (kl : k ≠ l) (d : (i,j) ≠ (l,k))
    {p : Nat} (hp : 0 < p) :
    pr n true (E i j p) * pr n true (Y k l n) = pr n true (Y k l n) * pr n true (E i j p) := by
  let T := pr n true (E k l 0)
  let A := pr n true (E i j p)
  let B := pr n true (E l k n)
  suffices h : conj T⁻¹ A * B = B * conj T⁻¹ A by
    have t := congrArg (conj T) h
    have m : conj T (conj T⁻¹ A) = A := by simpa only [inv_inv] using undo T⁻¹ A
    rw [conj_mul,conj_mul,m] at t
    exact t
  change T⁻¹ * A * T⁻¹⁻¹ * B = B * (T⁻¹ * A * T⁻¹⁻¹)
  rw [inv_inv]
  have ba : A*B=B*A := (swap l k _ _ hp).symm
  by_cases h : j=k
  · subst k
    have il : i ≠ l := by grind
    have t : A * T = pr n true (E i l p) * (T*A) := chain ij kl il p 0
    rw [assoc T⁻¹ A T,t,pass (passInv (commute kl il kl il.symm 0 p)),←assoc T⁻¹,left_inv,one_mul]
    exact passBoth (swap _ _ _ _ hp).symm ba
  by_cases z : i=l
  · subst l
    have t : T*A=pr n true (E k j p) * (A*T) := by
      simpa only [Nat.zero_add] using chain (n:=n) (b:=true) kl ij (Ne.symm h) 0 p
    have u := inverse_chain t (commute kl (Ne.symm h) (Ne.symm h) kl.symm 0 p)
    rw [u,assoc _ _ T,assoc A T⁻¹ T,left_inv,mul_one]
    exact passBoth (passInv (swap _ _ _ _ hp).symm) ba
  have t : T*A=A*T := commute kl ij (Ne.symm h) (Ne.symm z) _ _
  rw [passInv t,assoc A T⁻¹ T,left_inv,mul_one]
  exact ba


theorem withY' {i j k l : J} (ij : i ≠ j) (kl : k ≠ l)
    {p : Nat} (hp : 0 < p) :
    pr n true (E i j p) * pr n true (Y k l n) = pr n true (Y k l n) * pr n true (E i j p) := by
  by_cases e : (i,j) = (l,k)
  · rw [flip kl.symm]
    exact (passInv (withY ij kl.symm (by grind) hp).symm).symm
  exact withY ij kl e hp

def Width (J : Type) := ∀ i j : J, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k

theorem rels (o : J) (hn : 0 < n) (hw : Width J) : (F o n).Relations where
  spare := hw
  flip _ _ ij := flip ij
  tri i j k ij jk ik := by
    simp only [F,←pinv,←pmul,pe]
    exact .exactEq (congrFun (tri ij jk ik n))
  yy i j k l _ _ := swap i j k l hn
  yY _ _ _ _ ij kl := withY' ij kl hn
  mark _ _ _ := rfl
  moveY _ _ _ _ ij kl d r _ h := by
    rcases h with rfl|rfl
    · exact shiftY o ij kl d r false
    · exact shiftY o ij kl d r true
  move _ _ _ _ ij kl r := move ij kl r o
  value_y i j ij := by
    funext a k
    change (E i j n).act (unit k) a n - unit k a n = _
    rw [epos ij]
    simp [unit,off]; grind
  value_Y i j ij := by
    funext a k
    change (Y i j n).act (unit k) a n - unit k a n = _
    rw [yact ij]
    simp [unit,diag,off]; grind
  add _ _ h g := funext fun _ => funext (add_cf hn (near_span h) (near_span g) _)
  action _ _ ij _ _ := action_cf ij

theorem eq_index (i : J) (p : Nat) : pr n b (E i i p) = 1 := by
  rw [← pone,pe]
  apply Rel.exactEq; intro v; funext a d; simp [W.act,E]

theorem admiss (o : J) (x : W J) : Admissible (F o n) (pr n true x) := by
  induction x with
  | one => exact .one
  | mul _ _ i j => exact .mul i j
  | e i j p s =>
    suffices h : Admissible (F o n) (pr n true (E i j p)) by
      cases s
      · exact h
      · exact .inv h
    by_cases ij : i=j
    · subst j; rw [eq_index]; exact .one
    by_cases z : p=0
    · subst p; exact .const _ _ ij
    apply Admissible.commute
    rintro ⟨⟨k,l⟩,e⟩
    simp only [Family.basis]
    split
    · exact withY' ij (show k ≠ o by dsimp [F] at e; grind) (by omega)
    · exact (swap k l i j (by omega)).symm

theorem lastD (o : J) (hn : 0 < n) {x y : W J} (h : Rel (n-1) false x y) :
    Last (F o n) (pr n true x * (pr n true y)⁻¹) := by
  induction h with
  | exactEq e =>
    rw [pe.mpr (Rel.exactEq e),right_inv]
    exact .one
  | high i j p hp =>
    rw [pone,←inv_unique (mul_one (1:Q J n true)),mul_one]
    by_cases d : i=j
    · subst j; rw [eq_index]; exact .one
    by_cases z : n<p
    · rw [pe.mpr (Rel.high i j p z)]
      exact .one
    rw [show p=n by omega]
    exact .gen _ _ d
  | swap _ _ _ _ _ h => contradiction
  | sym _ ih =>
    have u {x y : Q J n true} : (x*y⁻¹)⁻¹=y*x⁻¹ := by
      symm; apply inv_unique; rw [assoc,← assoc x⁻¹,left_inv,one_mul,right_inv]
    rw [←u]; exact ih.inv
  | join _ _ i j =>
    have d := i.mul j
    rwa [assoc,← assoc _⁻¹,left_inv,one_mul] at d
  | @mul a c x y _ _ i j =>
    have m := Last.mul (Last.conjBy j (admiss o a)) i
    have d {x y : Q J n true} : (x*y)⁻¹=y⁻¹*x⁻¹ := by
      symm; apply inv_unique; rw [assoc,←assoc x⁻¹ x,left_inv,one_mul,left_inv]
    simp only [pmul,d,assoc]
    simpa only [conj,assoc,←assoc (pr n true a)⁻¹ (pr n true a),left_inv,one_mul] using m

/-- One step of precision improvement. Exact word equality modulo
the lower cutoff, together with equality of the last matrix entry,
lets one pass to the higher cutoff modulo the swaps. -/
theorem lift_swap (o : J) (hn : 0 < n) (hw : Width J) {x y : W J}
    (h : Rel (n-1) false x y)
    (last : ∀ i j, x.act (y⁻¹.act (unit j)) i n = unit j i n) : Rel n true x y := by
  have t := kernel (rels o hn hw) (lastD o hn h) (fun i j => Int.sub_eq_zero.mpr (last i j))
  apply pe.mp
  apply cancel (c:=(pr n true y)⁻¹)
  rw [t,right_inv]

end SFTDimension.LayerSymbol.Poly
