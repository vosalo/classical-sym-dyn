import SFTDimension.SeriesElimination

/-!
Pair each diagonal entry with one reserved coordinate. Four row
additions normalize the chosen entry and transport its value to
the reserved coordinate. The determinant fixes the last value.
-/

namespace SFTDimension.SeriesDeterminant
open Lean.Grind Semiring SeriesInverse

variable {K : Type} [CommRing K] {d : Nat}

inductive Roots (P : (Nat → K) → Prop) : Nat → Mat K d → Mat K d → Prop where
  | stay (M) : Roots P 0 M M
  | idle (m M) : Roots P m M M
  | root (M : Mat K d) {i j : Fin d} (ne : i ≠ j) {x : Nat → K} (h : P x) :
    Roots P 1 M (addRow M i j x)
  | trans {M N D : Mat K d} {u v} :
    Roots P u M N → Roots P v N D → Roots P (u+v) M D

variable {P : (Nat → K) → Prop}

theorem Roots.det_eq {M D : Mat K d} {n : Nat} (s : Roots P n M D) :
    det D = det M := by
  induction s with
  | stay | idle => rfl
  | root _ ne _ => exact det_addRow _ _ _ _ ne
  | trans _ _ i j => exact j.trans i

private def axpy (x a b : Nat → K) : Nat → K := fun t => a t + mul x b t

/-- On each column these four shears send (a*l,v) to (l,a*v).
The second coordinate is unrestricted. -/
private theorem four_action {a x y z w : Nat → K}
    (hd : plus (mul x y) = a) (hz : mul z a = (fun t => -x t))
    (hw : w = (fun t => -mul y a t)) (l v : Nat → K) :
    let u := axpy x (mul a l) v
    let b := axpy y v u
    let c := axpy z u b
    c = l ∧ axpy w b c = mul a v := by
  have ha (u : Nat → K) : mul a u = fun t => u t + mul x (mul y u) t := by
    rw [←hd]
    unfold plus
    rw [left_add, unit_mul, assoc]
  have hb : axpy y v (axpy x (mul a l) v) =
      fun t => mul a v t + mul (mul y a) l t := by
    unfold axpy
    rw [right_add, ← assoc y x, comm y x, assoc x y, assoc y a, ha v]
    funext t
    grind
  have hc : axpy z (axpy x (mul a l) v) (axpy y v (axpy x (mul a l) v)) = l := by
    rw [hb,comm y a,assoc a y]
    unfold axpy
    rw [right_add, ← assoc z a, ← assoc z a, hz, left_neg, left_neg, ha l]
    funext t
    grind
  refine ⟨hc,?_⟩
  dsimp only
  rw [hc, hb]
  unfold axpy
  rw [hw, left_neg]
  funext t
  grind

private theorem read_hit (M : Mat K d) (i j b : Fin d) (x : Nat → K) :
    addRow M i j x i b = axpy x (M i b) (M j b) := by
  funext n
  exact if_pos rfl

private theorem read_miss (M : Mat K d) {i k : Fin d} (j b : Fin d)
    (x : Nat → K) (h : k ≠ i) : addRow M i j x k b = M k b := by
  funext n
  exact if_neg h

private theorem pair_step {M : Mat K d} {i j : Fin d} (ne : i ≠ j)
    (diag : ∀ k b, k ≠ b → M k b = fun _ => 0)
    {x y z w : Nat → K} (hd : plus (mul x y) = M i i)
    (px : P x) (py : P y) (pz : P z) (pw : P w)
    (hz : mul z (M i i) = (fun t => -x t)) (hw : w = (fun t => -mul y (M i i) t)) :
    ∃ D, Roots P 4 M D ∧ (∀ k b, k ≠ b → D k b = fun _ => 0) ∧
      D i i = unit K ∧ (∀ k, k ≠ i → k ≠ j → D k k = M k k) ∧
      D j j = mul (M i i) (M j j) := by
  let A := addRow M i j x
  let B := addRow A j i y
  let C := addRow B i j z
  let D := addRow C j i w
  have pair (b : Fin d) :
      D i b = (if i = b then unit K else fun _ => 0) ∧
      D j b = mul (M i i) (M j b) := by
    have old : mul (M i i) (if i = b then unit K else fun _ => 0) = M i b := by
      by_cases e : i = b
      · subst b; rw [if_pos rfl, mul_unit]
      rw [if_neg e, comm, zero_left, diag i b e]
    have h := four_action hd hz hw (if i = b then unit K else fun _ => 0) (M j b)
    rw [old] at h
    unfold D C B A
    simp only [read_hit, read_miss _ _ _ _ ne, read_miss _ _ _ _ (Ne.symm ne)]
    exact h
  have other (k b : Fin d) (p : k ≠ i) (q : k ≠ j) : D k b = M k b := by
    unfold D C B A
    rw [read_miss _ _ _ _ q, read_miss _ _ _ _ p, read_miss _ _ _ _ q, read_miss _ _ _ _ p]
  refine ⟨D, (((Roots.root M ne px).trans (.root A (Ne.symm ne) py)).trans
    (.root B ne pz)).trans (.root C (Ne.symm ne) pw), ?_, (pair i).1.trans (if_pos rfl),
    fun k p q => other k k p q, (pair j).2⟩
  intro k b h
  by_cases p : k = i
  · subst k; exact (pair b).1.trans (if_neg h)
  by_cases q : k = j
  · subst k; rw [(pair b).2, diag j b h, comm, zero_left]
  rw [other k b p q, diag k b h]

private theorem rowProduct_unit :
    rowProduct (fun _ : Fin d => unit K) = unit K := by
  induction d with
  | zero => rfl
  | succ d ih => rw [rowProduct, ih, unit_mul]

/-- Normalize all slots except j, leaving the determinant in that slot.
At each stage the next slot has its original value, so the hypotheses
on the root coefficients need only hold for the original entries. -/
theorem pair_except (M : Mat K d) (j : Fin d)
    (diag : ∀ i k, i ≠ k → M i k = fun _ => 0)
    (h : ∀ i, i ≠ j → ∃ x y z w, plus (mul x y) = M i i ∧ P x ∧ P y ∧ P z ∧ P w ∧
      mul z (M i i) = (fun t => -x t) ∧ w = (fun t => -mul y (M i i) t)) :
    ∃ D, Roots P (4*d) M D ∧ (∀ i k, i ≠ k → D i k = fun _ => 0) ∧
      (∀ i, i ≠ j → D i i = unit K) ∧ D j j = det M := by
  have fold (n : Nat) (hn : n ≤ d) :
      ∃ D, Roots P (4*n) M D ∧ (∀ k b, k ≠ b → D k b = fun _ => 0) ∧
        ∀ k, k ≠ j → D k k = if k.val < n then unit K else M k k := by
    induction n with
    | zero => exact ⟨M, .stay _, diag, fun _ _ => (if_neg (Nat.not_lt_zero _)).symm⟩
    | succ n ih =>
      obtain ⟨D,s,g,t⟩ := ih (by omega)
      let i : Fin d := ⟨n,hn⟩
      have hi : i.val = n := rfl
      rw [Nat.mul_succ]
      by_cases e : i = j
      · refine ⟨D, s.trans (.idle 4 D), g, ?_⟩
        intro k ne
        have nk : k.val ≠ n := fun a => ne ((Fin.ext (a.trans hi.symm)).trans e)
        simp only [t k ne, show (k.val < n+1) = (k.val < n) by apply propext; omega]
      obtain ⟨x,y,z,w,hd,px,py,pz,pw,hz,hw⟩ := h i e
      have eq : D i i = M i i := (t i e).trans (if_neg (by omega))
      rw [←eq] at hd hz hw
      obtain ⟨E,u,p,v,q,_⟩ := pair_step e g hd px py pz pw hz hw
      refine ⟨E, s.trans u, p, ?_⟩
      intro k ne
      by_cases ki : k = i
      · subst k; rw [v, if_pos (by omega)]
      have nk : k.val ≠ n := fun a => ki (Fin.ext (a.trans hi.symm))
      simp only [q k ki ne, t k ne, show (k.val < n+1) = (k.val < n) by apply propext; omega]
  obtain ⟨D,s,g,t⟩ := fold d (Nat.le_refl d)
  have f (i : Fin d) (ne : i ≠ j) : D i i = unit K := (t i ne).trans (if_pos i.isLt)
  refine ⟨D,s,g,f,?_⟩
  rw [← s.det_eq, det_diagonal_eq_product D g]
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    have e : (fun k => D (skip j k) (skip j k)) = fun _ => unit K :=
      funext (fun k => f _ (skip_ne j k))
    rw [← rowProduct_skip (fun i => D i i) j, e, rowProduct_unit, mul_unit]

theorem pair_down (M : Mat K d) (diag : ∀ i j, i ≠ j → M i j = fun _ => 0)
    (sl : det M = unit K)
    (h : ∀ i, ∃ x y z w, plus (mul x y) = M i i ∧ P x ∧ P y ∧ P z ∧ P w ∧
      mul z (M i i) = (fun t => -x t) ∧ w = (fun t => -mul y (M i i) t)) :
    Roots P (4*d) M (fun i j => if i = j then unit K else fun _ => 0) := by
  cases d with
  | zero =>
    have e : (fun i j : Fin 0 => if i = j then unit K else fun _ => 0) = M :=
      funext (fun i => Fin.elim0 i)
    rw [e]
    exact .stay _
  | succ d =>
    obtain ⟨D,s,g,t,v⟩ := pair_except (P:=P) M (Fin.last d) diag (fun i _ => h i)
    have e : D = (fun i j => if i = j then unit K else fun _ => 0) := by
      funext i j
      by_cases ij : i = j
      · subst j
        rw [if_pos rfl]
        by_cases k : i = Fin.last d
        · subst i; exact v.trans sl
        exact t i k
      exact (g i j ij).trans (if_neg ij).symm
    rw [←e]
    exact s

end SFTDimension.SeriesDeterminant
