import SFTDimension.TranspositionGraph
import SFTDimension.SGComposition

/-!
For a commuting involution, count each exchanged pair at its smaller
label. A fixed label contributes a moved point exactly when its phase is
nonzero. These counts determine the sign and the number of moved labels.
-/
namespace SFTDimension.ExchangeCount
open Periodic

variable {m n : Nat}

/-- Count each pair of exchanged orbits once. -/
def exchanged (p : Perm (Points m n)) (h : 0 < n) :=
  ((List.finRange m).filter (fun i => decide (i < (p.act (atZero h i)).1))).length

/-- Count orbits whose label is fixed but whose phase is moved. -/
def halves (p : Perm (Points m n)) (h : 0 < n) :=
  ((List.finRange m).filter (fun i => decide
    ((p.act (atZero h i)).1 = i ∧ (p.act (atZero h i)).2.val ≠ 0))).length

/-! ### Counting in the list of labels -/

private theorem nodup : (List.finRange m).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

private theorem hit (i : Fin m) : (List.finRange m).countP (fun j => decide (j = i)) = 1 := by
  have eq : (List.finRange m).countP (fun j => decide (j = i)) =
      (List.finRange m).count i := by
    rw [List.count_eq_countP]
    apply List.countP_congr
    simp
  rw [eq,nodup.count,if_pos (List.mem_finRange _)]

private theorem split_count (l : List (Fin m)) (p q r : Fin m → Bool)
    (part : ∀ i, (if p i then 1 else 0) =
      (if q i then 1 else 0) + (if r i then 1 else 0)) :
    l.countP p = l.countP q + l.countP r := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons,part,ih]
    omega

private theorem reindex (σ : Perm (Fin m)) :
    ((List.finRange m).map σ.act).Perm (List.finRange m) := by
  apply List.perm_iff_count.mpr
  intro i
  have e : ((List.finRange m).map σ.act).count i = (List.finRange m).count (σ.undo i) := by
    rw [List.count_eq_countP,List.countP_map,List.count_eq_countP]
    apply List.countP_congr
    intro j _
    simp only [Function.comp_apply,beq_iff_eq]
    constructor
    · intro h
      rw [← h,σ.left]
    · intro h
      rw [h,σ.right]
  rw [e,nodup.count,nodup.count,if_pos (List.mem_finRange _),if_pos (List.mem_finRange _)]

/-! ### Every single transposition has odd sign -/

private def flipPair (a b i : Fin m) := if i = a then b else if i = b then a else i

private theorem twice (a b i : Fin m) : flipPair a b (flipPair a b i) = i := by
  unfold flipPair
  (repeat' split) <;> omega

private def swap (a b : Fin m) : Perm (Fin m) :=
  ⟨flipPair a b,flipPair a b,twice a b,twice a b⟩

private theorem transport (σ : Perm (Fin m)) (a b : Fin m) :
    oddSign (swap (σ.act a) (σ.act b)).act = oddSign (swap a b).act := by
  have ie (x y : Fin m) : σ.act x = σ.act y ↔ x = y := by
    constructor
    · intro h
      rw [← σ.left x,← σ.left y,h]
    · exact congrArg _
  have e : (fun i => (swap (σ.act a) (σ.act b)).act (σ.act i)) =
      (fun i => σ.act ((swap a b).act i)) := by
    funext i
    simp only [swap,flipPair,ie]
    split <;> first | rfl | split <;> rfl
  have he := congrArg oddSign e
  rw [oddSign_comp,oddSign_comp] at he
  cases h : oddSign σ.act <;> simp [h] at he <;> exact he

private theorem odd_swap {a b : Fin m} (lt : a < b) : oddSign (swap a b).act = true := by
  have hm : 2 ≤ m := by omega
  let z : Fin m := ⟨0,by omega⟩
  let o : Fin m := ⟨1,by omega⟩
  have base : (swap z o).act = (choosePerm m true).act := by
    funext i
    apply Fin.ext
    by_cases h : i.val = 0 <;> by_cases k : i.val = 1 <;>
      simp [swap,flipPair,choosePerm,hm,z,o,Fin.ext_iff,swap01,h,k]
  have hz : z ≠ o := by simp [z,o,Fin.ext_iff]
  have hb : z ≠ b := by simp [z,Fin.ext_iff]; omega
  let σ := composePerm (swap o b) (swap z a)
  have ez : σ.act z = a := by simp [σ,composePerm,swap,flipPair,hz,hb]
  have ba : b ≠ a := by omega
  have eo : σ.act o = b := by simp [σ,composePerm,swap,flipPair,Ne.symm hb,ba]
  have t := transport σ z o
  rw [ez,eo,base,choosePerm_odd _ _ (fun _ => hm)] at t
  exact t

/-! ### Remove one exchanged pair at a time -/

private def rises (σ : Perm (Fin m)) :=
  (List.finRange m).countP (fun i => decide (i < σ.act i))

private theorem odd_involution (σ : Perm (Fin m)) (inv : ∀ i, σ.act (σ.act i) = i) :
    oddSign σ.act = Transpositions.parity (rises σ) := by
  by_cases h : ∃ a, a < σ.act a
  · obtain ⟨a,lt⟩ := h
    let b := σ.act a
    have hab : a < b := lt
    have eb : σ.act b = a := inv a
    let q := composePerm σ (swap a b)
    have qa : q.act a = a := by
      change flipPair a b b = a
      rw [flipPair,if_neg (by omega),if_pos rfl]
    have qb : q.act b = b := by
      change flipPair a b (σ.act b) = b
      rw [eb,flipPair,if_pos rfl]
    have untouched (i : Fin m) (ha : i ≠ a) (hb : i ≠ b) : q.act i = σ.act i := by
      have ne : σ.act i ≠ a := fun e => hb ((inv i).symm.trans (congrArg σ.act e))
      have nf : σ.act i ≠ b := fun e => ha ((inv i).symm.trans ((congrArg σ.act e).trans eb))
      change flipPair a b (σ.act i) = _
      rw [flipPair,if_neg ne,if_neg nf]
    have iq (i : Fin m) : q.act (q.act i) = i := by
      by_cases ha : i = a
      · rw [ha,qa,qa]
      by_cases hb : i = b
      · rw [hb,qb,qb]
      rw [untouched _ ha hb,untouched,inv]
      · exact fun e => hb ((inv i).symm.trans (congrArg σ.act e))
      · exact fun e => ha ((inv i).symm.trans ((congrArg σ.act e).trans eb))
    have step : rises σ = rises q + 1 := by
      unfold rises
      rw [← hit a]
      apply split_count
      intro i
      by_cases ha : i = a
      · subst i
        simp [qa,lt]
      by_cases hb : i = b
      · rw [hb,eb,qb]
        simp [show ¬ b < a by omega,show b ≠ a by omega]
      · simp [untouched i ha hb,ha]
    have ih := odd_involution q iq
    change oddSign (fun i => (swap a b).act (σ.act i)) = _ at ih
    rw [oddSign_comp,odd_swap hab] at ih
    rw [step,Transpositions.parity_add,← ih]
    cases oddSign σ.act <;> rfl
  · have eq (i : Fin m) : σ.act i = i := by
      have h₁ : ¬ i < σ.act i := fun e => h ⟨_,e⟩
      have h₂ : ¬ σ.act i < i := fun e => h ⟨σ.act i,by rwa [inv]⟩
      omega
    have e : σ.act = (choosePerm m false).act := by
      funext i
      simp [eq,choosePerm]
    have zero : rises σ = 0 := by simp [rises,eq]
    rw [zero,e,choosePerm_odd _ _ (by simp)]
    rfl
termination_by rises σ
decreasing_by exact Nat.lt_of_succ_le (Nat.le_of_eq step.symm)

private theorem induced_twice (p : Perm (Points m n)) (hp : Commutes p)
    (inv : ∀ x, p.act (p.act x) = x) (h : 0 < n) (i : Fin m) :
    (induced p hp h).act ((induced p hp h).act i) = i := by
  have e := congrArg Prod.fst (coordinates p hp h (p.act (atZero h i)))
  rw [inv] at e
  exact e.symm

/-- Each exchanged pair contributes one sign change. -/
theorem sign_involution (p : Perm (Points m n)) (hp : Commutes p)
    (inv : ∀ x, p.act (p.act x) = x) (h : 0 < n) :
    sign p = Transpositions.parity (exchanged p h) := by
  rw [sign,dif_pos h,exchanged,← List.countP_eq_length_filter]
  exact odd_involution (induced p hp h) (induced_twice p hp inv h)

/-- Count both endpoints of each exchanged pair by reindexing along
the involution. -/
private theorem moving (σ : Perm (Fin m)) (inv : ∀ i, σ.act (σ.act i) = i) :
    (List.finRange m).countP (fun i => decide (σ.act i ≠ i)) = 2 * rises σ := by
  let down := fun i => decide (σ.act i < i)
  have e : (List.finRange m).countP down = rises σ := by
    rw [← (reindex σ).countP_eq down,List.countP_map]
    unfold rises
    apply List.countP_congr
    intro i _
    simp [down,inv]
  rw [Nat.two_mul,← e]
  conv => rhs; lhs; rw [e]
  apply split_count
  intro i
  simp only [down,decide_eq_true_iff]
  (repeat' split) <;> omega

/-- A moved point at phase zero either changes orbit or changes phase
within its orbit. -/
theorem moved_labels (p : Perm (Points m n)) (hp : Commutes p)
    (inv : ∀ x, p.act (p.act x) = x) (h : 0 < n) :
    ((List.finRange m).filter (fun i => decide
      (p.act (atZero h i) ≠ atZero h i))).length = 2 * exchanged p h + halves p h := by
  simp only [exchanged,halves,← List.countP_eq_length_filter]
  change _ = 2 * rises (induced p hp h) + _
  rw [← moving _ (induced_twice p hp inv h)]
  apply split_count
  intro i
  change (if decide (p.act (atZero h i) ≠ atZero h i) then 1 else 0) =
    (if decide ((p.act (atZero h i)).1 ≠ i) then 1 else 0) +
      (if decide ((p.act (atZero h i)).1 = i ∧ (p.act (atZero h i)).2.val ≠ 0)
        then 1 else 0)
  generalize p.act (atZero h i) = z
  rcases z with ⟨j,t⟩
  by_cases a : j = i <;> by_cases b : t.val = 0 <;>
    simp [atZero,a,b,Fin.ext_iff] <;> omega

end SFTDimension.ExchangeCount
