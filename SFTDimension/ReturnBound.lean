import SFTDimension.ReturnWidth

/-! A rank bound from the number of distinct shortest vertex return
times in an SSE presentation. The bound depends only on the source
and the cardinality bound, never on the values of those times. -/
namespace SFTDimension.ReturnWidth
open Bipartite MissingPeriod
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def Returns (B : Mat e e) (a : Fin e) (n : Nat) : Prop :=
  0 < n ∧ 0 < mult (B.pow n) a a

def First (B : Mat e e) (a : Fin e) (n : Nat) : Prop :=
  Returns B a n ∧ ∀ j, Returns B a j → n ≤ j

def Width (B : Mat e e) (k : Nat) : Prop :=
  ∃ l : List Nat, l.length ≤ k ∧ ∀ a n, First B a n → n ∈ l

def budget (A : Mat d d) (v : Nat) :=
  v + mass (List.range (d*d + v^2 + 1)) (fun n => trace (A.pow n))

def bound (A : Mat d d) : Nat → Nat → Nat
  | 0,v => v
  | k+1,v => bound A k (budget A v)

theorem bound_ge (A : Mat d d) (k v : Nat) : v ≤ bound A k v := by
  induction k generalizing v with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (Nat.le_add_right _ _) (ih (budget A v))

private theorem leastWitness (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hp⟩ := small
      exact ih m hm hp
    · exact ⟨n, hn, fun m hp => Nat.le_of_not_gt fun hm => small ⟨m, hm, hp⟩⟩

private theorem grow {α : Type} (s : List α) (p : α → Bool) (f : α → Nat) :
    (s.filter (fun a => p a || decide (0 < f a))).length ≤
      (s.filter p).length + mass s f := by
  induction s with
  | nil => simp [mass]
  | cons a s ih =>
    simp only [List.filter_cons,mass,List.map_cons,List.sum_cons] at *
    cases p a <;> by_cases q : 0 < f a <;> simp [q] <;> omega

theorem transport (h : Strong A B) (n : Nat) (hn : 0<n) :
    trace (B.pow n) = trace (A.pow n) := by
  rw [trace_eq_total B hn,trace_eq_total A hn,PeriodicAction.count_strong h]

theorem consume (h : Strong A B) (live : ∀ a, ∃ n, Returns B a n)
    (k v : Nat) (p : Fin e → Bool) (l : List Nat)
    (size : ((List.finRange e).filter p).length ≤ v)
    (len : l.length ≤ k) (cover : ∀ a n, p a = false → First B a n → n ∈ l) :
    e ≤ bound A k v := by
  induction k generalizing v p l with
  | zero =>
    have full : (List.finRange e).filter p = List.finRange e := by
      apply List.filter_eq_self.mpr
      intro a _
      obtain ⟨n,hn⟩ := leastWitness _ (live a)
      cases pa : p a with
      | true => rfl
      | false =>
        have mem := cover a n pa hn
        have nil : l = [] := List.length_eq_zero_iff.mp (by omega)
        simp [nil] at mem
    rw [full,List.length_finRange] at size
    exact size
  | succ k ih =>
    by_cases left : ∃ a, p a = false
    · have ex : ∃ n, ∃ a, p a = false ∧ Returns B a n := by
        obtain ⟨a,pa⟩ := left
        obtain ⟨n,hn⟩ := live a
        exact ⟨n,a,pa,hn⟩
      obtain ⟨n,⟨a,pa,hn⟩,mi⟩ := leastWitness _ ex
      have mem := cover a n pa ⟨hn,fun j hj => mi j ⟨a,pa,hj⟩⟩
      have pos := hn.1
      have small : n ≤ d*d + v^2 := by
        have r := birth h p (n-1) (by
          intro j jp jn b hb
          cases pb : p b with
          | true => rfl
          | false => have := mi j ⟨b,pb,jp,hb⟩; omega)
          ⟨a,by rw [Nat.sub_add_cancel pos]; exact hn.2,pa⟩
        have := Nat.pow_le_pow_left size 2
        omega
      let f := fun b => mult (B.pow n) b b
      let q := fun b => p b || decide (0 < f b)
      apply ih (budget A v) q (l.erase n)
      · have g : ((List.finRange e).filter q).length ≤
            ((List.finRange e).filter p).length + trace (B.pow n) :=
          grow _ p f
        rw [transport h n pos] at g
        have t := pointLe (List.mem_range.mpr (show n < d*d+v^2+1 by omega))
          (fun j => trace (A.pow j))
        unfold budget
        omega
      · rw [List.length_erase_of_mem mem]; omega
      · intro b j qb first
        have ne : j ≠ n := by
          intro je
          subst j
          have hf : 0 < f b := first.1.2
          simp [q,hf] at qb
        apply (List.mem_erase_of_ne ne).mpr
        exact cover b j (by cases pb : p b <;> simp_all [q]) first
    · have full : (List.finRange e).filter p = List.finRange e := by
        apply List.filter_eq_self.mpr
        intro a _
        cases pa : p a with
        | true => rfl
        | false => exact False.elim (left ⟨a,pa⟩)
      rw [full,List.length_finRange] at size
      exact Nat.le_trans size (bound_ge A _ _)

theorem rank (h : Strong A B) (pb : Primitive B) {k : Nat} (w : Width B k) :
    e ≤ bound A k 0 := by
  obtain ⟨l,len,cover⟩ := w
  obtain ⟨_,m,mp,mat⟩ := pb
  apply consume h _ k 0 (fun _ => false) l (by simp) len (fun a n _ => cover a n)
  intro a
  exact ⟨m,mp,by have := mat a a; unfold mult; omega⟩

#print axioms rank
end SFTDimension.ReturnWidth
