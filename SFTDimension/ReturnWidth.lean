import SFTDimension.MissingTrace
import SFTDimension.PeriodicAction


/-! Triangular rank estimate for first appearance of a new vertex on a closed walk. -/
namespace SFTDimension.ReturnWidth
open Bipartite MissingPeriod
variable {α : Type}

def dot (l : List α) (x y : α → Int) : Int :=
  (l.map fun a => x a * y a).sum

theorem pivot (l : List α) (x y : α → Int) (h : dot l x y ≠ 0) :
    ∃ a t, x a ≠ 0 ∧ l.length = t.length + 1 ∧
      ∀ u v, dot l u v = u a * v a + dot t u v := by
  induction l with
  | nil => simp [dot] at h
  | cons a l ih =>
    by_cases q : x a = 0
    · have h' : dot l x y ≠ 0 := by simpa [dot,q] using h
      obtain ⟨b,t,hb,hl,eq⟩ := ih h'
      refine ⟨b,a::t,hb,by simp [hl],?_⟩
      intro u v
      change u a * v a + dot l u v = u b * v b + (u a * v a + dot t u v)
      rw [eq]; omega
    · exact ⟨a,l,q,rfl,fun _ _ => rfl⟩

theorem elim (l : List α) (x y z : α → Int) (s t : Int) :
    dot l (fun a => s*x a - t*y a) z = s * dot l x z - t * dot l y z := by
  induction l with
  | nil => simp [dot]
  | cons a l ih =>
    simp only [dot,List.map_cons,List.sum_cons] at *
    rw [ih]; grind

theorem triangular (m : Nat) (l : List α) (x y : Nat → α → Int)
    (low : ∀ i j, i+j<m → dot l (x i) (y j) = 0)
    (high : ∀ i j, i+j=m → dot l (x i) (y j) ≠ 0) :
    m+1 ≤ l.length := by
  induction m generalizing l x with
  | zero =>
    obtain ⟨_,_,_,e,_⟩ := pivot l _ _ (high 0 0 rfl)
    omega
  | succ m ih =>
    obtain ⟨a,t,ha,e,split⟩ := pivot l _ _ (high 0 (m+1) (by omega))
    let u := fun (i : Nat) (b : α) => x 0 a * x (i+1) b - x (i+1) a * x 0 b
    have eq (i j : Nat) (hj : j≤m) :
        dot t (u i) (y j) = x 0 a * dot l (x (i+1)) (y j) := by
      have z : u i a = 0 := by simp [u,Int.mul_comm]
      have r := split (u i) (y j)
      rw [z,Int.zero_mul,Int.zero_add] at r
      rw [← r]
      unfold u
      rw [elim, low 0 j (by omega),Int.mul_zero,Int.sub_zero]
    have b := ih t u (fun i j h => by rw [eq i j (by omega), low _ _ (by omega),Int.mul_zero])
      (fun i j h => by
        rw [eq i j (by omega)]
        exact Int.mul_ne_zero ha (high _ _ (by omega)))
    omega

theorem addDot (l t : List α) (x y : α → Int) :
    dot (l++t) x y = dot l x y + dot t x y := by
  induction l with
  | nil => simp [dot]
  | cons a l ih => simp only [dot,List.cons_append,List.map_cons,List.sum_cons] at *; omega

def square (l : List α) := l.flatMap fun a => l.map fun b => (a,b)
theorem sqLen (l : List α) : (square l).length = l.length*l.length := by
  unfold square
  rw [List.length_flatMap]
  generalize l = u
  suffices ∀ v : List α, (v.map fun _ => u.length).sum = v.length*u.length by
    simpa using this u
  intro v
  induction v with
  | nil => simp
  | cons a v ih => simp [Nat.succ_mul,ih,Nat.add_comm]

def mass (l : List α) (f : α → Nat) := (l.map f).sum

theorem pointLe {a : α} {l : List α} (ha : a ∈ l) (f : α → Nat) : f a ≤ mass l f := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    change f a ≤ f b + mass l f
    rcases List.mem_cons.mp ha with h|h
    · subst b; omega
    · have := ih h; omega

theorem hasPos {l : List α} {f : α → Nat} (h : 0 < mass l f) : ∃ a ∈ l, 0 < f a := by
  induction l with
  | nil => simp [mass] at h
  | cons b l ih =>
    change 0 < f b + mass l f at h
    by_cases q : 0 < f b
    · exact ⟨b,by simp,q⟩
    obtain ⟨a,ha,e⟩ := ih (by omega)
    exact ⟨a,by simp [ha],e⟩

theorem filterMass (l : List α) (p : α → Bool) (f : α → Nat) :
    mass (l.filter p) f ≤ mass l f ∧
    (mass (l.filter p) f = mass l f ↔ ∀ a ∈ l, 0 < f a → p a = true) := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    simp only [List.filter_cons,List.forall_mem_cons]
    split <;> simp only [mass,List.map_cons,List.sum_cons] at * <;> grind

variable {d e : Nat}
def pairs (d : Nat) := square (List.finRange d)
def term (A : Mat d d) (i j : Nat) (a : Fin d × Fin d) :=
  mult (A.pow i) a.1 a.2 * mult (A.pow j) a.2 a.1

theorem diag (A : Mat d d) (i j : Nat) (a : Fin d) :
    mult (A.pow (i+j)) a a = mass (List.finRange d)
      (fun b => term A i j (a,b)) := by
  have hh : A.pow (i+j) = (A.pow i).thenM (A.pow j) := Mat.ext (funext (A.pow_add i j))
  rw [hh]; exact mul_sum _ _ _ _

theorem total (A : Mat d d) (i j : Nat) :
    mass (pairs d) (term A i j) = trace (A.pow (i+j)) := by
  unfold pairs square trace mass
  suffices ∀ l : List (Fin d),
      ((l.flatMap fun a => (List.finRange d).map fun b => (a,b)).map (term A i j)).sum =
      (l.map fun a => mult (A.pow (i+j)) a a).sum by exact this _
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,List.map_cons,diag,List.sum_cons]
    simp only [List.sum_append_nat,ih,mass,List.map_map,Function.comp_def]

def both (p : α → Bool) (a : α × α) := p a.1 && p a.2
theorem restrictSq (p : α → Bool) (l : List α) :
    (square l).filter (both p) = square (l.filter p) := by
  have row (a : α) (s : List α) :
      (s.map fun b => (a,b)).filter (both p) =
      if p a then (s.filter p).map (fun b => (a,b)) else [] := by
    induction s with
    | nil => simp
    | cons b s ih =>
      rw [List.map_cons,List.filter_cons,ih,List.filter_cons]
      cases ha : p a <;> cases hb : p b <;> simp [both,ha,hb]
  unfold square
  suffices ∀ s : List α,
      (s.flatMap fun a => l.map fun b => (a,b)).filter (both p) =
      (s.filter p).flatMap fun a => (l.filter p).map fun b => (a,b) by exact this _
  intro s
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.flatMap_cons,List.filter_append,row,ih,List.filter_cons]
    cases p a <;> simp

def restricted (B : Mat e e) (p : Fin e → Bool) (i j : Nat) :=
  mass ((pairs e).filter (both p)) (term B i j)

theorem exact (B : Mat e e) (p : Fin e → Bool) (i j : Nat) :
    restricted B p i j = trace (B.pow (i+j)) ↔
      ∀ a, 0 < mult (B.pow (i+j)) a a → p a = true := by
  rw [← total,restricted,(filterMass _ _ _).2]
  constructor
  · intro h a ha
    rw [diag] at ha
    obtain ⟨b,_,hb⟩ := hasPos ha
    have hh := h (a,b) (by simp [pairs,square]) hb
    exact (Bool.and_eq_true_iff.mp hh).1
  · rintro h ⟨a,b⟩ _ hab
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply h
      rw [diag]
      exact Nat.lt_of_lt_of_le hab (pointLe (List.mem_finRange b) (fun u => term B i j (a,u)))
    · apply h
      rw [Nat.add_comm,diag]
      have hba : 0 < term B j i (b,a) := by
        simpa [term,Nat.mul_comm] using hab
      exact Nat.lt_of_lt_of_le hba (pointLe (List.mem_finRange a) (fun u => term B j i (b,u)))

def left (A : Mat d d) (i : Nat) (a : Fin d × Fin d) : Int := mult (A.pow i) a.1 a.2
def right (A : Mat d d) (j : Nat) (a : Fin d × Fin d) : Int := mult (A.pow j) a.2 a.1

theorem castDot (A : Mat d d) (i j : Nat) (s : List (Fin d × Fin d)) :
    dot s (left A i) (right A j) = (mass s (term A i j) : Int) := by
  induction s with
  | nil => simp [dot,mass]
  | cons a s ih =>
    change left A i a * right A j a + dot s _ _ = ((term A i j a + mass s (term A i j) : Nat) : Int)
    rw [ih,Int.natCast_add]; simp [left,right,term]

variable {β : Type}
theorem sumDot (l : List α) (s : List β) (x y : α → Int) (u v : β → Int) :
    dot (l.map Sum.inl ++ s.map Sum.inr) (Sum.elim x (fun a => -u a)) (Sum.elim y v)
      = dot l x y - dot s u v := by
  rw [addDot]
  simp only [dot,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr,Int.neg_mul]
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

theorem birth {A : Mat d d} {B : Mat e e} (h : Strong A B) (p : Fin e → Bool)
    (m : Nat) (old : ∀ n, 0<n → n≤m → ∀ a, 0<mult (B.pow n) a a → p a = true)
    (fresh : ∃ a, 0<mult (B.pow (m+1)) a a ∧ p a = false) :
    m+1 ≤ d*d + ((List.finRange e).filter p).length ^ 2 := by
  let s := (pairs e).filter (both p)
  let t := (pairs d).map (Sum.inl (β:=Fin e × Fin e)) ++ s.map Sum.inr
  let x := fun i => Sum.elim (left A (i+1)) (fun a => -left B (i+1) a)
  let y := fun j => Sum.elim (right A j) (right B j)
  have link (i j : Nat) : dot t (x i) (y j) = 0 ↔
      ∀ a, 0<mult (B.pow (i+1+j)) a a → p a = true := by
    unfold t x y
    rw [sumDot,castDot,castDot,total,trace_eq_total A (by omega),PeriodicAction.count_strong h,
      ← trace_eq_total B (by omega),← exact B p (i+1) j]
    unfold restricted s
    omega
  have hh := triangular m t x y (fun i j hij => (link i j).mpr (old _ (by omega) (by omega)))
    (fun i j hij he => by
      obtain ⟨a,ha,pa⟩ := fresh
      rw [← show i+1+j=m+1 by omega] at ha
      have := (link i j).mp he a ha
      simp_all)
  simpa only [t,s,pairs,restrictSq,List.length_append,List.length_map,sqLen,
    List.length_finRange,Nat.pow_two] using hh
#print axioms birth
end SFTDimension.ReturnWidth
