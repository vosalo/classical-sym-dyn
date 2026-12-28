import SFTDimension.LocalDecision

/-!
Existence of a nonnegative integral solution for any finite system
presented by its additive map into integer tuples. Binary expansion
turns the residual right sides into a finite state space. Finite lists
of labels may contain duplicates and either index type may be empty.
-/
namespace SFTDimension.LoopBinary
open LocalDecision

private theorem covers {α β : Type} [DecidableEq α] (l : List α)
    (all : ∀ a, a ∈ l) (ys : List β) (z : β) (f : α → β)
    (hy : ∀ a, f a ∈ ys) : f ∈ tables ys z l := by
  suffices ∀ t : List α, ∃ g ∈ tables ys z t, ∀ a ∈ t, g a = f a by
    obtain ⟨g,m,e⟩ := this l
    rwa [show g = f from funext (fun a => e a (all a))] at m
  intro t
  induction t with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons a t ih =>
    obtain ⟨g,m,e⟩ := ih
    refine ⟨fun i => if i = a then f a else g i, List.mem_flatMap.mpr
      ⟨_,hy a,List.mem_map.mpr ⟨_,m,rfl⟩⟩,?_⟩
    intro i u
    dsimp only
    split
    next eq => rw [eq]
    next ne => exact e i ((List.mem_cons.mp u).resolve_left ne)

private def high (l : List Nat) := (0::l).max (by simp)

private theorem below {m : Nat} {l : List Nat} (h : m ∈ l) : m ≤ high l :=
  List.le_max_of_mem (List.mem_cons_of_mem 0 h)

private theorem strict {α : Type} {s t : α → Bool} (l : List α)
    (le : ∀ i, s i = true → t i = true) (h : ¬ ∀ i ∈ l, t i = true → s i = true) :
    (l.filter s).length < (l.filter t).length := by
  have eq : (l.filter t).filter s = l.filter s := by
    rw [List.filter_filter]
    congr 1
    funext a
    cases e : s a with
    | false => simp
    | true => simp [le a e]
  have sub : (l.filter s).Sublist (l.filter t) :=
    eq ▸ (List.filter_sublist (p:=s) (l:=l.filter t))
  have b := sub.length_le
  apply Nat.lt_of_le_of_ne b
  intro he
  apply h
  intro i m a
  exact (List.mem_filter.mp (show i ∈ l.filter s by
    rw [sub.eq_of_length he]
    exact List.mem_filter.mpr ⟨m,a⟩)).2

private theorem fixed {α : Type} (l : List α) (s : Nat → α → Bool)
    (le : ∀ n i, s n i = true → s (n+1) i = true) :
    ∃ n, n ≤ l.length ∧ ∀ i ∈ l, s (n+1) i = true → s n i = true := by
  apply Classical.byContradiction
  intro no
  have grow (n : Nat) (hn : n ≤ l.length+1) : n ≤ (l.filter (s n)).length := by
    induction n with
    | zero => omega
    | succ n ih =>
      have t := strict l (le n) (fun u => no ⟨n,by omega,u⟩)
      have := ih (by omega)
      omega
  have a := grow (l.length+1) (Nat.le_refl _)
  have := List.length_filter_le (s (l.length+1)) l
  omega

variable {I J : Type} [DecidableEq I] [DecidableEq J]
  (is : List I) (js : List J) (L : (I → Nat) → J → Int)

private def bits := tables [0,1] (0 : Nat) is
private def bound (b : J → Int) :=
  high ((b::(bits is).map L).flatMap (fun v => js.map fun j => (v j).natAbs))
private def states (k : Nat) :=
  tables ((List.range (2*k+1)).map fun (n : Nat) => (n:Int)-k) (0 : Int) js

private def acc : Nat → (J → Int) → Bool
  | 0,_ => false
  | n+1,b => acc n b || (js.all fun j => decide (b j = 0)) ||
    (bits is).any fun v =>
      (js.all fun j => decide ((b j - L v j) % 2 = 0)) &&
      acc n (fun j => (b j - L v j) / 2)

omit [DecidableEq J] in
private theorem mono (n : Nat) (b : J → Int) (h : acc is js L n b = true) :
    acc is js L (n+1) b = true := by
  rw [acc,h]
  rfl

def check (b : J → Int) : Bool :=
  acc is js L (states js (bound is js L b)).length b

variable (b : J → Int)
variable (hi : ∀ i, i ∈ is) (hj : ∀ j, j ∈ js)
  (add : ∀ (x y : I → Nat) j, L (fun i => x i + y i) j = L x j + L y j)

omit [DecidableEq J] in
include hj add in
private theorem sound (n : Nat) (b : J → Int) (h : acc is js L n b = true) :
    ∃ x, ∀ j, L x j = b j := by
  induction n generalizing b with
  | zero => contradiction
  | succ n ih =>
    rw [acc,Bool.or_eq_true,Bool.or_eq_true] at h
    rcases h with (h|z)|v
    · exact ih _ h
    · refine ⟨fun _ => 0,fun j => ?_⟩
      have u := of_decide_eq_true (List.all_eq_true.mp z j (hj j))
      have e := add (fun _ => 0) (fun _ => 0) j
      simp only [Nat.zero_add] at e
      omega
    · obtain ⟨v,_,ev⟩ := List.any_eq_true.mp v
      obtain ⟨even,q⟩ := (Bool.and_eq_true _ _).mp ev
      obtain ⟨x,hx⟩ := ih _ q
      refine ⟨fun i => v i + (x i + x i),fun j => ?_⟩
      have u := of_decide_eq_true (List.all_eq_true.mp even j (hj j))
      rw [add v (fun i => x i + x i),add x x,hx]
      omega

omit [DecidableEq J] in
include hj in
private theorem limit (b : J → Int) (z : J → Int) (m : z ∈ b::(bits is).map L)
    (j : J) : (z j).natAbs ≤ bound is js L b :=
  below (List.mem_flatMap.mpr ⟨z,m,List.mem_map.mpr ⟨j,hj j,rfl⟩⟩)

include hi hj add in
private theorem complete (k n : Nat)
    (cap : ∀ v ∈ bits is, ∀ j, (L v j).natAbs ≤ k)
    (sat : ∀ z ∈ states js k, acc is js L (n+1) z = true → acc is js L n z = true)
    (m : Nat) (x : I → Nat) (size : ∀ i, x i ≤ m)
    (small : ∀ j, (L x j).natAbs ≤ k) : acc is js L n (L x) = true := by
  induction m generalizing x 
  all_goals
    apply sat
    · apply covers js hj
      intro j
      have := small j
      refine List.mem_map.mpr ⟨(L x j + k).toNat,List.mem_range.mpr (by omega),by omega⟩
    rw [acc,Bool.or_eq_true,Bool.or_eq_true]
  case zero =>
    left;right
    apply List.all_eq_true.mpr
    intro j _
    apply decide_eq_true
    have e := add x x j
    rw [show (fun i => x i + x i) = x from funext (fun i => by have := size i; omega)] at e
    omega
  case succ m ih =>
    right
    let v := fun i => x i % 2
    let y := fun i => x i / 2
    have mv : v ∈ bits is := by
      apply covers is hi
      intro i
      simp only [v,List.mem_cons,List.not_mem_nil,or_false]
      omega
    have eq (j : J) : L x j = L v j + (L y j + L y j) := by
      rw [←add y y,←add v (fun i => y i + y i)]
      exact congrArg (fun z => L z j) (funext fun i => by simp only [v,y]; omega)
    apply List.any_eq_true.mpr
    refine ⟨v,mv,(Bool.and_eq_true _ _).mpr ⟨?_,?_⟩⟩
    · apply List.all_eq_true.mpr
      intro j _
      apply decide_eq_true
      rw [eq]
      omega
    · rw [show (fun j => (L x j - L v j) / 2) = L y from
        funext fun j => by have := eq j; omega]
      apply ih y
      · intro i
        have := size i
        unfold y
        omega
      · intro j
        have := eq j
        have := small j
        have := cap v mv j
        omega

include hi hj add in
theorem check_iff :
    check is js L b = true ↔ ∃ x, ∀ j, L x j = b j := by
  refine ⟨sound is js L hj add _ _,?_⟩
  rintro ⟨x,h⟩

  have e : L x = b := funext h
  subst b
  let k := bound is js L (L x)
  obtain ⟨n,le,sat⟩ := fixed (states js k) (acc is js L) (mono is js L)
  have c := complete is js L hi hj add k n
    (fun v m j => limit is js L hj (L x) _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,m,rfl⟩)) j)
    sat (high (is.map x)) x (fun i => below (List.mem_map.mpr ⟨i,hi i,rfl⟩))
    (limit is js L hj (L x) _ List.mem_cons_self)
  have more (r : Nat) (hn : n ≤ r) : acc is js L r (L x) = true := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hn
    induction u with
    | zero => exact c
    | succ u ih => exact mono is js L _ _ (ih (Nat.le_add_right _ _))
  exact more _ le

#check check_iff
#print axioms check_iff
end SFTDimension.LoopBinary
