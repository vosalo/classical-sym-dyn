import SFTDimension.AllSFT

/-!
A finite rule calculus for edge shifts. Option marks a symbol as undefined.
This handles empty alphabets without selecting a dummy edge. Unused words
need no output. The lists below are finite by construction.
-/
namespace SFTDimension.LocalDecision
open Bipartite
variable {d e r s : Nat} {A : Mat d d} {B : Mat e e}

section Lists
variable {α β : Type}

def vectors (ys : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n+1 => ys.flatMap (fun y => (vectors ys n).map
      (fun t => fun i => Fin.cases (motive := fun _ => α) y t i))

theorem mem_vectors {ys : List α} (hy : ∀ a, a ∈ ys)
    {n : Nat} (f : Fin n → α) : f ∈ vectors ys n := by
  induction n with
  | zero =>
    rw [vectors, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [vectors, List.mem_flatMap]
    refine ⟨f 0, hy _, List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp

def tables [DecidableEq α] (ys : List β) (z : β) : List α → List (α → β)
  | [] => [fun _ => z]
  | x :: xs => ys.flatMap (fun y => (tables ys z xs).map
      (fun t => fun a => if a = x then y else t a))

theorem mem_tables [DecidableEq α] {ys : List β} (hy : ∀ b, b ∈ ys)
    (z : β) {xs : List α} (hx : ∀ a, a ∈ xs) (f : α → β) :
    f ∈ tables ys z xs := by
  suffices ∀ l, ∃ t ∈ tables ys z l, ∀ a ∈ l, t a = f a by
    obtain ⟨t, ht, eq⟩ := this xs
    rwa [show t = f from funext (fun a => eq a (hx a))] at ht
  intro l
  induction l with
  | nil => exact ⟨fun _ => z, by simp [tables], by simp⟩
  | cons a l ih =>
    obtain ⟨t, ht, eq⟩ := ih
    refine ⟨fun x => if x = a then f a else t x,
      List.mem_flatMap.mpr ⟨f a, hy _, List.mem_map.mpr ⟨t, ht, rfl⟩⟩, ?_⟩
    intro x h
    dsimp only
    split
    · congr; exact Eq.symm (by assumption)
    · exact eq x ((List.mem_cons.mp h).resolve_left (by assumption))

instance vecEq {n : Nat} [DecidableEq α] : DecidableEq (Fin n → α) :=
  fun f g => if h : ∀ i, f i = g i then isTrue (funext h)
    else isFalse (fun e => h (fun i => congrFun e i))

end Lists

abbrev Seq (A : Mat d d) := Int → Option (Arrow A)
abbrev Window (A : Mat d d) (r : Nat) := Fin (2*r+1) → Option (Arrow A)
abbrev Rule (A : Mat d d) (B : Mat e e) (r : Nat) := Window A r → Option (Arrow B)

def letters (A : Mat d d) := none :: (OrbitCount.alphabet A).map some

theorem mem_letters (a : Option (Arrow A)) : a ∈ letters A := by
  cases a with
  | none => exact List.mem_cons_self
  | some a => exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨a, OrbitCount.mem_alphabet a, rfl⟩)

def rules (A : Mat d d) (B : Mat e e) (r : Nat) : List (Rule A B r) :=
  tables (letters B) none (vectors (letters A) (2*r+1))

theorem mem_rules (f : Rule A B r) : f ∈ rules A B r :=
  mem_tables mem_letters none (mem_vectors mem_letters) f

def read (r : Nat) (w : Seq A) (i : Int) : Window A r :=
  fun j => w (i + ((j.val : Int) - r))

def word (x : Point A) : Seq A := fun i => some (x.word i)

def applyRule (f : Rule A B r) (w : Seq A) : Seq B :=
  fun i => f (read r w i)

def linked : Option (Arrow A) → Option (Arrow A) → Bool
  | some a, some b => decide (a.dst = b.src)
  | _, _ => false

def okAt (f : Rule A B r) (g : Rule B A s) (x : Point A) (i : Int) : Bool :=
  let v := applyRule f (word x)
  linked (v i) (v (i+1)) && decide (applyRule g v i = word x i)

def Good (f : Rule A B r) (g : Rule B A s) : Prop :=
  ∀ (x : Point A) (i : Int), okAt f g x i = true

theorem read_eq {v w : Seq A} {i j : Int}
    (h : ∀ k : Int, -(r:Int) ≤ k → k ≤ r → v (i+k) = w (j+k)) :
    read r v i = read r w j := by
  funext t
  exact h _ (by omega) (by omega)

/-- The extra symbol includes the adjacency check even for inverse radius zero. -/
theorem transfer (f : Rule A B r) (g : Rule B A s) {x y : Point A} {i j : Int}
    (h : ∀ k : Int, -((r+s+1 : Nat):Int) ≤ k → k ≤ ((r+s+1 : Nat):Int) →
      x.word (i+k) = y.word (j+k)) : okAt f g x i = okAt f g y j := by
  have e (k : Int) (lo : -(s:Int) ≤ k) (hi : k ≤ (s:Int)+1) :
      applyRule f (word x) (i+k) = applyRule f (word y) (j+k) := by
    apply congrArg f
    apply read_eq
    intro l l₀ l₁
    rw [Int.add_assoc, Int.add_assoc]
    exact congrArg some (h _ (by omega) (by omega))
  have e₀ := e 0 (by omega) (by omega)
  simp only [Int.add_zero] at e₀
  have ec : word x i = word y j := by
    simpa [word] using h 0 (by omega) (by omega)
  have eg : applyRule g (applyRule f (word x)) i =
      applyRule g (applyRule f (word y)) j :=
    congrArg g (read_eq (fun k a b => e k a (by omega)))
  unfold okAt
  dsimp only
  simp only [e₀, e 1 (by omega) (by omega), ec, eg]

/-- Every local map extends to a finite table. Classical choice is used
only in this existence proof. -/
theorem realize {F : Point A → Point B} (h : Local r F) :
    ∃ f : Rule A B r, ∀ x : Point A, applyRule f (word x) = word (F x) := by
  classical
  let R (u : Window A r) (a : Option (Arrow B)) : Prop :=
    ∀ x : Point A, ∀ i, read r (word x) i = u → word (F x) i = a
  have ex (u : Window A r) : ∃ a, R u a := by
    by_cases h₀ : ∃ x : Point A, ∃ i, read r (word x) i = u
    · obtain ⟨x, i, rfl⟩ := h₀
      refine ⟨word (F x) i, ?_⟩
      intro y j he
      apply congrArg some
      apply h
      intro k lo hi
      let t : Fin (2*r+1) := ⟨(k+r).toNat, by omega⟩
      have et : (t.val:Int) - r = k := by dsimp [t]; omega
      have eq := congrFun he t
      simpa only [read, et, word, Option.some.injEq] using eq
    · exact ⟨none, fun x i he => False.elim (h₀ ⟨x,i,he⟩)⟩
  refine ⟨fun u => Classical.choose (ex u), ?_⟩
  intro x
  funext i
  exact (Classical.choose_spec (ex _) x i rfl).symm


variable {f : Rule A B r} {g : Rule B A s}

theorem Good.link (h : Good f g) (x : Point A) (i : Int) :
    linked (applyRule f (word x) i) (applyRule f (word x) (i+1)) = true :=
  (Bool.and_eq_true _ _ |>.mp (h x i)).1

theorem Good.defined (h : Good f g) (x : Point A) (i : Int) :
    (applyRule f (word x) i).isSome = true := by
  have t := h.link x i
  cases e : applyRule f (word x) i with
  | none => rw [e] at t; contradiction
  | some => rfl

def Good.act (h : Good f g) (x : Point A) : Point B where
  word i := (applyRule f (word x) i).get (h.defined x i)
  next i := by
    have t := h.link x i
    rw [← Option.some_get (h.defined x i), ← Option.some_get (h.defined x (i+1))] at t
    exact of_decide_eq_true t

theorem Good.enc (h : Good f g) (x : Point A) :
    word (h.act x) = applyRule f (word x) :=
  funext (fun i => Option.some_get (h.defined x i))

theorem Good.localMap (h : Good f g) : Local r h.act := by
  intro x y i j hh
  apply Option.some.inj
  change word (h.act x) i = word (h.act y) j
  rw [h.enc, h.enc]
  exact congrArg f (read_eq fun k lo hi => congrArg some (hh k lo hi))

theorem Good.inverse (hf : Good f g) (hg : Good g f) (x : Point A) :
    hg.act (hf.act x) = x := by
  apply Point.ext
  funext i
  apply Option.some.inj
  change word (hg.act (hf.act x)) i = word x i
  rw [hg.enc, hf.enc]
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (hf x i)).2

def Good.iso (hf : Good f g) (hg : Good g f) : BlockIso A B :=
  ⟨hf.act, hg.act, hf.inverse hg, hg.inverse hf, r, s, hf.localMap, hg.localMap⟩

theorem good_of_inverse {F : Point A → Point B} {G : Point B → Point A}
    (hf : ∀ x, applyRule f (word x) = word (F x))
    (hg : ∀ y, applyRule g (word y) = word (G y))
    (left : ∀ x, G (F x) = x) : Good f g := by
  intro x i
  simp only [okAt, hf, hg, left, decide_eq_true_eq, Bool.and_eq_true, and_true]
  exact decide_eq_true ((F x).next i)

def Bounded (A : Mat d d) (B : Mat e e) (r s : Nat) : Prop :=
  ∃ F : BlockIso A B, F.m ≤ r ∧ F.n ≤ s

theorem criterion : Bounded A B r s ↔
    ∃ (f : Rule A B r) (g : Rule B A s), Good f g ∧ Good g f := by
  constructor
  · rintro ⟨F, hm, hn⟩
    have lf : Local r F.act := by
      intro x y i j h
      exact F.forward x y i j (fun k a b => h k (by omega) (by omega))
    have lg : Local s F.inv := by
      intro x y i j h
      exact F.backward x y i j (fun k a b => h k (by omega) (by omega))
    obtain ⟨f, hf⟩ := realize lf
    obtain ⟨g, hg⟩ := realize lg
    exact ⟨f, g, good_of_inverse hf hg F.left, good_of_inverse hg hf F.right⟩
  · rintro ⟨f, g, hf, hg⟩
    exact ⟨hf.iso hg, Nat.le_refl _, Nat.le_refl _⟩

end SFTDimension.LocalDecision
