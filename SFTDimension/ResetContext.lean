import SFTDimension.Dynamics

/-!
Finite contexts ending at the nearest marked vertex: a reset high-block
graph. The marked state is unique; different excursions carry no context
information across it. Adjacent states determine their exact contexts.
-/
namespace SFTDimension.ResetContext

structure Word (α : Type) where
  mark : Int → Bool
  edge : Int → α

variable {α : Type}

def before (w : Word α) (i : Int) : Nat → Option α
  | 0 => if w.mark i then none else some (w.edge (i-1))
  | n+1 => if w.mark i then none else before w (i-1) n

def after (w : Word α) (i : Int) : Nat → Option α
  | 0 => if w.mark i then none else some (w.edge i)
  | n+1 => if w.mark i then none else after w (i+1) n

structure Context (α : Type) (H : Nat) where
  marked : Bool
  left : Fin H → Option α
  right : Fin H → Option α

def context (H : Nat) (w : Word α) (i : Int) : Context α H :=
  ⟨w.mark i, fun k => before w i k.val, fun k => after w i k.val⟩

/-- At marked states both lists are empty. At an unmarked state the
adjacent letter is known, and longer entries are obtained by moving
to the preceding/following state. -/
def Linked {H : Nat} (c : Context α H) (a : α) (d : Context α H) : Prop :=
  (∀ k, c.marked = true → c.left k = none ∧ c.right k = none) ∧
  (∀ k, d.marked = true → d.left k = none ∧ d.right k = none) ∧
  (∀ k : Fin H, k.val=0 → d.marked = false → d.left k = some a) ∧
  (∀ k : Fin H, k.val=0 → c.marked = false → c.right k = some a) ∧
  (∀ k l : Fin H, k.val=l.val+1 → d.marked=false → d.left k = c.left l) ∧
  (∀ k l : Fin H, k.val=l.val+1 → c.marked=false → c.right k = d.right l)

theorem context_linked (H : Nat) (w : Word α) (i : Int) :
    Linked (context H w i) (w.edge i) (context H w (i+1)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro k h
    change w.mark i = true at h
    change before w i k.val = none ∧ after w i k.val = none
    cases k.val <;> simp [before,after,h]
  · intro k h
    change w.mark (i+1) = true at h
    change before w (i+1) k.val = none ∧ after w (i+1) k.val = none
    cases k.val <;> simp [before,after,h]
  · intro k hk h
    change w.mark (i+1) = false at h
    change before w (i+1) k.val = some (w.edge i)
    rw [hk]
    simp [before,h]
  · intro k hk h
    change w.mark i = false at h
    change after w i k.val = some (w.edge i)
    rw [hk]
    simp [after,h]
  · intro k l hl h
    change w.mark (i+1) = false at h
    change before w (i+1) k.val = before w i l.val
    rw [hl]
    simp [before,h]
  · intro k l hl h
    change w.mark i = false at h
    change after w i k.val = after w (i+1) l.val
    rw [hl]
    simp [after,h]

structure Route (α : Type) (H : Nat) where
  state : Int → Context α H
  letter : Int → α
  linked : ∀ i, Linked (state i) (letter i) (state (i+1))

def decode {H : Nat} (p : Route α H) : Word α :=
  ⟨fun i => (p.state i).marked,p.letter⟩

def encode (H : Nat) (w : Word α) : Route α H :=
  ⟨context H w,w.edge,context_linked H w⟩

theorem decode_encode (H : Nat) (w : Word α) : decode (encode H w) = w := by
  cases w; rfl

theorem left_exact {H : Nat} (p : Route α H) (n : Nat) (hn : n<H) (i : Int) :
    (p.state i).left ⟨n,hn⟩ = before (decode p) i n := by
  induction n generalizing i with
  | zero =>
    have link := p.linked (i-1)
    rw [show i-1+1=i by omega] at link
    cases hm : (p.state i).marked with
    | true => simpa [before,decode,hm] using (link.2.1 _ hm).1
    | false => simpa [before,decode,hm] using link.2.2.1 _ rfl hm
  | succ n ih =>
    have link := p.linked (i-1)
    rw [show i-1+1=i by omega] at link
    cases hm : (p.state i).marked with
    | true => simpa [before,decode,hm] using (link.2.1 _ hm).1
    | false =>
      rw [link.2.2.2.2.1 ⟨n+1,hn⟩ ⟨n,by omega⟩ rfl hm,ih]
      simp [before,decode,hm]

theorem right_exact {H : Nat} (p : Route α H) (n : Nat) (hn : n<H) (i : Int) :
    (p.state i).right ⟨n,hn⟩ = after (decode p) i n := by
  induction n generalizing i with
  | zero =>
    have link := p.linked i
    cases hm : (p.state i).marked with
    | true => simpa [after,decode,hm] using (link.1 _ hm).2
    | false => simpa [after,decode,hm] using link.2.2.2.1 _ rfl hm
  | succ n ih =>
    have link := p.linked i
    cases hm : (p.state i).marked with
    | true => simpa [after,decode,hm] using (link.1 _ hm).2
    | false =>
      rw [link.2.2.2.2.2 ⟨n+1,hn⟩ ⟨n,by omega⟩ rfl hm,ih]
      simp [after,decode,hm]


theorem exact_state {H : Nat} (p : Route α H) (i : Int) :
    context H (decode p) i = p.state i := by
  have l : (context H (decode p) i).left = (p.state i).left :=
    funext (fun k => (left_exact p k.val k.isLt i).symm)
  have r : (context H (decode p) i).right = (p.state i).right :=
    funext (fun k => (right_exact p k.val k.isLt i).symm)
  have m : (context H (decode p) i).marked = (p.state i).marked := rfl
  cases h₁ : context H (decode p) i with
  | mk marked left right =>
    cases h₂ : p.state i with
    | mk marked' left' right' =>
      rw [h₁,h₂] at l r m
      change marked = marked' at m
      change left = left' at l
      change right = right' at r
      subst marked'; subst left'; subst right'
      rfl

theorem encode_decode {H : Nat} (p : Route α H) : encode H (decode p) = p := by
  cases p with
  | mk s a h =>
    have q := funext (exact_state (⟨s,a,h⟩ : Route α H))
    change (⟨context H (decode ⟨s,a,h⟩),a,_⟩ : Route α H) = ⟨s,a,h⟩
    simp only [q]


/-- Extra finite predicates on the three pieces of an edge can be imposed
without introducing spurious decoded words. -/
def Accept {H : Nat} (P : Context α H → α → Context α H → Prop)
    (w : Word α) : Prop :=
  ∀ i, P (context H w i) (w.edge i) (context H w (i+1))

def PathAccept {H : Nat} (P : Context α H → α → Context α H → Prop)
    (p : Route α H) : Prop :=
  ∀ i, P (p.state i) (p.letter i) (p.state (i+1))

theorem accept_iff {H : Nat} (P : Context α H → α → Context α H → Prop)
    (p : Route α H) : Accept P (decode p) ↔ PathAccept P p := by
  constructor <;> intro h i
  · have j := h i
    rw [exact_state,exact_state] at j
    exact j
  · rw [exact_state,exact_state]
    exact h i

theorem reconstruct {H : Nat} (P : Context α H → α → Context α H → Prop)
    (p : Route α H) (h : PathAccept P p) :
    ∃ w : Word α, (Accept P w ∧ encode H w = p) ∧
      ∀ v, Accept P v ∧ encode H v = p → v = w := by
  refine ⟨decode p,⟨(accept_iff P p).mpr h,encode_decode p⟩,?_⟩
  intro v hv
  have eq := congrArg decode hv.2
  simpa only [decode_encode] using eq

end SFTDimension.ResetContext
