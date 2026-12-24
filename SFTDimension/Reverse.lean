import SFTDimension.Expansion

/-! Reverse the weighted intervals in actual time. The length-dependent
shift of their starts is needed even when each letter is its own name. -/
namespace SFTDimension.Rectangle
variable {d : Nat} {α β : Type} {E : α → Edge d} {F : β → Edge d}

def Edge.rev (e : Edge d) : Edge d := ⟨e.dst,e.src,e.extra⟩
@[simp] theorem Edge.rev_rev (e : Edge d) : e.rev.rev = e := rfl
@[simp] theorem Edge.rev_len (e : Edge d) : e.rev.len = e.len := rfl

def rev (E : α → Edge d) (x : Starts α) : Starts α :=
  fun i a => x (-i - (E a).len) a

def op (E : α → Edge d) := fun x => (E x).rev

theorem rev_rev (E : α → Edge d) (X : Starts α) : rev (op E) (rev E X) = X := by
  funext i x; unfold rev op
  rw [Edge.rev_len,show -(-i - (E x).len) - (E x).len = i by omega]

theorem Tiled.reverse {X : Starts α} (p : Tiled E X) : Tiled (op E) (rev E X) where
  cover t := by
    obtain ⟨i,x,h,l,u⟩ := p.cover (-t-1)
    refine ⟨-i - (E x).len,x,?_,by omega,by unfold op; rw [Edge.rev_len]; omega⟩
    unfold rev
    rwa [show -(-i - (E x).len) - (E x).len = i by omega]
  sep := by
    intro i x j y h g
    unfold op rev at *
    rw [Edge.rev_len,Edge.rev_len]
    rcases p.sep h g with ⟨e,rfl⟩|u|u
    · exact .inl ⟨by omega,rfl⟩
    · right; omega
    · right; omega
  join := by
    intro i x j y h g a
    unfold op at a
    rw [Edge.rev_len] at a
    exact (p.join g h (by omega)).symm

def Bounded (E : α → Edge d) (m : Nat) := ∀ x, (E x).len ≤ m

def reflect (E : α → Edge d) (F : β → Edge d) (f : Starts α → Starts β) :=
  rev F ∘ f ∘ rev (op E)

theorem Window.reflects {f : Starts α → Starts β} {r a b : Nat}
    (h : Window r f) (s : Bounded E a) (t : Bounded F b) :
    Window (r+a+b) (reflect E F f) := by
  intro X Y i j agree y
  apply h _ _ (-i - (F y).len) (-j - (F y).len) _ y
  intro k lo hi x
  have := s x
  have := t y
  have := (E x).pos
  have := (F y).pos
  unfold rev op
  rw [Edge.rev_len]
  rw [show -(-i - (F y).len + k) - (E x).len =
        i + ((F y).len - k - (E x).len) by omega,
      show -(-j - (F y).len + k) - (E x).len =
        j + ((F y).len - k - (E x).len) by omega]
  apply agree <;> omega

def TilingIso.reverse {a b : Nat} (h : TilingIso E F) (s : Bounded E a) (t : Bounded F b) :
    TilingIso (op E) (op F) where
  act := reflect E F h.act
  inv := reflect F E h.inv
  good p := (h.good p.reverse).reverse
  back p := (h.back p.reverse).reverse
  left := by
    intro X p
    simp only [reflect, Function.comp_apply,rev_rev,h.left p.reverse]
    exact rev_rev (op E) X
  right := by
    intro Y p
    simp only [reflect, Function.comp_apply,rev_rev,h.right p.reverse]
    exact rev_rev (op F) Y
  m := h.m+a+b
  n := h.n+b+a
  forward := h.forward.reflects s t
  backward := h.backward.reflects t s


variable {A B C : Counts d}
def transpose (A : Counts d) : Counts d := fun e => A e.rev
def reverseLetter (x : Letter A) : Letter (transpose A) := ⟨x.edge.rev,x.idx,x.ok⟩

def undoTranspose (A : Counts d) : TilingIso (op (lab (transpose A))) (lab A) :=
  TilingIso.rename (reverseLetter (A:=transpose A)) (reverseLetter (A:=A))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem column_conj (a : ∃ n, Bounded (lab A) n) (b : ∃ n, Bounded (lab B) n)
    (h : Nonempty (Conj (transpose A) (transpose B))) : Nonempty (Conj A B) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  obtain ⟨f⟩ := h
  have ha : Bounded (lab (transpose A)) u := fun x => hu (reverseLetter x)
  have hb : Bounded (lab (transpose B)) v := fun x => hv (reverseLetter x)
  exact ⟨((undoTranspose A).flip.thenIso (f.reverse ha hb)).thenIso (undoTranspose B)⟩

/-- A signed rectangle with both endpoints admissible, allowing either
sign in each position. The lists encode multiplicities. -/
structure Row (A B : Counts d) where
  src : Good A
  dst : Good B
  P : List (Edge d)
  N : List (Edge d)
  rect : Rect (P ++ N)
  disjoint : ∀ i ∈ P, i ∉ N
  algebra : ∀ j, B j = A j + sum A P j - sum A N j

theorem Row.conj (r : Row A B) : Nonempty (Conj A B) :=
  signed_conj r.src r.dst r.P r.N r.rect r.disjoint r.algebra

inductive Chain : Counts d → Counts d → Prop where
  | refl (A : Counts d) : Chain A A
  | row {A B} : Row A B → Chain A B
  | column {A B} : (∃ n, Bounded (lab A) n) → (∃ n, Bounded (lab B) n) →
      Row (transpose A) (transpose B) → Chain A B
  | step {A B} : Expands A B → Chain A B
  | back {A B} : Chain A B → Chain B A
  | trans {A B C} : Chain A B → Chain B C → Chain A C

theorem Chain.conj (h : Chain A B) : Nonempty (Conj A B) := by
  induction h with
  | refl A => exact ⟨.ident _⟩
  | row r => exact r.conj
  | column a b r => exact column_conj a b r.conj
  | step p => exact p.conj
  | back _ ih => obtain ⟨f⟩ := ih; exact ⟨f.flip⟩
  | trans _ _ ih jh =>
    obtain ⟨f⟩ := ih
    obtain ⟨g⟩ := jh
    exact ⟨f.thenIso g⟩

end SFTDimension.Rectangle
