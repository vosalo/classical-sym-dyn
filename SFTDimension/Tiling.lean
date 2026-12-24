import SFTDimension.Labels

/-!
The unit of time is fixed. A weighted letter at i of length l covers
the integer times i through i+l-1. Equivalently its start is recorded at
i and the following l-1 sites are blank. This presentation avoids having
to choose names for the private subdivision vertices. For finite weighted
graphs the alphabet used here (letters plus blank) is finite.
-/
namespace SFTDimension.Rectangle
variable {d : Nat} {α β γ : Type} {E : α → Edge d} {F : β → Edge d} {G : γ → Edge d}

def Edge.len (e : Edge d) : Int := e.extra + (1:Int)
theorem Edge.pos (e : Edge d) : 0 < e.len := by unfold len; omega

abbrev Starts (α : Type) := Int → α → Prop
structure Tiled (E : α → Edge d) (X : Starts α) : Prop where
  cover : ∀ t, ∃ i x, X i x ∧ i ≤ t ∧ t < i + (E x).len
  sep : ∀ {i x j y}, X i x → X j y →
    (i = j ∧ x = y) ∨ i + (E x).len ≤ j ∨ j + (E y).len ≤ i
  join : ∀ {i x j y}, X i x → X j y → i + (E x).len = j → (E x).dst = (E y).src

theorem Tiled.next {X : Starts α} (p : Tiled E X) {i x} (h : X i x) :
    ∃ y, X (i + (E x).len) y ∧ (E x).dst = (E y).src := by
  obtain ⟨j,y,g,lo,hi⟩ := p.cover (i + (E x).len)
  have := (E x).pos
  rcases p.sep h g with ⟨rfl,rfl⟩|u|u
  · omega
  · have eq : i + (E x).len = j := by omega
    exact ⟨y,eq.symm ▸ g,p.join h g eq⟩
  · omega

def Window (r : Nat) (f : Starts α → Starts β) :=
  ∀ (X Y : Starts α) (i j : Int),
    (∀ k : Int, -(r:Int) ≤ k → k ≤ r → ∀ x, X (i+k) x ↔ Y (j+k) x) →
    ∀ b, f X i b ↔ f Y j b

theorem Window.comp {r s} {f : Starts α → Starts β} {g : Starts β → Starts γ}
    (a : Window r f) (b : Window s g) : Window (r+s) (g ∘ f) := by
  intro X Y i j h
  apply b
  intro k hk ku
  apply a
  intro l hl lu
  rw [Int.add_assoc,Int.add_assoc]
  exact h _ (by omega) (by omega)

structure TilingIso (E : α → Edge d) (F : β → Edge d) where
  act : Starts α → Starts β
  inv : Starts β → Starts α
  good : ∀ {X}, Tiled E X → Tiled F (act X)
  back : ∀ {Y}, Tiled F Y → Tiled E (inv Y)
  left : ∀ {X}, Tiled E X → inv (act X) = X
  right : ∀ {Y}, Tiled F Y → act (inv Y) = Y
  m : Nat
  n : Nat
  forward : Window m act
  backward : Window n inv


def TilingIso.ident (E : α → Edge d) : TilingIso E E :=
  let loc : Window 0 (@id (Starts α)) := by
    intro X Y i j h; simpa using h 0 (by omega) (by omega)
  ⟨id,id,fun p => p,fun p => p,fun _ => rfl,fun _ => rfl,0,0,loc,loc⟩

def TilingIso.flip (f : TilingIso E F) : TilingIso F E :=
  ⟨f.inv,f.act,f.back,f.good,f.right,f.left,f.n,f.m,f.backward,f.forward⟩

def TilingIso.thenIso (f : TilingIso E F) (g : TilingIso F G) : TilingIso E G :=
  ⟨g.act ∘ f.act,f.inv ∘ g.inv,fun p => g.good (f.good p),fun p => f.back (g.back p),
   by intro X p; simp only [Function.comp_apply,g.left (f.good p),f.left p],
   by intro Y p; simp only [Function.comp_apply,f.right (g.back p),g.right p],
   f.m+g.m,g.n+f.n,f.forward.comp g.forward,g.backward.comp f.backward⟩

theorem Tiled.relabel {X : Starts α} (v : Tiled E X) (f : β → α)
    (inj : Function.Injective f) (sur : Function.Surjective f) (eq : ∀ y, E (f y) = F y) :
    Tiled F (fun i y => X i (f y)) where
  cover t := by
    obtain ⟨i,x,h,l,u⟩ := v.cover t
    obtain ⟨y,rfl⟩ := sur x
    exact ⟨i,y,h,l,by rwa [← eq]⟩
  sep := by
    intro i x j y h g
    rw [← eq,← eq]
    rcases v.sep h g with ⟨rfl,e⟩|p|p
    · exact .inl ⟨rfl,inj e⟩
    · exact .inr (.inl p)
    · exact .inr (.inr p)
  join := by
    intro i x j y h g e
    rw [← eq] at e
    rw [← eq,← eq]
    exact v.join h g e

def TilingIso.rename (f : α → β) (g : β → α) (l : ∀ x, g (f x) = x)
    (r : ∀ y, f (g y) = y) (eq : ∀ x, F (f x) = E x) : TilingIso E F where
  act X i y := X i (g y)
  inv Y i x := Y i (f x)
  good p := p.relabel g (fun x y h => by simpa [r] using congrArg f h)
    (fun x => ⟨f x,l x⟩) (fun y => by rw [← eq,r])
  back p := p.relabel f (fun x y h => by simpa [l] using congrArg g h)
    (fun y => ⟨g y,r y⟩) eq
  left := by intro X _; funext i x; simp [l]
  right := by intro Y _; funext i y; simp [r]
  m := 0
  n := 0
  forward := by intro X Y i j h b; simpa using h 0 (by omega) (by omega) (g b)
  backward := by intro X Y i j h b; simpa using h 0 (by omega) (by omega) (f b)

end SFTDimension.Rectangle
