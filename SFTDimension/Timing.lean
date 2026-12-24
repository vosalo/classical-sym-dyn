import SFTDimension.Unmarked

/-!
## Moving the cuts in a weighted graph

For a tile x move its starting time forward by m x. For an admissible
adjacent pair x,y the new length of x must compensate for the difference
in the two offsets. The letter streams then give mutually inverse block
codes at unit time. No uniform bound on the lengths of the tiles is
needed. The bound on the offsets gives the coding radii.
-/

namespace SFTDimension.Rectangle
variable {d : Nat} {α : Type} {E F : α → Edge d}

structure Timing (E F : α → Edge d) where
  m : α → Int
  radius : Nat
  bound : ∀ x, -(radius : Int) ≤ m x ∧ m x ≤ radius
  adj : ∀ x y, (E x).dst = (E y).src ↔ (F x).dst = (F y).src
  len : ∀ x y, (E x).dst = (E y).src →
    (F x).len = (E x).len + m y - m x

namespace Timing
variable (h : Timing E F) {X : Starts α}

/-- Transport the time of each letter, preserving its name. -/
def act (X : Starts α) : Starts α := fun i x => X (i-h.m x) x

def flip : Timing F E where
  m x := -h.m x
  radius := h.radius
  bound x := by have := h.bound x; omega
  adj x y := (h.adj x y).symm
  len x y g := by
    have := h.len x y ((h.adj x y).mpr g)
    omega

theorem window : Window h.radius h.act := by
  intro X Y i j eq x
  have := h.bound x
  exact eq (-h.m x) (by omega) (by omega) x

theorem undo (X : Starts α) : h.flip.act (h.act X) = X := by
  funext i x
  unfold act flip
  dsimp only
  rw [show i - -h.m x - h.m x = i by omega]

/-- Every tile separates later tiles by at least its full transported
length. Equality can occur only for a pair of legal neighbours. -/
theorem ordered (p : Tiled E X) {i j : Int} {x y : α}
    (a : X i x) (b : X j y) (lt : i < j) :
    i + h.m x + (F x).len ≤ j + h.m y ∧
    (i + h.m x + (F x).len = j + h.m y → (F x).dst = (F y).src) := by
  suffices aux : ∀ (n : Nat) (k : Int) (z : α), X k z → k < j → j-k ≤ n →
      k + h.m z + (F z).len ≤ j + h.m y ∧
      (k + h.m z + (F z).len = j + h.m y → (F z).dst = (F y).src) from
    aux (j-i).toNat i x a lt (by omega)
  intro n
  induction n with
  | zero => intro k z _ _ _; omega
  | succ n ih =>
    intro k z g kj gap
    have end_le : k + (E z).len ≤ j := by
      have := (E y).pos
      rcases p.sep g b with e | e | e <;> omega
    rcases (show k + (E z).len = j ∨ k + (E z).len < j by omega) with e | e
    · have join := p.join g b e
      exact ⟨by have := h.len z y join; omega,fun _ => (h.adj z y).mp join⟩
    · obtain ⟨w,c,join⟩ := p.next g
      have := (E z).pos
      have := (F w).pos
      have := (ih _ _ c e (by omega)).1
      have := h.len z w join
      exact ⟨by omega,by intro; exfalso; omega⟩

theorem cover (p : Tiled E X) (t : Int) :
    ∃ i x, h.act X i x ∧ i ≤ t ∧ t < i + (F x).len := by
  obtain ⟨j,y,g,lo,_⟩ := p.cover (t-h.radius)
  have := h.bound y
  have aux : ∀ (n : Nat) (k : Int) (z : α), X k z → k + h.m z ≤ t →
      t - (k + h.m z) ≤ n →
      ∃ i x, h.act X i x ∧ i ≤ t ∧ t < i + (F x).len := by
    intro n
    induction n with
    | zero =>
      intro k z a low gap
      have := (F z).pos
      exact ⟨k+h.m z,z,by simpa [act] using a,low,by omega⟩
    | succ n ih =>
      intro k z a low gap
      by_cases last : t < k + h.m z + (F z).len
      · exact ⟨k+h.m z,z,by simpa [act] using a,low,last⟩
      obtain ⟨w,c,join⟩ := p.next a
      have := h.len z w join
      have := (F z).pos
      exact ih _ _ c (by omega) (by omega)
  exact aux (t - (j + h.m y)).toNat j y g (by omega) (by omega)

theorem good (p : Tiled E X) : Tiled F (h.act X) where
  cover := h.cover p
  sep := by
    intro i x j y a b
    change X (i-h.m x) x at a
    change X (j-h.m y) y at b
    rcases p.sep a b with ⟨eq,rfl⟩ | le | le
    · exact .inl ⟨by omega,rfl⟩
    · have := (E x).pos
      have := (h.ordered p a b (by omega)).1
      exact .inr (.inl (by omega))
    · have := (E y).pos
      have := (h.ordered p b a (by omega)).1
      exact .inr (.inr (by omega))
  join := by
    intro i x j y a b e
    change X (i-h.m x) x at a
    change X (j-h.m y) y at b
    have := (F x).pos
    rcases p.sep a b with ⟨eq,rfl⟩ | le | le
    · exfalso; omega
    · have := (E x).pos
      exact (h.ordered p a b (by omega)).2 (by omega)
    · have := (E y).pos
      have := (F y).pos
      have := (h.ordered p b a (by omega)).1
      exfalso; omega

def iso : TilingIso E F where
  act := h.act
  inv := h.flip.act
  good := h.good
  back := h.flip.good
  left := fun _ => h.undo _
  right := by
    intro X _
    funext i x
    unfold act flip
    dsimp only
    rw [show i - h.m x - -h.m x = i by omega]
  m := h.radius
  n := h.radius
  forward := h.window
  backward := h.flip.window

/-- Recut specified vertices by a bounded integer potential. -/
def ofVertex (u : Fin d → Int) (r : Nat) (hu : ∀ i, -(r:Int) ≤ u i ∧ u i ≤ r)
    (hs : ∀ x, (F x).src = (E x).src) (ht : ∀ x, (F x).dst = (E x).dst)
    (hl : ∀ x, (F x).len = (E x).len + u (E x).dst - u (E x).src) :
    Timing E F where
  m x := u (E x).src
  radius := r
  bound x := hu _
  adj x y := by rw [ht,hs]
  len x y xy := by rw [hl,xy]

/-- At every old start there is a start of the same letter exactly at
its prescribed offset. This holds for arbitrary streams of starts. -/
theorem iso_at (X : Starts α) (i : Int) (x : α) :
    h.iso.act X (i+h.m x) x ↔ X i x := by
  change X (i + h.m x - h.m x) x ↔ _
  rw [show i + h.m x - h.m x = i by omega]

end Timing
end SFTDimension.Rectangle
