import SFTDimension.Unmarked

/-!
A weighted outsplit records on each edge the copy selected by the
following edge. Projection forgets this information at the very same
start time. Only copies that can occur as sources need a lifting rule.
-/

namespace SFTDimension.Rectangle
variable {d : Nat} {α β : Type} {E : α → Edge d} {F : β → Edge d}

/-- A lift of an old edge is determined by the source copy of the
next edge. The vertices of both graphs use the same ambient index type,
which may include unused vertices. -/
structure Outsplit (E : α → Edge d) (F : β → Edge d) where
  proj : β → α
  copy : α → Fin d
  src : ∀ b, (F b).src = copy (proj b)
  len : ∀ b, (F b).len = (E (proj b)).len
  compatible : ∀ {b a'}, (F b).dst = copy a' → (E (proj b)).dst = (E a').src
  lift : ∀ {a a'}, (E a).dst = (E a').src → ∃ b, proj b = a ∧ (F b).dst = copy a'
  unique : ∀ {b c a'}, proj b = proj c → (F b).dst = copy a' → (F c).dst = copy a' → b = c
  bound : Nat
  bounded : Bounded E bound

namespace Outsplit

variable (h : Outsplit E F)

/-- Read the projected edge now and its successor at the next start. -/
def act (X : Starts α) : Starts β := fun i b =>
  X i (h.proj b) ∧ ∃ a', X (i + (F b).len) a' ∧ (F b).dst = h.copy a'

/-- The inverse is a letter projection, including blanks. -/
def inv (Y : Starts β) : Starts α := fun i a =>
  ∃ b, Y i b ∧ h.proj b = a

private theorem same_start {X : Starts α} (p : Tiled E X) {i x y}
    (hx : X i x) (hy : X i y) : x = y := by
  rcases p.sep hx hy with ⟨_,e⟩|u|u
  · exact e
  · have := (E x).pos
    omega
  · have := (E y).pos
    omega

theorem lift_start {X : Starts α} (p : Tiled E X) {i a} (ha : X i a) :
    h.inv (h.act X) i a := by
  obtain ⟨a',ha',join⟩ := p.next ha
  obtain ⟨b,hb,hb'⟩ := h.lift join
  refine ⟨b,⟨by rwa [hb],a',?_,hb'⟩,hb⟩
  rwa [h.len,hb]

theorem target {X : Starts α} (p : Tiled E X) {i j b a'}
    (hb : h.act X i b) (ha' : X j a') (e : i + (F b).len = j) :
    (F b).dst = h.copy a' := by
  obtain ⟨a,ha,eq⟩ := hb.2
  rw [e] at ha
  exact eq.trans (congrArg h.copy (same_start p ha ha'))

theorem good {X : Starts α} (p : Tiled E X) : Tiled F (h.act X) where
  cover t := by
    obtain ⟨i,a,ha,lo,hi⟩ := p.cover t
    obtain ⟨b,hb,e⟩ := h.lift_start p ha
    exact ⟨i,b,hb,lo,by rwa [h.len,e]⟩
  sep := by
    intro i b j c hb hc
    rcases p.sep hb.1 hc.1 with ⟨rfl,e⟩|u|u
    · obtain ⟨a',ha',dst⟩ := hc.2
      have l : i + (F b).len = i + (F c).len := by rw [h.len,h.len,e]
      exact .inl ⟨rfl,h.unique e (h.target p hb ha' l) dst⟩
    · exact .inr (.inl (by rwa [h.len]))
    · exact .inr (.inr (by rwa [h.len]))
  join := by
    intro i b j c hb hc e
    exact (h.target p hb hc.1 e).trans (h.src c).symm

theorem back {Y : Starts β} (p : Tiled F Y) : Tiled E (h.inv Y) where
  cover t := by
    obtain ⟨i,b,hb,lo,hi⟩ := p.cover t
    exact ⟨i,h.proj b,⟨b,hb,rfl⟩,lo,by rwa [← h.len]⟩
  sep := by
    rintro i _ j _ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
    rw [← h.len,← h.len]
    rcases p.sep hb hc with ⟨rfl,rfl⟩|u|u
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inl u)
    · exact .inr (.inr u)
  join := by
    rintro i _ j _ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩ e
    rw [← h.len] at e
    exact h.compatible ((p.join hb hc e).trans (h.src c))

theorem left {X : Starts α} (p : Tiled E X) : h.inv (h.act X) = X := by
  funext i a
  apply propext
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact hb.1
  · exact h.lift_start p

theorem right {Y : Starts β} (p : Tiled F Y) : h.act (h.inv Y) = Y := by
  funext i b
  apply propext
  constructor
  · rintro ⟨⟨c,hc,e⟩,_,⟨z,hz,rfl⟩,dst⟩
    have l : i + (F c).len = i + (F b).len := by rw [h.len,h.len,e]
    have eq := h.unique e ((p.join hc hz l).trans (h.src z)) dst
    rwa [← eq]
  · intro hb
    obtain ⟨c,hc,e⟩ := p.next hb
    exact ⟨⟨b,hb,rfl⟩,h.proj c,⟨c,hc,rfl⟩,e.trans (h.src c)⟩

theorem forward : Window h.bound h.act := by
  intro X Y i j agree b
  have zero : ∀ a, X i a ↔ Y j a := by
    simpa using agree 0 (by omega) (by omega)
  have length : (F b).len ≤ h.bound := by rw [h.len]; exact h.bounded _
  have pos := (F b).pos
  have next := agree (F b).len (by omega) length
  simp only [act,zero,next]

theorem backward : Window 0 h.inv := by
  intro X Y i j agree a
  have zero : ∀ b, X i b ↔ Y j b := by
    simpa using agree 0 (by omega) (by omega)
  simp only [inv,zero]

/-- The outsplit preserves all physical start times. Forward anticipation
is bounded by one old edge duration and the inverse has radius zero. -/
def iso : TilingIso E F where
  act := h.act
  inv := h.inv
  good := h.good
  back := h.back
  left := h.left
  right := h.right
  m := h.bound
  n := 0
  forward := h.forward
  backward := h.backward

end Outsplit
end SFTDimension.Rectangle
