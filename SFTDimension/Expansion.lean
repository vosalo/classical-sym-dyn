import SFTDimension.Tiling

/-! Legal expansions as genuine conjugacies of weighted edge tilings.
No summability, K-theory or character hypotheses are used here. -/
namespace SFTDimension.Rectangle
variable {d : Nat} {A B : Counts d}
abbrev lab (A : Counts d) := @Letter.edge d A
abbrev bLab {A : Counts d} (c : Letter A) := @Bundle.edge d A c
abbrev Words (A : Counts d) := Starts (Letter A)
abbrev Conj (A B : Counts d) := TilingIso (lab A) (lab B)

theorem Tiled.maximal {α : Type} {E : α → Edge d} {X Y : Starts α}
    (p : Tiled E X) (q : Tiled E Y) (h : ∀ i x, X i x → Y i x) : Y = X := by
  funext i x; apply propext
  refine ⟨fun g => ?_,h i x⟩
  obtain ⟨j,y,f,l,u⟩ := p.cover i
  have := (E x).pos
  rcases q.sep g (h j y f) with ⟨rfl,rfl⟩|t|t
  · exact f
  · omega
  · omega

namespace Merge
variable {c : Letter A} {X : Words A} {Y : Starts (Bundle c)}

theorem plen (c y : Letter A) (h : c.edge.dst = y.edge.src) :
    (bLab c (.pair y h)).len = c.edge.len + y.edge.len := by
  simp only [bLab,Bundle.edge,Edge.len,Int.natCast_add]; omega

/-- Suppress the second start in each c,y pair. -/
def pack (c : Letter A) (X : Words A) (i : Int) : Bundle c → Prop
  | .single x _ => X i x ∧ ¬ X (i - c.edge.len) c
  | .pair y _ => X i c ∧ X (i + c.edge.len) y

def unpack (c : Letter A) (Y : Starts (Bundle c)) (i : Int) (x : Letter A) : Prop :=
  (∃ h, Y i (.single x h)) ∨
  (x = c ∧ ∃ y h, Y i (.pair y h)) ∨
  (∃ h, Y (i - c.edge.len) (.pair x h))

theorem pack_local (c : Letter A) : Window (c.edge.extra+1) (pack c) := by
  intro X Y i j h b
  have h0 := h 0 (by omega) (by omega)
  simp only [Int.add_zero] at h0
  have hu := h c.edge.len (by unfold Edge.len; omega) (by unfold Edge.len; omega)
  have hl := h (-c.edge.len) (by unfold Edge.len; omega) (by unfold Edge.len; omega)
  cases b <;> simp only [pack,Int.sub_eq_add_neg,h0,hu,hl]

theorem unpack_local (c : Letter A) : Window (c.edge.extra+1) (unpack c) := by
  intro X Y i j h x
  have h0 := h 0 (by omega) (by omega)
  simp only [Int.add_zero] at h0
  have hl := h (-c.edge.len) (by unfold Edge.len; omega) (by unfold Edge.len; omega)
  simp only [unpack,Int.sub_eq_add_neg,h0,hl]

theorem left (c : Letter A) (p : Tiled (lab A) X) : unpack c (pack c X) = X := by
  funext i x; apply propext
  constructor
  · rintro (⟨h,g,_⟩|⟨rfl,_,_,g,_⟩|⟨_,_,g⟩)
    · exact g
    · exact g
    · simpa using g
  · intro g
    by_cases hx : x = c
    · subst x
      obtain ⟨y,f,h⟩ := p.next g
      exact .inr (.inl ⟨rfl,y,h,g,f⟩)
    by_cases b : X (i - c.edge.len) c
    · exact .inr (.inr ⟨p.join b g (by simp [lab]),b,by simpa⟩)
    · exact .inl ⟨hx,g,b⟩


theorem unique {α} {E : α → Edge d} {Z : Starts α} (p : Tiled E Z)
    {i x y} (h : Z i x) (g : Z i y) : x = y := by
  have := (E x).pos
  have := (E y).pos
  rcases p.sep h g with ⟨_,rfl⟩|u|u
  · rfl
  · omega
  · omega

theorem before {α} {E : α → Edge d} {Z : Starts α} (p : Tiled E Z)
    {i j x y} (h : Z i x) (g : Z j y) (lt : i < j) : i + (E x).len ≤ j := by
  have := (E y).pos
  rcases p.sep h g with ⟨e,_⟩|u|u <;> omega

variable {i j : Int} {b b' : Bundle c}

theorem head (h : pack c X i b) :
    ∃ x, X i x ∧ x.edge.src = b.edge.src := by
  cases b with
  | single x _ => exact ⟨x,h.1,rfl⟩
  | pair y _ => exact ⟨c,h.1,rfl⟩

theorem eq_start (p : Tiled (lab A) X) (h : pack c X i b) (g : pack c X i b') :
    b = b' := by
  cases b with
  | single x ne =>
    cases b' with
    | single y _ => have := unique p h.1 g.1; subst y; rfl
    | pair y _ => exact absurd (unique p h.1 g.1) ne
  | pair x _ =>
    cases b' with
    | single y ne => exact absurd (unique p g.1 h.1) ne
    | pair y _ => have := unique p h.2 g.2; subst y; rfl

theorem span (p : Tiled (lab A) X) (ne : c.edge.src ≠ c.edge.dst)
    (h : pack c X i b) (g : pack c X j b') (lt : i < j) : i + b.edge.len ≤ j := by
  obtain ⟨y,f,_⟩ := head g
  cases b with
  | single x _ => exact before p h.1 f lt
  | pair x _ =>
    have u : i + c.edge.len ≤ j := before p h.1 f lt
    have r : i + c.edge.len ≠ j := by
      intro e
      cases b' with
      | single y _ =>
        exact g.2 (by rw [show j - c.edge.len = i by omega]; exact h.1)
      | pair y _ => exact ne (p.join h.1 g.1 e).symm
    rw [show (Bundle.pair (c:=c) x _).edge.len = _ from plen c x _, ← Int.add_assoc]
    exact before p h.2 f (by omega)

theorem good (p : Tiled (lab A) X) (ne : c.edge.src ≠ c.edge.dst) :
    Tiled (bLab c) (pack c X) where
  cover t := by
    obtain ⟨i,x,h,l,u⟩ := p.cover t
    change t < i + x.edge.len at u
    rw [← left c p] at h
    rcases h with ⟨e,h⟩|⟨rfl,y,e,h⟩|⟨e,h⟩
    · exact ⟨i,_,h,l,u⟩
    · have := y.edge.pos
      exact ⟨i,_,h,l,by rw [plen]; omega⟩
    · have := c.edge.pos
      exact ⟨_,_,h,by omega,by rw [plen]; omega⟩
  sep := by
    intro i b j r h g
    by_cases e : i = j
    · subst j; exact .inl ⟨rfl,eq_start p h g⟩
    by_cases u : i < j
    · exact .inr (.inl (span p ne h g u))
    · exact .inr (.inr (span p ne g h (by omega)))
  join := by
    intro i b j r h g e
    obtain ⟨y,f,s⟩ := head g
    refine Eq.trans ?_ s
    cases b with
    | single x _ => exact p.join h.1 f e
    | pair x _ =>
      rw [plen,← Int.add_assoc] at e
      exact p.join h.2 f e


/-- The subtiles of a specific tile at a specified starting time. -/
inductive Piece {c : Letter A} (i : Int) : Bundle c → Int → Letter A → Prop where
  | one x h : Piece i (.single x h) i x
  | first y h : Piece i (.pair y h) i c
  | last y h : Piece i (.pair y h) (i+c.edge.len) y

variable {s t : Int} {x y : Letter A}

theorem parent (h : unpack c Y i x) : ∃ s b, Y s b ∧ Piece s b i x := by
  rcases h with ⟨e,g⟩|⟨rfl,z,e,g⟩|⟨e,g⟩
  · exact ⟨_,_,g,.one x e⟩
  · exact ⟨_,_,g,.first z e⟩
  · exact ⟨_,_,g,by simpa using (Piece.last (c:=c) (i:=i-c.edge.len) x e)⟩

theorem Piece.bounds (h : Piece s b i x) :
    s ≤ i ∧ i + x.edge.len ≤ s + (bLab c b).len := by
  cases h with
  | one => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | first z _ => have := z.edge.pos; rw [plen]; omega
  | last => have := c.edge.pos; rw [plen]; omega

theorem Piece.start (h : Piece s b i x) (e : s = i) : b.edge.src = x.edge.src := by
  cases h <;> first | rfl | (have := c.edge.pos; omega)

theorem Piece.finish (h : Piece s b i x) (e : i + x.edge.len = s + (bLab c b).len) :
    x.edge.dst = b.edge.dst := by
  cases h with
  | one => rfl
  | first z _ => have := z.edge.pos; rw [plen] at e; omega
  | last => rfl

theorem back (p : Tiled (bLab c) Y) : Tiled (lab A) (unpack c Y) where
  cover t := by
    obtain ⟨i,b,h,l,u⟩ := p.cover t
    cases b with
    | single x ne => exact ⟨i,x,.inl ⟨ne,h⟩,l,u⟩
    | pair y e =>
      rw [plen] at u
      by_cases r : t < i + c.edge.len
      · exact ⟨i,c,.inr (.inl ⟨rfl,_,e,h⟩),l,r⟩
      · refine ⟨i+c.edge.len,y,.inr (.inr ⟨e,by simpa⟩),by omega,?_⟩
        rwa [Int.add_assoc]
  sep := by
    intro i x j y h g
    obtain ⟨s,b,f,a⟩ := parent h
    obtain ⟨t,z,q,r⟩ := parent g
    have := a.bounds
    have := r.bounds
    change (i = j ∧ x = y) ∨ i + x.edge.len ≤ j ∨ j + y.edge.len ≤ i
    rcases p.sep f q with ⟨rfl,rfl⟩|u|u
    · cases a <;> cases r <;> first | exact .inl ⟨rfl,rfl⟩ | omega
    · right; omega
    · right; omega
  join := by
    intro i x j y h g e
    change i + x.edge.len = j at e
    obtain ⟨s,b,f,a⟩ := parent h
    obtain ⟨t,z,q,r⟩ := parent g
    have := a.bounds
    have := r.bounds
    have := x.edge.pos
    have := y.edge.pos
    rcases p.sep f q with ⟨rfl,rfl⟩|u|u
    · cases a <;> cases r <;> first | assumption | omega
    · exact (a.finish (by omega)).trans ((p.join f q (by omega)).trans (r.start (by omega)))
    · omega


theorem right (p : Tiled (bLab c) Y) (ne : c.edge.src ≠ c.edge.dst) :
    pack c (unpack c Y) = Y := by
  apply p.maximal (good (back p) ne)
  intro i b h
  cases b with
  | single x nx =>
    refine ⟨.inl ⟨nx,h⟩,?_⟩
    rintro (⟨he,_⟩|⟨_,y,eq,f⟩|⟨he,_⟩)
    · exact he rfl
    · have := c.edge.pos
      have u := before p f h (by omega)
      rw [plen] at u
      have := y.edge.pos
      omega
    · exact ne he.symm
  | pair y e =>
    exact ⟨.inr (.inl ⟨rfl,y,e,h⟩),.inr (.inr ⟨e,by simpa⟩)⟩

def recode (c : Letter A) (ne : c.edge.src ≠ c.edge.dst) :
    TilingIso (lab A) (bLab c) :=
  ⟨pack c,unpack c,fun p => good p ne,fun p => back p,
    fun p => left c p,fun p => right p ne,
    c.edge.extra+1,c.edge.extra+1,pack_local c,unpack_local c⟩

/-- Both radii are the length of the chosen edge in the original time. -/
def elementary (a : Good A) (c : Letter A) (ne : c.edge.src ≠ c.edge.dst) :
    Conj A (changed c) :=
  (recode c ne).thenIso
    (TilingIso.rename (encode a) (decode c) (decode_encode a) (encode_decode a c)
      (encode_edge a))

end Merge

theorem Expands.conj (p : Expands A B) : Nonempty (Conj A B) := by
  induction p with
  | done h => exact ⟨TilingIso.ident _⟩
  | step i ok ne has _ ih =>
    obtain ⟨f⟩ := ih
    let c : Letter _ := ⟨i,0,has⟩
    exact ⟨(Merge.elementary ok c ne).thenIso f⟩

/-- Signed rectangular row combination between two nonnegative weighted
graphs. Intermediate moves are scheduled, labelled, and realized in both
directions on bi-infinite streams, without changing the clock. -/
theorem signed_conj (ha : Good A) (hb : Good B) (P N : List (Edge d))
    (rect : Rect (P ++ N)) (disjoint : ∀ i ∈ P, i ∉ N)
    (algebra : ∀ j, B j = A j + sum A P j - sum A N j) :
    Nonempty (Conj A B) := by
  obtain ⟨_,_,p,q⟩ := signed_rectangle ha hb P N rect disjoint algebra
  obtain ⟨f⟩ := p.conj
  obtain ⟨g⟩ := q.conj
  exact ⟨f.thenIso g.flip⟩

end SFTDimension.Rectangle
