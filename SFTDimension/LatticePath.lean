import Std

/-!
Path independence for additive characters on the graph of time-stable lattices.

In a common direct limit, a forward edge is an inclusion x ≤ y with T y ≤ x.
We work with an abstract join semilattice of stable lattices. Only preservation
of sums and T x ≤ x are needed. In particular we derive the common bound for
each finite zigzag from its edges, without assuming finite generation.

The application to signed matrix paths still requires transporting their
vertices to a common direct limit and proving that the character there
satisfies the triangle identity.
-/

namespace SFTDimension.LatticePath

universe u v

/-- The order models inclusion, and join models lattice sum. -/
structure System (L : Type u) [LE L] where
  refl : ∀ x : L, x ≤ x
  trans : ∀ {x y z : L}, x ≤ y → y ≤ z → x ≤ z
  antisymm : ∀ {x y : L}, x ≤ y → y ≤ x → x = y
  join : L → L → L
  left : ∀ x y, x ≤ join x y
  right : ∀ x y, y ≤ join x y
  lub : ∀ {x y z}, x ≤ z → y ≤ z → join x y ≤ z
  T : L → L
  stable : ∀ x, T x ≤ x
  T_join : ∀ x y, T (join x y) = join (T x) (T y)

variable {L : Type u} [LE L]

namespace System
variable (S : System L)

def Edge (x y : L) : Prop := x ≤ y ∧ S.T y ≤ x

theorem selfEdge (x : L) : S.Edge x x := ⟨S.refl x, S.stable x⟩

def power : Nat → L → L
  | 0, x => x
  | n+1, x => S.T (power n x)

def Band (D : L) (n : Nat) (x : L) : Prop := S.power n D ≤ x ∧ x ≤ D

theorem mono {x y : L} (h : x ≤ y) : S.T x ≤ S.T y := by
  have e := S.antisymm (S.lub h (S.refl y)) (S.right x y)
  have f := S.left (S.T x) (S.T y)
  rwa [← S.T_join, e] at f

theorem power_mono (n : Nat) {x y : L} (h : x ≤ y) :
    S.power n x ≤ S.power n y := by
  induction n with
  | zero => exact h
  | succ _ ih => exact S.mono ih

theorem power_le (n : Nat) (x : L) : S.power n x ≤ x := by
  induction n with
  | zero => exact S.refl _
  | succ n ih => exact S.trans (S.stable _) ih

theorem power_add (n m : Nat) (x : L) :
    S.power (n+m) x = S.power m (S.power n x) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg S.T ih

theorem power_join (n : Nat) (x y : L) :
    S.power n (S.join x y) = S.join (S.power n x) (S.power n y) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power, ih, S.T_join]

/-- At a shared vertex y, combine two bounds by adding their exponents. -/
theorem merge {D E y : L} {n m : Nat} (h : S.Band D n y) (g : S.Band E m y) :
    (∀ x, S.Band D n x → S.Band (S.join D E) (n+m) x) ∧
    (∀ x, S.Band E m x → S.Band (S.join D E) (n+m) x) := by
  constructor
  · intro x hx
    refine ⟨?_, S.trans hx.2 (S.left _ _)⟩
    rw [Nat.add_comm n m, S.power_add, S.power_join m]
    exact S.trans (S.power_mono n (S.lub (S.power_le m D) (S.trans g.1 h.2))) hx.1
  · intro x hx
    refine ⟨?_, S.trans hx.2 (S.right _ _)⟩
    rw [S.power_add, S.power_join n]
    exact S.trans (S.power_mono m (S.lub (S.trans h.1 g.2) (S.power_le n E))) hx.1

/-- Add T^n D to a vertex in the (n+1)-band. -/
def raiseTo (D : L) (n : Nat) (x : L) := S.join x (S.power n D)

theorem raise_band {D x : L} {n : Nat} (h : S.Band D (n+1) x) :
    S.Band D n (S.raiseTo D n x) :=
  ⟨S.right _ _, S.lub h.2 (S.power_le n D)⟩

theorem diagonal {D x y : L} {n : Nat} (h : S.Band D (n+1) x) (e : S.Edge x y) :
    S.Edge x (S.raiseTo D n y) := by
  refine ⟨S.trans e.1 (S.left _ _), ?_⟩
  rw [raiseTo, S.T_join]
  exact S.lub e.2 h.1

theorem raise_edge {D x y : L} {n : Nat} (h : S.Band D (n+1) x) (e : S.Edge x y) :
    S.Edge (S.raiseTo D n x) (S.raiseTo D n y) :=
  ⟨S.lub (S.trans e.1 (S.left _ _)) (S.right _ _),
   S.trans (S.diagonal h e).2 (S.left _ _)⟩

end System

/-- Finite zigzags. A reverse can be applied to an entire subpath. -/
inductive Path (S : System L) : L → L → Type u where
  | nil (x : L) : Path S x x
  | edge (x y : L) (e : S.Edge x y) : Path S x y
  | rev {x y : L} (p : Path S x y) : Path S y x
  | comp {x y z : L} (p : Path S x y) (q : Path S y z) : Path S x z

variable {S : System L} {x y z : L}

namespace Path

def All (P : L → Prop) : {x y : L} → Path S x y → Prop
  | _, _, .nil x => P x
  | _, _, .edge x y _ => P x ∧ P y
  | _, _, .rev p => All P p
  | _, _, .comp p q => All P p ∧ All P q

theorem endpoints (p : Path S x y) {P : L → Prop} (h : p.All P) :
    P x ∧ P y := by
  induction p with
  | nil _ => exact ⟨h, h⟩
  | edge _ _ _ => exact h
  | rev _ ih => exact (ih h).symm
  | comp _ _ ip iq => exact ⟨(ip h.1).1, (iq h.2).2⟩

theorem weaken (p : Path S x y) {P Q : L → Prop}
    (h : p.All P) (f : ∀ a, P a → Q a) : p.All Q := by
  induction p with
  | nil _ => exact f _ h
  | edge _ _ _ => exact ⟨f _ h.1, f _ h.2⟩
  | rev _ ih => exact ih h
  | comp _ _ ip iq => exact ⟨ip h.1, iq h.2⟩

/-- The construction uses the sum of all vertices and the number of edges. -/
theorem bounded (p : Path S x y) : ∃ D n, p.All (S.Band D n) := by
  induction p with
  | nil a => exact ⟨a, 0, S.refl _, S.refl _⟩
  | edge a b e => exact ⟨b, 1, ⟨e.2, e.1⟩, ⟨S.stable _, S.refl _⟩⟩
  | rev _ ih => exact ih
  | comp p q ip iq =>
    obtain ⟨D, n, hp⟩ := ip
    obtain ⟨E, m, hq⟩ := iq
    obtain ⟨f, g⟩ := S.merge (p.endpoints hp).2 (q.endpoints hq).1
    exact ⟨S.join D E, n+m, p.weaken hp f, q.weaken hq g⟩

end Path

variable {A : Type v} [Zero A] [Add A] [Neg A]

/-- These laws hold for any additive group, including residues modulo n.
Commutativity will not be needed. -/
structure GroupLaws (A : Type v) [Zero A] [Add A] [Neg A] : Prop where
  assoc : ∀ a b c : A, (a + b) + c = a + (b + c)
  zero_add : ∀ a : A, 0 + a = a
  neg_add : ∀ a : A, -a + a = 0
  cancel_right : ∀ {a b d : A}, a + d = b + d → a = b

/-- Only legal edges are evaluated. A triangle requires all three edges. -/
structure Character (S : System L) (A : Type v) [Zero A] [Add A] [Neg A] where
  laws : GroupLaws A
  value : L → L → A
  triangle : ∀ {x y z : L}, S.Edge x y → S.Edge y z → S.Edge x z →
    value x y + value y z = value x z

namespace Character
variable (c : Character S A)

theorem self_zero (x : L) : c.value x x = 0 := by
  have e := S.selfEdge x
  exact c.laws.cancel_right ((c.triangle e e e).trans (c.laws.zero_add _).symm)

/-- Sum along the canonical ascending chain to D. Only vertices of the
corresponding band are used in the proof. -/
def potential (D : L) : Nat → L → A
  | 0, _ => 0
  | n+1, x => c.value x (S.raiseTo D n x) + potential D n (S.raiseTo D n x)

/-- In the square x → y, X → Y, both triangular paths x → y → Y and
x → X → Y are legal. Apply the induction hypothesis to X → Y. -/
theorem potential_edge {D : L} {n : Nat} (e : S.Edge x y)
    (hx : S.Band D n x) (hy : S.Band D n y) :
    c.value x y + c.potential D n y = c.potential D n x := by
  induction n generalizing x y with
  | zero =>
    have ex : x = D := S.antisymm hx.2 hx.1
    have ey : y = D := S.antisymm hy.2 hy.1
    subst x
    subst y
    rw [c.self_zero, c.laws.zero_add]
  | succ n ih =>
    have xx := S.diagonal hx (S.selfEdge x)
    have yy := S.diagonal hy (S.selfEdge y)
    have xy := S.diagonal hx e
    have upper := S.raise_edge hx e
    have square := (c.triangle e yy xy).trans (c.triangle xx upper xy).symm
    simp only [potential]
    rw [← c.laws.assoc, square, c.laws.assoc,
      ih upper (S.raise_band hx) (S.raise_band hy)]

def sum : {x y : L} → Path S x y → A
  | _, _, .nil _ => 0
  | _, _, .edge a b _ => c.value a b
  | _, _, .rev p => -(sum p)
  | _, _, .comp p q => sum p + sum q

theorem telescope (p : Path S x y) {D : L} {n : Nat}
    (h : p.All (S.Band D n)) :
    c.sum p + c.potential D n y = c.potential D n x := by
  induction p with
  | nil _ => exact c.laws.zero_add _
  | edge _ _ e => exact c.potential_edge e h.1 h.2
  | rev p ih =>
    rw [sum, ← ih h, ← c.laws.assoc, c.laws.neg_add, c.laws.zero_add]
  | comp p q ip iq =>
    rw [sum, c.laws.assoc, iq h.2, ip h.1]

/-- Every loop in the lattice graph has zero signed sum. -/
theorem loop_zero (p : Path S x x) : c.sum p = 0 := by
  obtain ⟨D, n, h⟩ := p.bounded
  exact c.laws.cancel_right ((c.telescope p h).trans (c.laws.zero_add _).symm)

/-- The signed sum depends only on the two endpoint lattices. -/
theorem path_independent (p q : Path S x y) : c.sum p = c.sum q := by
  obtain ⟨D, n, h⟩ := (p.comp q.rev).bounded
  exact c.laws.cancel_right ((c.telescope p h.1).trans (c.telescope q h.2).symm)

end Character
end SFTDimension.LatticePath
