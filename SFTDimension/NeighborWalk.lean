import SFTDimension.Whitehead
import SFTDimension.LatticePath

/-!
# Neighbor walks between lattices with equal localization

Write z for the time endomorphism of an ambient additive group. The chosen
operators are arbitrary additive maps commuting with z, for example the
action of an integral basis of an order. We use finitely generated additive
subgroups stable under these operators and z. Neither freeness nor the
invertibility of z on the ambient group is needed here.

An edge D → E means D ⊆ E and zE ⊆ D. We construct a finite walk between
two given lattices exactly when their saturations by powers of z agree.
-/

namespace SFTDimension.NeighborWalk

open Whitehead LatticePath Lean.Grind AddCommMonoid AddCommGroup
variable {V : Space} {ι : Type}

/-- An additive subgroup in the common ambient group. -/
structure Subgroup (V : Space) where
  mem : V → Prop
  zero : mem 0
  add : ∀ {x y}, mem x → mem y → mem (x+y)
  neg : ∀ {x}, mem x → mem (-x)

namespace Subgroup

/-- Finite generation in terms of the least additive subgroup containing
a finite list of elements. Operators play no role in this definition. -/
def FG (D : Subgroup V) : Prop :=
  ∃ l : List V, (∀ x ∈ l, D.mem x) ∧
    ∀ B : Subgroup V, (∀ x ∈ l, B.mem x) → ∀ ⦃x⦄, D.mem x → B.mem x

def pre (D : Subgroup V) (f : Hom V V) : Subgroup V where
  mem x := D.mem (f x)
  zero := by rw [f.zero]; exact D.zero
  add := by intro x y a b; rw [f.add]; exact D.add a b
  neg := by intro x a; rw [f.neg]; exact D.neg a

def image (D : Subgroup V) (f : Hom V V) : Subgroup V where
  mem x := ∃ y, D.mem y ∧ f y = x
  zero := ⟨0,D.zero,f.zero⟩
  add := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,D.add hx hy,f.add _ _⟩
  neg := by rintro _ ⟨x,hx,rfl⟩; exact ⟨_,D.neg hx,f.neg _⟩

theorem FG.image {D : Subgroup V} (h : D.FG) (f : Hom V V) : (D.image f).FG := by
  obtain ⟨l,a,b⟩ := h
  refine ⟨l.map f,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,a y hy,rfl⟩
  · rintro B k _ ⟨y,hy,rfl⟩
    exact b (B.pre f) (fun u hu => k _ (List.mem_map.mpr ⟨u,hu,rfl⟩)) hy

def sum (D E : Subgroup V) : Subgroup V where
  mem z := ∃ x y, D.mem x ∧ E.mem y ∧ x+y=z
  zero := ⟨_,_,D.zero,E.zero,zero_add _⟩
  add := by
    rintro _ _ ⟨x,y,hx,hy,rfl⟩ ⟨u,v,hu,hv,rfl⟩
    exact ⟨_,_,D.add hx hu,E.add hy hv,by rw [add_assoc,add_assoc x y,add_left_comm u]⟩
  neg := by
    rintro _ ⟨x,y,hx,hy,rfl⟩
    exact ⟨_,_,D.neg hx,E.neg hy,(neg_add x y).symm⟩

theorem left {D : Subgroup V} (E : Subgroup V) {x} (hx : D.mem x) : (D.sum E).mem x :=
  ⟨_,_,hx,E.zero,add_zero _⟩

theorem right (D : Subgroup V) {E : Subgroup V} {x} (hx : E.mem x) : (D.sum E).mem x :=
  ⟨_,_,D.zero,hx,zero_add _⟩

theorem FG.sum {D E : Subgroup V} (h : D.FG) (g : E.FG) : (D.sum E).FG := by
  obtain ⟨l,a,b⟩ := h
  obtain ⟨r,c,d⟩ := g
  refine ⟨l++r,?_,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun k => left E (a x k)) (fun k => right D (c x k))
  · rintro B k _ ⟨x,y,hx,hy,rfl⟩
    exact B.add (b B (fun u hu => k _ (List.mem_append.mpr (.inl hu))) hx)
      (d B (fun u hu => k _ (List.mem_append.mpr (.inr hu))) hy)

end Subgroup

structure Lattice (act : ι → Hom V V) extends Subgroup V where
  fg : toSubgroup.FG
  stable : ∀ {x}, mem x → mem (V.t x)
  invariant : ∀ i {x}, mem x → mem (act i x)

namespace Lattice
variable {act : ι → Hom V V}

instance : LE (Lattice act) := ⟨fun D E => ∀ ⦃x⦄, D.mem x → E.mem x⟩

theorem ext {D E : Lattice act} (a : D ≤ E) (b : E ≤ D) : D = E := by
  have eq : D.mem = E.mem := funext fun _ => propext ⟨fun h => a h,fun h => b h⟩
  cases D with | mk D _ _ _ =>
    cases E with | mk E _ _ _ =>
      cases D; cases E; simp only at eq; cases eq; rfl

def join (D E : Lattice act) : Lattice act where
  toSubgroup := D.toSubgroup.sum E.toSubgroup
  fg := D.fg.sum E.fg
  stable := by
    rintro _ ⟨x,y,hx,hy,rfl⟩
    exact ⟨_,_,D.stable hx,E.stable hy,(V.t_add _ _).symm⟩
  invariant := by
    rintro i _ ⟨x,y,hx,hy,rfl⟩
    exact ⟨_,_,D.invariant i hx,E.invariant i hy,((act i).add _ _).symm⟩

def shift (D : Lattice act) : Lattice act where
  toSubgroup := D.toSubgroup.image V.tMap
  fg := D.fg.image V.tMap
  stable := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,D.stable hx,rfl⟩
  invariant := by
    rintro i _ ⟨x,hx,rfl⟩
    exact ⟨_,D.invariant i hx,((act i).time _).symm⟩

def system (act : ι → Hom V V) : System (Lattice act) where
  refl _ _ h := h
  trans u v _ h := v (u h)
  antisymm := ext
  join := join
  left _ _ _ h := Subgroup.left _ h
  right _ _ _ h := Subgroup.right _ h
  lub := by
    rintro _ _ C u v _ ⟨x,y,hx,hy,rfl⟩
    exact C.add (u hx) (v hy)
  T := shift
  stable := by rintro D _ ⟨x,hx,rfl⟩; exact D.stable hx
  T_join := by
    intro D E
    apply ext
    · rintro _ ⟨_,⟨x,y,hx,hy,rfl⟩,rfl⟩
      exact ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,(V.t_add _ _).symm⟩
    · rintro _ ⟨_,_,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨x,y,hx,hy,rfl⟩,V.t_add _ _⟩

theorem edge_iff (D E : Lattice act) :
    (system act).Edge D E ↔ D ≤ E ∧ ∀ ⦃x⦄, E.mem x → D.mem (V.t x) := by
  constructor
  · exact fun ⟨h,g⟩ => ⟨h,fun x hx => g ⟨x,hx,rfl⟩⟩
  · rintro ⟨h,g⟩
    exact ⟨h,by rintro _ ⟨x,hx,rfl⟩; exact g hx⟩

theorem mem_power (D : Lattice act) (k : Nat) (x : V) :
    ((system act).power k D).mem x ↔ ∃ y, D.mem y ∧ V.power k y = x := by
  induction k generalizing x with
  | zero =>
    exact ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨y,h,rfl⟩; exact h⟩
  | succ k ih =>
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,hz,rfl⟩ := (ih y).mp hy
      exact ⟨_,hz,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨V.power k y,(ih _).mpr ⟨y,hy,rfl⟩,rfl⟩

theorem power_le_iff (D E : Lattice act) (k : Nat) :
    (system act).power k D ≤ E ↔ ∀ ⦃x⦄, D.mem x → E.mem (V.power k x) := by
  constructor
  · exact fun h x hx => h ((D.mem_power k _).mpr ⟨x,hx,rfl⟩)
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := (D.mem_power k x).mp hx
    exact h hy

/-- Inside a common ambient space this is the union of the inverse
images under the nonnegative powers of z. -/
def saturation (D : Lattice act) (x : V) : Prop := ∃ k, D.mem (V.power k x)

theorem power_mem_mono (D : Lattice act) {x : V} {n m : Nat} (a : n ≤ m)
    (b : D.mem (V.power n x)) : D.mem (V.power m x) := by
  induction a with
  | refl => exact b
  | step _ ih => exact D.stable ih

/-- Finite generation turns membership in the saturation into a
uniform power inclusion. No bound is assumed in the input. -/
theorem clear_denominators (D E : Lattice act)
    (h : ∀ x, D.mem x → E.saturation x) : ∃ k, (system act).power k D ≤ E := by
  have clear (l : List V) (a : ∀ x ∈ l, D.mem x) :
      ∃ k, ∀ x ∈ l, E.mem (V.power k x) := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons x l ih =>
      obtain ⟨i,u⟩ := h _ (a x List.mem_cons_self)
      obtain ⟨j,v⟩ := ih (fun y hy => a y (List.mem_cons_of_mem _ hy))
      refine ⟨max i j,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | z
      · exact E.power_mem_mono (Nat.le_max_left _ _) u
      · exact E.power_mem_mono (Nat.le_max_right _ _) (v y z)
  obtain ⟨l,a,b⟩ := D.fg
  obtain ⟨k,c⟩ := clear l a
  exact ⟨k,(power_le_iff D E k).mpr (b (E.toSubgroup.pre (V.power k)) c)⟩

theorem saturate_of_power {D E : Lattice act} {n : Nat}
    (h : (system act).power n D ≤ E) {x : V} (a : D.saturation x) : E.saturation x := by
  obtain ⟨j,hj⟩ := a
  have add (k : Nat) : V.power (j+k) x = V.power k (V.power j x) := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg V.t ih
  exact ⟨j+n,by rw [add]; exact (power_le_iff D E n).mp h hj⟩

theorem saturation_iff (D E : Lattice act) : D.saturation = E.saturation ↔
    (∃ n, (system act).power n D ≤ E) ∧ (∃ m, (system act).power m E ≤ D) := by
  constructor
  · intro h
    exact ⟨D.clear_denominators E (fun x hx => by rw [← h]; exact ⟨0,hx⟩),
      E.clear_denominators D (fun x hx => by rw [h]; exact ⟨0,hx⟩)⟩
  · rintro ⟨⟨n,hn⟩,⟨m,hm⟩⟩
    exact funext fun _ => propext ⟨saturate_of_power hn,saturate_of_power hm⟩

end Lattice

namespace Walk
variable {L : Type} [LE L] {S : System L} {x y D : L}

/-- A sequence of forward neighbors, indexed by its exact length. -/
inductive Up (S : System L) : Nat → L → L → Type where
  | nil (x) : Up S 0 x x
  | cons {x y z n} (e : S.Edge x y) (p : Up S n y z) : Up S (n+1) x z

def Up.path {n : Nat} : {x y : L} → Up S n x y → Path S x y
  | _,_,.nil x => .nil x
  | _,_,.cons e p => .comp (.edge _ _ e) p.path

/-- From x successively add z^(n−1)D, ..., D. Repetitions are allowed. -/
def ascend (S : System L) (D : L) : (n : Nat) → (x : L) → S.Band D n x → Up S n x D
  | 0, x, h => by
    have e : x = D := S.antisymm h.2 h.1
    rw [e]
    exact .nil _
  | n+1, x, h => .cons (S.diagonal h (S.selfEdge x))
      (ascend S D n (S.raiseTo D n x) (S.raise_band h))

theorem Up.band {n : Nat} (p : Up S n x D) : S.Band D n x := by
  induction p with
  | nil => exact ⟨S.refl _,S.refl _⟩
  | cons e _ ih =>
    exact ⟨S.trans (S.mono ih.1) e.2,S.trans e.1 ih.2⟩

/-- The two legs both lead to the sum. -/
def toJoin {n m : Nat} (h : S.power m y ≤ x) (g : S.power n x ≤ y) :
    Up S m x (S.join x y) × Up S n y (S.join x y) :=
  ⟨ascend S _ m _ ⟨by rw [S.power_join]; exact S.lub (S.power_le _ _) h,S.left _ _⟩,
   ascend S _ n _ ⟨by rw [S.power_join]; exact S.lub g (S.power_le _ _),S.right _ _⟩⟩

def fromPowers {n m : Nat} (h : S.power m y ≤ x) (g : S.power n x ≤ y) :
    Path S x y :=
  let p := toJoin h g
  p.1.path.comp p.2.path.rev

end Walk

namespace Lattice
variable {act : ι → Hom V V} {D E : Lattice act}

/-- Given the two powers one gets actual forward walks to D+E, with
the specified lengths. Every vertex is finitely generated and stable
under z and all of the chosen operators by construction. -/
def walks {m n : Nat} (h : ∀ ⦃x⦄, E.mem x → D.mem (V.power m x))
    (g : ∀ ⦃x⦄, D.mem x → E.mem (V.power n x)) :
    Walk.Up (system act) m D (D.join E) × Walk.Up (system act) n E (D.join E) :=
  Walk.toJoin ((power_le_iff E D m).mpr h) ((power_le_iff D E n).mpr g)

/-- Equality of localizations is equivalent to finite neighbor connectivity. -/
theorem neighbor_iff (D E : Lattice act) :
    D.saturation = E.saturation ↔ Nonempty (Path (system act) D E) := by
  rw [saturation_iff]
  constructor
  · rintro ⟨⟨n,a⟩,⟨m,b⟩⟩
    exact ⟨Walk.fromPowers b a⟩
  · rintro ⟨p⟩
    obtain ⟨B,n,h⟩ := p.bounded
    obtain ⟨ha,hb⟩ := p.endpoints h
    let S := system act
    exact ⟨⟨n,S.trans (S.power_mono _ ha.2) hb.1⟩,⟨n,S.trans (S.power_mono _ hb.2) ha.1⟩⟩

end Lattice
end SFTDimension.NeighborWalk

namespace SFTDimension.NeighborWalk.Walk
open LatticePath
variable {L : Type} [LE L] {S : System L} {x y : L}

/-- Number of edges traversed in each direction. -/
def counts : {x y : L} → Path S x y → Nat × Nat
  | _,_,.nil _ => (0,0)
  | _,_,.edge _ _ _ => (1,0)
  | _,_,.rev p => (counts p).swap
  | _,_,.comp p q => ((counts p).1 + (counts q).1, (counts p).2 + (counts q).2)

theorem counts_bounds (p : Path S x y) :
    S.power (counts p).1 y ≤ x ∧ S.power (counts p).2 x ≤ y := by
  induction p with
  | nil => exact ⟨S.refl _,S.refl _⟩
  | edge _ _ e => exact ⟨e.2,e.1⟩
  | rev _ ih => exact ih.symm
  | comp p q a b =>
    simp only [counts]
    constructor
    · rw [Nat.add_comm,S.power_add]
      exact S.trans (S.power_mono _ b.1) a.1
    · rw [S.power_add]
      exact S.trans (S.power_mono _ a.2) b.2

theorem Up.counts_path {n : Nat} (p : Up S n x y) : counts p.path = (n,0) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [Up.path,counts,ih,Nat.one_add,Nat.add_zero]

theorem counts_fromPowers {m n : Nat} (h : S.power m y ≤ x) (g : S.power n x ≤ y) :
    counts (fromPowers h g) = (m,n) := by
  unfold fromPowers
  simp only [counts,Up.counts_path,Prod.swap,Nat.zero_add,Nat.add_zero]

/-- Every zigzag can be replaced by two forward walks to the join using
exactly its original numbers of forward and backward edges. -/
theorem counts_iff (m n : Nat) :
    (∃ p : Path S x y, counts p = (m,n)) ↔ S.power m y ≤ x ∧ S.power n x ≤ y := by
  constructor
  · rintro ⟨p,h⟩
    have a := counts_bounds p
    rw [h] at a
    exact a
  · rintro ⟨h,g⟩
    exact ⟨fromPowers h g,counts_fromPowers h g⟩

end SFTDimension.NeighborWalk.Walk
