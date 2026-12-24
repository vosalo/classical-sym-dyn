import SFTDimension.NeighborWalk
import SFTDimension.LoopGenerators

/-!
# Coverage by charts along lattice walks

We keep the entire lifted vertex, including its isomorphism from the
source. A mesh can use unrelated short bases at different visits to the
same metric. Each inclusion can use its own pair of charts, even in the
two travel directions. Only actual directed labels justify a transition.

The local inputs concern charts, short bases and single inclusions.
Neither a bound on the number of changes of basis nor a bound on the
size of a given transporter occurs in the resulting finite scan.
-/

namespace SFTDimension.FilteredRadical.LoopGraph
open Whitehead

variable {E Q G : Type} [Lean.Grind.Ring E] (M : LoopGraph E Q G)

/-- A state and the *particular* transport represented there. -/
abbrev Node := Sigma M.T

def root : M.Node := ⟨_,M.start⟩
def update (x : M.Node) (a : G) : M.Node := ⟨_,M.edge x.1 a x.2⟩

/-- Either a wait or one directed edge in the given alphabet. -/
def Transition (x y : M.Node) : Prop :=
  x = y ∨ ∃ a ∈ M.sys.letters, M.update x a = y

def Attained (x : M.Node) : Prop :=
  ∃ w, w ⊆ M.sys.letters ∧ (⟨M.sys.eval w,M.eval w⟩ : M.Node) = x

theorem attained_root : M.Attained M.root := ⟨[],by simp,rfl⟩

theorem attained_iff {q : Q} (u : M.T q) :
    M.Attained ⟨q,u⟩ ↔
      ∃ w, w ⊆ M.sys.letters ∧ ∃ e : M.sys.eval w = q, M.ending w q e = u := by
  constructor
  · rintro ⟨w,hw,e⟩
    obtain ⟨a,b⟩ := Sigma.mk.inj e
    subst q
    exact ⟨w,hw,rfl,eq_of_heq b⟩
  · rintro ⟨w,hw,e,rfl⟩
    subst q
    exact ⟨w,hw,rfl⟩

variable {M} {x y : M.Node}

theorem Transition.advance (e : M.Transition x y) (a : M.Attained x) : M.Attained y := by
  rcases e with rfl | ⟨l,hl,rfl⟩
  · exact a
  obtain ⟨w,hw,rfl⟩ := a
  exact ⟨l::w,List.cons_subset.mpr ⟨hl,hw⟩,rfl⟩

variable (M)

/-- At each mesh point allow any short basis. No basis is selected
in advance. The two outer bases can be prescribed. -/
def Mesh (x y : M.Node) : Prop :=
  x = y ∨ ∃ n : Nat, 0 < n ∧ ∃ short : Nat → M.Node → Prop,
    short 0 x ∧ short n y ∧
    (∀ i < n, ∃ u, short i u) ∧
    ∀ i < n, ∀ u v, short i u → short (i+1) v → M.Transition u v

variable {M}

theorem Mesh.advance (mesh : M.Mesh x y) (a : M.Attained x) : M.Attained y := by
  rcases mesh with rfl | ⟨n,hn,short,hx,hy,f,adj⟩
  · exact a
  have reached (i : Nat) (hi : 0 < i) (h : i ≤ n) (u : M.Node)
      (hu : short i u) : M.Attained u := by
    induction i generalizing u with
    | zero => omega
    | succ i ih =>
      by_cases z : i = 0
      · subst i
        exact (adj 0 hn _ _ hx hu).advance a
      obtain ⟨v,hv⟩ := f i h
      exact (adj i h _ _ hv hu).advance (ih (by omega) (by omega) v hv)
  exact reached n hn (Nat.le_refl _) y hy

/-- A metric interpolation can be specified by a finite sequence of
parameters. Only neighboring parameters need control. The parameter
type and even the size of the mesh may depend on the pair of bases. -/
theorem mesh_of_interpolation {P : Type} (short : P → M.Node → Prop)
    (close : P → P → Prop) (n : Nat) (hn : 0 < n) (param : Nat → P)
    (left : short (param 0) x) (right : short (param n) y)
    (enough : ∀ i < n, ∃ u, short (param i) u)
    (localBound : ∀ i < n, close (param i) (param (i+1)))
    (change : ∀ a b, close a b → ∀ u v, short a u → short b v → M.Transition u v) :
    M.Mesh x y :=
  .inr ⟨n,hn,fun i => short (param i),left,right,enough,
    fun i hi => change _ _ (localBound i hi)⟩

variable {V : Space} {ι : Type} {op : ι → Hom V V} {D A B : NeighborWalk.Lattice op}

/-- A bridge has witnesses at its two ends. Neither end is universal
over the eligible charts of the corresponding lattice. -/
def Bridge (M : LoopGraph E Q G) (chart : NeighborWalk.Lattice op → M.Node → Prop)
    (A B : NeighborWalk.Lattice op) : Prop :=
  ∃ u v, chart A u ∧ chart B v ∧ M.Transition u v

/-- All obligations are local to the saturation component of D. -/
structure Atlas (M : LoopGraph E Q G) (D : NeighborWalk.Lattice op) where
  chart : NeighborWalk.Lattice op → M.Node → Prop
  interpolate : ∀ A, D.saturation = A.saturation → ∀ u v,
    chart A u → chart A v → M.Mesh u v
  neighbors : ∀ A B, D.saturation = A.saturation → A ≤ B →
    (∀ ⦃x⦄, B.mem x → A.mem (V.t x)) →
    M.Bridge chart A B ∧ M.Bridge chart B A

namespace Atlas
variable (C : M.Atlas D)

/-- Some chart representing this lattice has actually been reached. -/
def live (A : NeighborWalk.Lattice op) : Prop := ∃ x, C.chart A x ∧ M.Attained x

theorem attain (h : D.saturation = A.saturation) (p : C.live A) (a : C.chart A x) :
    M.Attained x := by
  obtain ⟨u,hu,t⟩ := p
  exact (C.interpolate _ h _ _ hu a).advance t

theorem cross (h : D.saturation = A.saturation) (e : M.Bridge C.chart A B)
    (p : C.live A) : C.live B := by
  obtain ⟨u,v,hu,hv,t⟩ := e
  exact ⟨v,hv,t.advance (C.attain h p hu)⟩

theorem propagate (p : LatticePath.Path (NeighborWalk.Lattice.system op) A B)
    (h : D.saturation = A.saturation) : C.live A ↔ C.live B := by
  induction p with
  | nil => rfl
  | edge A B e =>
    obtain ⟨u,v⟩ := (NeighborWalk.Lattice.edge_iff A B).mp e
    obtain ⟨f,g⟩ := C.neighbors A B h u v
    have same := (A.neighbor_iff B).mpr ⟨.edge _ _ e⟩
    exact ⟨C.cross h f,C.cross (h.trans same) g⟩
  | @rev A B p ih =>
    have same := (A.neighbor_iff B).mpr ⟨p⟩
    exact (ih (h.trans same.symm)).symm
  | @comp A B Z p _ ih jh =>
    have same := (A.neighbor_iff B).mpr ⟨p⟩
    exact (ih h).trans (jh (h.trans same))

theorem cover (h : D.saturation = A.saturation) (a : C.chart D M.root)
    (b : C.chart A x) : M.Attained x := by
  obtain ⟨p⟩ := (D.neighbor_iff A).mp h
  exact C.attain h ((C.propagate p rfl).mp ⟨_,a,M.attained_root⟩) b

end Atlas

/-- The ambient module, its pulled-back target lattice and the choice
of charts can all depend on the individual transporter. -/
structure AtlasWitness (M : LoopGraph E Q G) {q : Q} (u : M.T q) where
  ambient : Space
  index : Type
  operators : index → Hom ambient ambient
  source : NeighborWalk.Lattice operators
  target : NeighborWalk.Lattice operators
  same : source.saturation = target.saturation
  atlas : M.Atlas source
  initial : atlas.chart source M.root
  final : atlas.chart target ⟨q,u⟩

variable {q : Q}

theorem AtlasWitness.word {u : M.T q} (W : M.AtlasWitness u) :
    ∃ w, w ⊆ M.sys.letters ∧ ∃ e : M.sys.eval w = q, M.ending w q e = u :=
  (M.attained_iff u).mp (W.atlas.cover W.same W.initial W.final)

theorem exhausts_of_atlas (all : ∀ u : M.T q, Nonempty (M.AtlasWitness u)) :
    M.Exhausts q := by
  intro u
  obtain ⟨W⟩ := all u
  exact W.word

/-- Precomposing a directed word with an attainable source unit
uses only directed labels. -/
theorem Attained.precompose {u : M.T q} {g : U E} (h : M.Attained ⟨q,u⟩)
    (base : M.Attained ⟨_,M.act M.start g⟩) : M.Attained ⟨_,M.act u g⟩ := by
  obtain ⟨w,hw,e,rfl⟩ := (M.attained_iff u).mp h
  subst q
  change M.Attained ⟨_,M.act (M.eval w) g⟩
  clear h
  induction w with
  | nil => exact base
  | cons a w ih =>
    obtain ⟨ha,hsub⟩ := List.cons_subset.mp hw
    rw [eval,← M.equiv]
    exact Transition.advance (x:=⟨_,M.act (M.eval w) g⟩) (.inr ⟨a,ha,rfl⟩) (ih hsub)

/-- Coverage of the source automorphisms and a single reachable target
imply exact directed factorization of *every* transporter to that target. -/
theorem exhausts_from_source (base : M.Exhausts M.sys.start)
    (target : M.sys.Reach q) : M.Exhausts q := by
  obtain ⟨w,h,e⟩ := target
  let u := M.ending w q e
  have a : M.Attained ⟨q,u⟩ := (M.attained_iff u).mpr ⟨w,h,e,rfl⟩
  intro t
  let g := M.diff u t
  have r := a.precompose ((M.attained_iff (M.act M.start g)).mpr (base _))
  unfold g at r
  rw [apply_diff] at r
  exact (M.attained_iff _).mp r

/-- It is enough to construct a target atlas for one transporter whenever
the target is nonempty. The other charts can be supplied solely on the
source automorphism problem. -/
theorem exhausts_of_base_atlas
    (base : ∀ u : M.T M.sys.start, Nonempty (M.AtlasWitness u))
    (target : Nonempty (M.T q) → ∃ t : M.T q, Nonempty (M.AtlasWitness t)) :
    M.Exhausts q := by
  intro u
  obtain ⟨_,⟨w⟩⟩ := target ⟨u⟩
  obtain ⟨l,h,e,_⟩ := w.word
  exact exhausts_from_source (exhausts_of_atlas base) ⟨l,h,e⟩ u

/-- A finite scan is enough even when there is no a priori bound on the
atlas meshes. The second assertion concerns all units of the source. -/
theorem solve_of_atlas [DecidableEq Q]
    (all : ∀ u : M.T q, Nonempty (M.AtlasWitness u)) :
    ((M.solve q = none) ↔ ¬ Nonempty (M.T q)) ∧
    (∀ x l, M.solve q = some (x,l) →
      (∃ w, w ⊆ M.sys.letters ∧ w.length ≤ M.rounds ∧
        ∃ e : M.sys.eval w = q, M.ending w q e = x) ∧
      (∀ g, Gen l g) ∧ l.length ≤ M.vertices.length * M.sys.letters.length ∧
      ∀ g ∈ l, ∃ n ≤ 2*M.rounds+1, M.Walk M.start (M.act M.start g) n) :=
  M.solve_spec q (exhausts_of_atlas all)

end SFTDimension.FilteredRadical.LoopGraph
