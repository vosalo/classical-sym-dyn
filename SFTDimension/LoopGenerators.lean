import SFTDimension.FiniteImage
import SFTDimension.UnitLift

/-!
# Exact loop generators from a finite directed graph

The fibre at q is the set of isomorphisms from the fixed source to q.
A unit acts on the right, by precomposition. Two isomorphisms with common
target have a computable quotient in the source unit group. No common
ambient group containing all of the edge maps is required.

We scan only directed paths. We then allow formal inverses of edges
whose sources were reached. Loops extracted from one scan generate
exactly this group of reversible transports, without commutativity or
finite-image assumptions and even for a non-transitive directed graph.
-/
namespace SFTDimension.FilteredRadical
open LayerSymbol LayerSymbol.Laws FiniteImage

structure LoopGraph (E Q G : Type) [Lean.Grind.Ring E] where
  sys : System Q G
  vertices : List Q
  bounded : sys.Bounds vertices
  T : Q → Type
  start : T sys.start
  act : {q : Q} → T q → U E → T q
  one : ∀ {q} (v : T q), act v 1 = v
  mul : ∀ {q} (v : T q) a b, act (act v a) b = act v (a*b)
  diff : {q : Q} → T q → T q → U E
  exact : ∀ {q} (v w : T q) a, act v a = w ↔ diff v w = a
  edge : (q : Q) → (a : G) → T q → T (sys.step q a)
  equiv : ∀ q a v g, edge q a (act v g) = act (edge q a v) g

namespace LoopGraph
variable {E Q G : Type} [Lean.Grind.Ring E] (M : LoopGraph E Q G)
    {q r s : Q} {u : M.T q} {v : M.T r} {z : M.T s} {n m : Nat}

theorem apply_diff (x y : M.T q) : M.act x (M.diff x y) = y :=
  (M.exact _ _ _).mpr rfl

theorem diff_act (x : M.T q) (g : U E) : M.diff x (M.act x g) = g :=
  (M.exact _ _ _).mp rfl

theorem diff_self (x : M.T q) : M.diff x x = 1 := (M.exact _ _ _).mp (M.one x)

def eval : (w : List G) → M.T (M.sys.eval w)
  | [] => M.start
  | a::w => M.edge _ a (eval w)

def ending (w : List G) (q : Q) (eq : M.sys.eval w = q) : M.T q := eq ▸ M.eval w

/-- Only the directed-reachable graph is made reversible. Thus reversing
an edge cannot silently bring in a vertex missing from the scan. -/
inductive Walk (M : LoopGraph E Q G) :
    {q r : Q} → M.T q → M.T r → Nat → Prop where
  | nil {q} (x : M.T q) : Walk M x x 0
  | step {q a} (hq : M.sys.Reach q) (ha : a ∈ M.sys.letters) (x : M.T q) :
      Walk M x (M.edge q a x) 1
  | back {q r n} {x : M.T q} {y : M.T r} : Walk M x y n → Walk M y x n
  | append {q r s n m} {x : M.T q} {y : M.T r} {z : M.T s} :
      Walk M x y n → Walk M y z m → Walk M x z (n+m)

variable {M}

theorem Walk.push (p : M.Walk u v n) (g : U E) : M.Walk (M.act u g) (M.act v g) n := by
  induction p with
  | nil => exact .nil _
  | step h a x => rw [← M.equiv]; exact .step h a _
  | back _ i => exact .back i
  | append _ _ i j => exact i.append j

theorem Walk.reachable (p : M.Walk u v n) : M.sys.Reach q ↔ M.sys.Reach r := by
  induction p with
  | nil => rfl
  | step h a x => exact iff_of_true h (M.sys.reach_step h a)
  | back _ i => exact i.symm
  | append _ _ i j => exact i.trans j

variable (M)

theorem initial : M.sys.Reach M.sys.start := ⟨[],by simp,rfl⟩

theorem directed (w : List G) (hw : w ⊆ M.sys.letters) :
    M.Walk M.start (M.eval w) w.length := by
  induction w with
  | nil => exact .nil _
  | cons a w ih =>
    obtain ⟨ha,h⟩ := List.cons_subset.mp hw
    exact (ih h).append (.step ⟨w,h,rfl⟩ ha _)

theorem directed_end (w : List G) (hw : w ⊆ M.sys.letters) (e : M.sys.eval w = q) :
    M.Walk M.start (M.ending w q e) w.length := by
  subst q; exact M.directed _ hw

variable [DecidableEq Q]

def rounds := M.vertices.length - 1
def visited := keys (M.sys.scan M.rounds)

theorem visited_iff (q : Q) : q ∈ M.visited ↔ M.sys.Reach q :=
  M.sys.exact_image M.bounded (by unfold rounds; omega) q

def chosen (q : Q) (h : M.sys.Reach q) : M.T q :=
  M.ending (M.sys.rep M.rounds q) q
    (M.sys.rep_spec M.bounded (by unfold rounds; omega) h).2.1

theorem chosen_start : M.chosen M.sys.start M.initial = M.start := by
  have aux (w : List G) (eq : M.sys.eval w = M.sys.start) (e : w = []) :
      M.ending w M.sys.start eq = M.start := by subst w; rfl
  exact aux _ _ (M.sys.rep_start _)

theorem chosen_walk (hq : M.sys.Reach q) :
    ∃ n ≤ M.rounds, M.Walk M.start (M.chosen q hq) n := by
  obtain ⟨hw,eq,len⟩ := M.sys.rep_spec M.bounded (n:=M.rounds) (by unfold rounds; omega) hq
  exact ⟨_,len,M.directed_end _ hw eq⟩

def atEdge (q : Q) (h : M.sys.Reach q) (a : G) (ha : a ∈ M.sys.letters) : U E :=
  M.diff (M.chosen _ (M.sys.reach_step h ha)) (M.edge q a (M.chosen q h))

def loops : List (U E) :=
  M.visited.attach.flatMap fun q =>
    M.sys.letters.attach.map fun a =>
      M.atEdge q.val ((M.visited_iff _).mp q.property) a.val a.property

theorem mem_loops {g : U E} : g ∈ M.loops ↔
    ∃ q, ∃ h : M.sys.Reach q, ∃ a, ∃ ha : a ∈ M.sys.letters, M.atEdge q h a ha = g := by
  constructor
  · intro hg
    obtain ⟨q,_,p⟩ := List.mem_flatMap.mp hg
    obtain ⟨a,_,e⟩ := List.mem_map.mp p
    exact ⟨q.val,(M.visited_iff _).mp q.property,a.val,a.property,e⟩
  · rintro ⟨q,h,a,ha,rfl⟩
    exact List.mem_flatMap.mpr ⟨⟨q,(M.visited_iff _).mpr h⟩,List.mem_attach ..,
      List.mem_map.mpr ⟨⟨a,ha⟩,List.mem_attach ..,rfl⟩⟩

theorem length_le : M.loops.length ≤ M.vertices.length * M.sys.letters.length := by
  simp only [loops,List.length_flatMap,List.length_map,List.length_attach,List.map_const',
    List.sum_replicate_nat,visited,length_keys]
  exact Nat.mul_le_mul_right _ (M.sys.states_le M.bounded M.rounds)

/-- Each generator itself has a short reversible loop. No assumption
that the directed graph contains a reverse letter is used. -/
theorem short {g : U E} (hg : g ∈ M.loops) :
    ∃ n ≤ 2*M.rounds+1, M.Walk M.start (M.act M.start g) n := by
  obtain ⟨q,h,a,ha,rfl⟩ := M.mem_loops.mp hg
  obtain ⟨n,hn,p⟩ := M.chosen_walk h
  obtain ⟨m,hm,j⟩ := M.chosen_walk (M.sys.reach_step h ha)
  have tail := j.back.push (M.atEdge q h a ha)
  unfold atEdge at *
  rw [M.apply_diff] at tail
  exact ⟨n+1+m,by omega,(p.append (.step h ha _)).append tail⟩

theorem walk_of_gen {g : U E} (h : Gen M.loops g) :
    ∃ n, M.Walk M.start (M.act M.start g) n := by
  induction h with
  | one => rw [M.one]; exact ⟨_,.nil _⟩
  | letter e =>
    obtain ⟨n,_,p⟩ := M.short e
    exact ⟨_,p⟩
  | @mul a b _ _ ih jh =>
    obtain ⟨i,p⟩ := ih
    obtain ⟨j,r⟩ := jh
    rw [←M.mul]
    exact ⟨_,r.append (p.push b)⟩
  | @inv a _ ih =>
    obtain ⟨i,p⟩ := ih
    have r := p.back.push a⁻¹
    rw [M.mul,right_inv,M.one] at r
    exact ⟨_,r⟩

/-- Precomposition gives a noncommutative telescoping product. -/
theorem edge_diff {a : G} (h : M.sys.Reach q) (ha : a ∈ M.sys.letters) (u : M.T q) :
    M.diff (M.chosen _ (M.sys.reach_step h ha)) (M.edge q a u) =
    M.atEdge q h a ha * M.diff (M.chosen q h) u := by
  apply (M.exact _ _ _).mp
  rw [← M.mul,atEdge,M.apply_diff,← M.equiv,M.apply_diff]

variable {M}

theorem Walk.invariant (p : M.Walk u v n) (hq : M.sys.Reach q) (hr : M.sys.Reach r) :
    Gen M.loops (M.diff (M.chosen q hq) u) ↔ Gen M.loops (M.diff (M.chosen r hr) v) := by
  induction p with
  | nil => rfl
  | @step q a h ha u =>
    have g : Gen M.loops (M.atEdge q h a ha) := .letter (M.mem_loops.mpr ⟨q,h,a,ha,rfl⟩)
    rw [M.edge_diff h ha]
    refine ⟨fun x => .mul g x,fun x => ?_⟩
    have y := g.inv.mul x
    rw [← assoc,left_inv,one_mul] at y
    exact y
  | back _ i => exact (i hr hq).symm
  | append a _ i j =>
    have h := a.reachable.mp hq
    exact (i hq h).trans (j h hr)

variable (M)

theorem gen_iff (hq : M.sys.Reach q) (u : M.T q) :
    Gen M.loops (M.diff (M.chosen q hq) u) ↔ ∃ n, M.Walk M.start u n := by
  constructor
  · intro g
    obtain ⟨n,p⟩ := M.walk_of_gen g
    obtain ⟨m,_,r⟩ := M.chosen_walk hq
    have w := p.append (r.push _)
    rw [M.apply_diff] at w
    exact ⟨_,w⟩
  · rintro ⟨n,p⟩
    apply (p.invariant M.initial hq).mp
    rw [M.chosen_start,M.diff_self]
    exact .one

/-- The nonempty transporter to q is the translate of the loop subgroup
by a single computed representative. -/
theorem coset (hq : M.sys.Reach q) (u : M.T q) :
    (∃ n, M.Walk M.start u n) ↔
      ∃ g, Gen M.loops g ∧ M.act (M.chosen q hq) g = u := by
  rw [←M.gen_iff hq]
  constructor
  · intro p
    exact ⟨_,p,M.apply_diff _ _⟩
  · rintro ⟨g,p,rfl⟩
    rwa [M.diff_act]

/-- Exhaustion of any one reachable transporter fibre suffices for
generation of all source units. Conversely it follows at all such fibres. -/
theorem generators_iff (hq : M.sys.Reach q) :
    (∀ g, Gen M.loops g) ↔ ∀ u : M.T q, ∃ n, M.Walk M.start u n := by
  constructor
  · exact fun h u => (M.gen_iff hq u).mp (h _)
  · intro h g
    have e := (M.gen_iff hq _).mpr (h (M.act (M.chosen q hq) g))
    rwa [M.diff_act] at e

/-- An arithmetic factorization theorem may give only forward paths,
without ever constructing formal inverses. -/
def Exhausts (q : Q) : Prop :=
  ∀ u : M.T q, ∃ w, w ⊆ M.sys.letters ∧ ∃ e : M.sys.eval w = q, M.ending w q e = u

theorem generates (hq : M.sys.Reach q) (all : M.Exhausts q) : ∀ g, Gen M.loops g := by
  apply (M.generators_iff hq).mpr
  intro u
  obtain ⟨w,hw,e,rfl⟩ := all u
  exact ⟨_,M.directed_end w hw e⟩

/-- For automorphisms, it is enough to factor the based loops. -/
theorem based (all : ∀ g : U E, ∃ w, w ⊆ M.sys.letters ∧
    ∃ e : M.sys.eval w = M.sys.start, M.ending w _ e = M.act M.start g) :
    ∀ g, Gen M.loops g := by
  refine M.generates M.initial ?_
  intro u
  obtain ⟨w,hw,e,r⟩ := all (M.diff M.start u)
  exact ⟨w,hw,e,r.trans (M.apply_diff _ _)⟩

/-- Failure to reach a target is returned as none. The generator list
is independent of the target. -/
def solve (q : Q) : Option (M.T q × List (U E)) :=
  if h : q ∈ M.visited then some (M.chosen q ((M.visited_iff _).mp h), M.loops) else none

theorem solve_iff (q : Q) : (M.solve q).isSome = true ↔ M.sys.Reach q := by
  rw [← M.visited_iff,solve]
  split <;> simp_all

theorem solve_spec (q : Q) (all : M.Exhausts q) :
    ((M.solve q = none) ↔ ¬ Nonempty (M.T q)) ∧
    (∀ x l, M.solve q = some (x,l) →
      (∃ w, w ⊆ M.sys.letters ∧ w.length ≤ M.rounds ∧
        ∃ e : M.sys.eval w = q, M.ending w _ e = x) ∧
      (∀ g, Gen l g) ∧ l.length ≤ M.vertices.length * M.sys.letters.length ∧
      ∀ g ∈ l, ∃ n ≤ 2*M.rounds+1, M.Walk M.start (M.act M.start g) n) := by
  constructor
  · constructor
    · rintro no ⟨u⟩
      obtain ⟨w,hw,e,_⟩ := all u
      have := (M.solve_iff q).mpr ⟨w,hw,e⟩
      simp [no] at this
    · intro empty
      rw [solve]
      split
      · exact (empty ⟨M.chosen q ((M.visited_iff q).mp (by assumption))⟩).elim
      · rfl
  · intro x l e
    unfold solve at e
    split at e
    next h =>
      have hq := (M.visited_iff q).mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      obtain ⟨hw,eq,len⟩ := M.sys.rep_spec M.bounded (n:=M.rounds) (by unfold rounds; omega) hq
      exact ⟨⟨_,hw,len,eq,rfl⟩,M.generates hq all,M.length_le,fun _ hg => M.short hg⟩
    next => contradiction

/-- Application to quotient-unit generation followed by lifting through
a nilpotent filtration. Neither the quotient graph nor the lifted list
depends on the final finite group. -/
theorem dense {D : Type} [Lean.Grind.Ring D] {F : Filtration D}
    (π : Filtration.Quot F E) (hq : M.sys.Reach q) (all : M.Exhausts q)
    {H : Type} [Mul H] [One H] [Inv H] [Laws H]
    (f : Map (U D) H) (univ : List H) (covers : ∀ x, x ∈ univ) (a : U D) :
    ∃ b, Gen (π.generators M.loops) b ∧ f.apply b = f.apply a :=
  π.dense M.loops (M.generates hq all) f univ covers a

end LoopGraph
end SFTDimension.FilteredRadical
