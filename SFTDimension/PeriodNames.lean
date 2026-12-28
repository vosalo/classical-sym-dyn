import SFTDimension.RelativeNames
import SFTDimension.TwoWindows

/-!
Two local rules from a mixing source into the same graph differ by
one permutation of parallel arrows exactly when the test below succeeds
on points fixed by one power of the shift. A different permutation
on each tested orbit is already sufficient.
-/
namespace SFTDimension.PeriodNames
open Bipartite RenameSG PeriodicAction PeriodBound

variable {d e r m b : Nat} {C : Mat r r} {A : Mat d d} {B : Mat e e}
variable {F G : Point C → Point B}

/-- N = 2L, where L is one full input window followed by a connector. -/
def half (m b : Nat) : Nat := 2*m+1+b

/-- Only two output coordinates of either rule are compared per point.
Use the entire fixed set, including points of smaller least period. -/
def test (m b : Nat) (F G : Point C → Point B) : Bool :=
  (OrbitCount.fixed C (2*half m b)).all fun z =>
    let s : Int := m
    let t : Int := (half m b : Int) + m
    decide (((F z).word s).src = ((G z).word s).src ∧
      ((F z).word s).dst = ((G z).word s).dst ∧
      ((F z).word s = (F z).word t ↔ (G z).word s = (G z).word t))

/-- The witness may depend on the periodic point. -/
def Separate (m b : Nat) (F G : Point C → Point B) : Prop :=
  ∀ z : Point C, z.shift (2*half m b : Nat) = z →
    ∃ g : Relabel B, (code g).act (F z) = G z

/-- One permutation for the entire source. -/
def Common (F G : Point C → Point B) : Prop :=
  ∃ g : Relabel B, ∀ x, (code g).act (F x) = G x

theorem Common.separate (h : Common F G) : Separate m b F G := by
  obtain ⟨g,p⟩ := h
  exact fun z _ => ⟨g,p z⟩

theorem Separate.pass (h : Separate m b F G) : test m b F G = true := by
  apply List.all_eq_true.mpr
  intro z hz
  obtain ⟨g,good⟩ := h z (OrbitCount.mem_fixed.mp hz).2
  dsimp only
  apply decide_eq_true
  have eq (i : Int) : g.p.act ((F z).word i) = (G z).word i :=
    congrArg (fun y : Point B => y.word i) good
  rw [← eq,← eq]
  exact ⟨(g.src _).symm,(g.dst _).symm,congrArg g.p.act,
    fun k => (g.p.left _).symm.trans ((congrArg g.p.undo k).trans (g.p.left _))⟩

/-- The condition at the two selected positions transfers to arbitrary
occurrences, possibly in two unrelated inputs. -/
theorem occurrence (bridge : ∀ u v : Fin r, Nonempty (Walk C u v b))
    (p : Local m F) (q : Local m G) (h : test m b F G = true)
    (x y : Point C) (i j : Int) :
    ((F x).word i).src = ((G x).word i).src ∧
    ((F x).word i).dst = ((G x).word i).dst ∧
    ((F x).word i = (F y).word j ↔ (G x).word i = (G y).word j) := by
  obtain ⟨z,per,hx,hy⟩ := TwoWindows.pair_fixed bridge m x y i j
  have mem : z ∈ OrbitCount.fixed C (2*half m b) :=
    OrbitCount.mem_fixed.mpr ⟨by unfold half; omega,per⟩
  have pass := List.all_eq_true.mp h z mem
  dsimp only at pass
  rw [p x z _ _ hx,q x z _ _ hx,p y z _ _ hy,q y z _ _ hy]
  exact of_decide_eq_true pass

theorem test_iff (bridge : ∀ u v : Fin r, Nonempty (Walk C u v b))
    (p : Local m F) (q : Local m G) :
    test m b F G = true ↔ Common F G := by
  refine ⟨fun h => ?_,fun h => h.separate.pass⟩
  let D : Arrow B → Arrow B → Prop := fun a c =>
    ∃ x i, (F x).word i = a ∧ (G x).word i = c
  have occ := occurrence bridge p q h
  have ok : PartialNames D := by
    constructor
    · rintro _ _ ⟨x,i,rfl,rfl⟩
      exact (occ x x i i).1
    · rintro _ _ ⟨x,i,rfl,rfl⟩
      exact (occ x x i i).2.1
    · rintro _ _ _ _ ⟨x,i,rfl,rfl⟩ ⟨y,j,rfl,rfl⟩
      exact (occ x y i j).2.2
  obtain ⟨g,good⟩ := partialNames_iff.mp ok
  exact ⟨g,fun x => Point.ext (funext fun i => good _ _ ⟨x,i,rfl,rfl⟩)⟩

theorem separate_iff (bridge : ∀ u v : Fin r, Nonempty (Walk C u v b))
    (p : Local m F) (q : Local m G) :
    Separate m b F G ↔ Common F G :=
  ⟨fun h => (test_iff bridge p q).mp h.pass,fun h => h.separate⟩

theorem mixing (hc : Primitive C) :
    ∃ b₀, ∀ b, b₀ ≤ b → ∀ {m} {F G : Point C → Point B}, Local m F → Local m G →
      (Separate m b F G ↔ Common F G) ∧ (test m b F G = true ↔ Common F G) := by
  obtain ⟨b₀,k⟩ := PeriodBound.mixing hc
  exact ⟨b₀,fun b hb _ _ _ p q =>
    ⟨separate_iff (k b hb) p q,test_iff (k b hb) p q⟩⟩

/-- Correct a tracked ambient map on a parametrized subsystem. -/
theorem extend {u : Dim A → Dim B} {φ : Point A → Point B} {E : Point C → Point A}
    (bridge : ∀ u v : Fin r, Nonempty (Walk C u v b)) (t : Tracks u φ)
    (p : Local m (φ ∘ E)) (q : Local m G) (h : test m b (φ ∘ E) G = true) :
    ∃ K : BlockIso A B, Traversal A B u K ∧ ∀ x, K.act (E x) = G x := by
  obtain ⟨g,good⟩ := (test_iff bridge p q).mp h
  have s : Tracks id (code g).act := ParallelTraversal.relabel g
  obtain ⟨K,k,eq⟩ := t.comp s
  exact ⟨K,k,fun x => (congrFun eq (E x)).trans (good x)⟩

end SFTDimension.PeriodNames
