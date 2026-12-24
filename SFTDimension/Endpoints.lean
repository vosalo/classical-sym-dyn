import SFTDimension.Reverse
import SFTDimension.Dynamics

/-!
Input and output graphs can have different numbers of vertices. Identity
slots in the presentation I − M(t) are isolated vertices in the graph.
Every weighted chain between the padded original matrices is a genuine
block conjugacy, with the original time step and full edge multiplicities.
-/
namespace SFTDimension.Rectangle
open Bipartite
variable {d e D : Nat} {A : Mat d d} {B : Mat e e}

def inc (u : d ≤ D) (i : Fin d) : Fin D := ⟨i.val,by omega⟩

def unit (A : Mat d d) (u : d ≤ D) (x : Arrow A) : Edge D :=
  ⟨inc u x.src,inc u x.dst,0⟩

def pad (A : Mat d d) (D : Nat) : Counts D := fun j =>
  if h : j.src.val < d ∧ j.dst.val < d ∧ j.extra = 0 then
    (mult A ⟨_,h.1⟩ ⟨_,h.2.1⟩ : Int)
  else 0

def tag (u : d ≤ D) (x : Arrow A) : Letter (pad A D) :=
  ⟨unit A u x,x.copy.val,by
    simp [pad,unit,inc,x.src.isLt,x.dst.isLt]⟩

theorem on_board (z : Letter (pad A D)) :
    z.edge.src.val < d ∧ z.edge.dst.val < d ∧ z.edge.extra = 0 := by
  have := z.ok
  unfold pad at this
  split at this
  · assumption
  · omega

def untag (z : Letter (pad A D)) : Arrow A :=
  ⟨⟨_,(on_board z).1⟩,⟨_,(on_board z).2.1⟩,z.idx,by
    have := z.ok
    rw [pad,dif_pos (on_board z)] at this
    exact Int.ofNat_lt.mp this⟩

def identify (A : Mat d d) (u : d ≤ D) : TilingIso (unit A u) (lab (pad A D)) :=
  TilingIso.rename (tag u) untag (fun _ => rfl) (by
    intro z; apply Letter.ext
    · exact Edge.ext rfl rfl (on_board z).2.2.symm
    · rfl) (fun _ => rfl)

def graph (x : Point A) : Starts (Arrow A) := fun i y => x.word i = y

theorem tiled (x : Point A) (u : d ≤ D) : Tiled (unit A u) (graph x) where
  cover i := ⟨i,x.word i,rfl,Int.le_refl i,by simp [Edge.len,unit]; omega⟩
  sep := by
    rintro i x' j y (rfl : x.word i = x') (rfl : x.word j = y)
    simp only [unit,Edge.len,Int.natCast_zero,Int.zero_add]
    by_cases h : i = j
    · subst j; exact .inl ⟨rfl,rfl⟩
    · right; omega
  join := by
    rintro i x' j y (rfl : x.word i = x') (rfl : x.word j = y) h
    simp only [unit,Edge.len,Int.natCast_zero,Int.zero_add] at h
    subst j
    exact congrArg (inc u) (x.next i)

theorem at_each {u : d ≤ D} {X : Starts (Arrow A)}
    (p : Tiled (unit A u) X) (i : Int) : ∃ x, X i x := by
  obtain ⟨j,x,h,l,r⟩ := p.cover i
  simp only [unit,Edge.len,Int.natCast_zero,Int.zero_add] at r
  exact ⟨x,by rwa [show i = j by omega]⟩

noncomputable def read {u : d ≤ D} {X : Starts (Arrow A)}
    (p : Tiled (unit A u) X) : Point A where
  word i := (at_each p i).choose
  next i := by
    have h := p.join (at_each p i).choose_spec (at_each p (i+1)).choose_spec
      (by simp [unit,Edge.len])
    exact Fin.ext (congrArg (@Fin.val D) h)

theorem read_spec {u : d ≤ D} {X : Starts (Arrow A)}
    (p : Tiled (unit A u) X) : graph (read p) = X := by
  funext i x; apply propext
  change (at_each p i).choose = x ↔ X i x
  exact ⟨fun h => h ▸ (at_each p i).choose_spec,Merge.unique p (at_each p i).choose_spec⟩


variable {u : d ≤ D} {v : e ≤ D}

theorem graph_inj {x y : Point A} (h : graph x = graph y) : x = y := by
  apply Point.ext; funext i
  change graph x i (y.word i)
  rw [h]; rfl

noncomputable def act (f : TilingIso (unit A u) (unit B v)) (x : Point A) :=
  read (f.good (tiled x u))

theorem act_graph (f : TilingIso (unit A u) (unit B v)) (x : Point A) :
    graph (act f x) = f.act (graph x) :=
  read_spec _

theorem act_local (f : TilingIso (unit A u) (unit B v)) : Local f.m (act f) := by
  intro x y i j h
  have a : ∀ k : Int, -(f.m:Int) ≤ k → k ≤ f.m →
      ∀ x', graph x (i+k) x' ↔ graph y (j+k) x' := by
    intro k l r x'
    unfold graph; rw [h k l r]
  have g := f.forward _ _ i j a ((act f y).word j)
  rw [← act_graph,← act_graph] at g
  exact g.mpr rfl

noncomputable def toBlock (f : TilingIso (unit A u) (unit B v)) : BlockIso A B where
  act := act f
  inv := act f.flip
  left x := by
    apply graph_inj
    rw [act_graph,act_graph]
    exact f.left (tiled x u)
  right y := by
    apply graph_inj
    rw [act_graph,act_graph]
    exact f.right (tiled y v)
  m := f.m
  n := f.n
  forward := act_local f
  backward := act_local f.flip

/-- An unconditional sufficient condition in terms of actual graph
moves. This conclusion is about topological conjugacy alone. -/
theorem Chain.block (u : d ≤ D) (v : e ≤ D) (h : Chain (pad A D) (pad B D)) :
    Nonempty (BlockIso A B) := by
  obtain ⟨f⟩ := h.conj
  exact ⟨toBlock (((identify A u).thenIso f).thenIso (identify B v).flip)⟩

end SFTDimension.Rectangle
