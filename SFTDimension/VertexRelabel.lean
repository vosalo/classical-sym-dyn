import SFTDimension.WeightedSubdivision

/-!
Arbitrary names on a graph relabelling. Reindexing vertices by a
bijection is a named elementary regrouping; in arbitrary subdivisions
this allows changing the names of newly created unit states.
-/

namespace SFTDimension.VertexRelabel
open Bipartite PeriodicAction WeightedSubdivision
variable {d e : Nat} {A : Mat d d} {B : Mat e e}
variable {R : Mat d e} {S : Mat e d}

/-- Inverse maps on the old and new vertex names. -/
structure Names (d e : Nat) where
  sigma : Fin d → Fin e
  rho : Fin e → Fin d
  left : ∀ i, rho (sigma i) = i
  right : ∀ j, sigma (rho j) = j

/-- A graph relabelling may permute parallel arrows independently. -/
structure Letters (p : Names d e) (A : Mat d d) (B : Mat e e) where
  new : Arrow A → Arrow B
  old : Arrow B → Arrow A
  left : ∀ a, old (new a) = a
  right : ∀ b, new (old b) = b
  src : ∀ a, (new a).src = p.sigma a.src
  dst : ∀ a, (new a).dst = p.sigma a.dst

def Letters.act {p : Names d e} (l : Letters p A B) (x : Point A) : Point B where
  word i := l.new (x.word i)
  next i := by
    rw [l.src,l.dst,x.next]

variable (p : Names d e) (c : Copies R p.rho)
variable (a : FactorNames A R S) (l : Letters p A B)

/-- Move the unique incidence arrow from the beginning of a factored
letter to the end of the letter. -/
def turn (t : Tile R S) : Tile S R :=
  ⟨t.right,Copies.arrow c (p.sigma t.right.dst),(p.left _).symm⟩

theorem turn_back (t : Tile S R) : turn p c (outTile c t.left) = t := by
  rcases t with ⟨x,y,h⟩
  have e := (Copies.parent c y)
  have f : p.sigma x.dst = y.dst := by rw [h,e,p.right]
  have g : Copies.arrow c (p.sigma x.dst) = y :=
    (congrArg (Copies.arrow c) f).trans (Copies.unique c y)
  change (⟨x,Copies.arrow c (p.sigma x.dst),_⟩ : Tile S R) = ⟨x,y,h⟩
  congr 1

theorem back_turn (t : Tile R S) : outTile c (turn p c t).left = t := by
  rcases t with ⟨x,y,h⟩
  have g : Copies.arrow c y.src = x :=
    (congrArg (Copies.arrow c) h.symm).trans (Copies.unique c x)
  change (⟨Copies.arrow c y.src,y,rfl⟩ : Tile R S) = ⟨x,y,h⟩
  congr 1

def namesB : FactorNames B S R where
  decode y := turn p c (a.decode (l.old y))
  encode t := l.new (a.encode (outTile c t.left))
  left y := by rw [back_turn p c,a.left,l.right]
  right t := by rw [l.left,a.right,turn_back p c]
  src y := by
    have H := l.src (l.old y)
    rw [l.right] at H
    change (a.decode (l.old y)).right.src = y.src
    rw [H,← a.src]
    have eq := Copies.parent c (a.decode (l.old y)).left
    rw [eq,p.right]
    exact (a.decode (l.old y)).ok.symm
  dst y := by
    have H := l.dst (l.old y)
    rw [l.right] at H
    change p.sigma (a.decode (l.old y)).right.dst = y.dst
    rw [a.dst,← H]

include c a in
/-- A supplied graph relabelling with this incidence factorization has
exactly the induced dimension map. No extra time offset is included. -/
theorem tracks (h : SE A B R S 1) :
    Tracks (Dim.map R h.forward) l.act := by
  apply out_lift h a (namesB p c a l) c
  intro x i
  change a.encode (outTile c (turn p c (a.decode (l.old (l.new (x.word i))))).left) = x.word i
  rw [l.left,back_turn p c,a.left]

section Reindex

variable (q : Names d e)

def duplication : Mat d e where
  act x j := x (q.rho j)
  add _ _ _ := rfl
  pos _ h _ := h _

def sourceReindex (A : Mat d d) : Mat e d where
  act y := A (fun i => y (q.sigma i))
  add _ _ _ := A.add _ _ _
  pos _ h := A.pos _ (fun i => h (q.sigma i))

def reindex (A : Mat d d) : Mat e e :=
  (sourceReindex q A).thenM (duplication q)

theorem duplicateCopies : Copies (duplication q) q.rho := by
  intro i j
  change (unitVec i (q.rho j)).toNat = _
  unfold unitVec
  split <;> rfl

theorem factors (A : Mat d d) :
    (duplication q).thenM (sourceReindex q A) = A := by
  apply Mat.ext
  funext x i
  change A (fun k => x (q.rho (q.sigma k))) i = A x i
  simp only [q.left]

/-- If the target graph is explicitly the reindexing of the source,
we can use independently chosen new edge names. -/
theorem reindexed_tracks (A : Mat d d) (l : Letters q A (reindex q A)) :
    ∃ (h : SE A (reindex q A) (duplication q) (sourceReindex q A) 1),
      Tracks (Dim.map (duplication q) h.forward) l.act ∧
        ∀ x, Dim.map (duplication q) h.forward (Dim.stage A 0 (unitVec x)) =
          Dim.stage (reindex q A) 0 (unitVec (q.sigma x)) := by
  let R := duplication q
  let S := sourceReindex q A
  let h := elementary_of_factors R S (factors q A) rfl
  let a : FactorNames A R S :=
    ⟨unpack (factors q A),pack (factors q A),pack_unpack _,unpack_pack _,
      fun x => (fields (factors q A) x).1,fun x => (fields (factors q A) x).2⟩
  refine ⟨h, tracks q (duplicateCopies q) a l h, fun i => ?_⟩
  rw [Dim.map_stage]
  congr 1
  funext j
  change (if i = q.rho j then (1:Int) else 0) = if q.sigma i = j then 1 else 0
  have eq : i = q.rho j ↔ q.sigma i = j := by
    constructor
    · intro he; rw [he,q.right]
    · intro he; rw [← he,q.left]
  by_cases k : i = q.rho j
  · rw [if_pos k,if_pos (eq.mp k)]
  · rw [if_neg k,if_neg (fun t => k (eq.mpr t))]

end Reindex
end SFTDimension.VertexRelabel
