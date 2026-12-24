import SFTDimension.Combine

/-!
# An executable primitivity test on the given matrix

First test positive-length reachability between all ordered pairs.
Only then compute the graph period by the return-class algorithm.
The empty matrix is excluded, as in the definition of Primitive.
-/

namespace SFTDimension
open Bipartite
variable {d n : Nat} {A : Mat d d} {i j : Fin d}

theorem Cyclic.Reach.route (h : Cyclic.Reach A i j n) (hn : 0 < n) :
    Components.Reach A i j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      exact Components.Route.edge h
    obtain ⟨k,p,q⟩ := h.split
    exact (ih p (by omega)).trans (Components.Route.edge q)

theorem Primitive.connected (h : Primitive A) : Components.Irreducible A := by
  obtain ⟨hd,n,hn,p⟩ := h
  refine ⟨hd,?_⟩
  intro i j
  have q : Cyclic.Reach A i j n := by
    unfold Cyclic.Reach mult
    have := p i j
    omega
  exact q.route hn

/-- At each vertex a positive power and its successor are both returns. -/
theorem Primitive.period_one (h : Primitive A) (c : Cyclic.Irreducible A) : c.period = 1 := by
  obtain ⟨_,n,hn,p⟩ := h
  have q (i j) : Cyclic.Reach A i j n := by
    unfold Cyclic.Reach mult
    have := p i j
    omega
  have out := q c.origin c.origin
  rw [show n = n-1+1 by omega] at out
  obtain ⟨k,_,edge⟩ := out.split
  have a := c.divides (q c.origin c.origin)
  have b := c.divides ((q c.origin k).add edge)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right a).mpr b)

/-- A path in the return graph reads as a path of the original graph
whose length is multiplied by the period. -/
theorem Cyclic.Irreducible.expand_reach (c : Cyclic.Irreducible A)
    {u v : Fin c.vertices.length} (r : Cyclic.Reach c.matrix u v n) :
    Cyclic.Reach A (c.vertex u) (c.vertex v) (c.period*n) := by
  induction n generalizing v with
  | zero =>
    rw [r.eq_zero,Nat.mul_zero]
    exact .zero _ _
  | succ n ih =>
    obtain ⟨k,p,q⟩ := r.split
    change 0 < mult c.matrix k v at q
    rw [c.entry] at q
    rw [Nat.mul_succ]
    exact (ih p).add q

theorem Cyclic.Irreducible.primitive_iff_period_one (c : Cyclic.Irreducible A) :
    Primitive A ↔ c.period = 1 := by
  refine ⟨fun h => h.period_one c,?_⟩
  intro p
  have covers (i : Fin d) : ∃ k, c.vertex k = i :=
    (c.vertex_iff i).mpr (by have := c.small i; omega)
  obtain ⟨_,n,hn,pos⟩ := c.primitive
  refine ⟨c.1,n,hn,?_⟩
  intro i j
  obtain ⟨u,rfl⟩ := covers i
  obtain ⟨v,rfl⟩ := covers j
  have t : Cyclic.Reach c.matrix u v n := by
    unfold Cyclic.Reach mult
    have := pos u v
    omega
  have r := c.expand_reach t
  rw [p,Nat.one_mul] at r
  unfold Cyclic.Reach mult at r
  omega

private instance irrDec (A : Mat d d) : Decidable (Components.Irreducible A) := by
  unfold Components.Irreducible
  infer_instance

def isPrimitive (A : Mat d d) : Bool :=
  if h : Components.Irreducible A then (Combine.cyclic h).period == 1 else false

theorem isPrimitive_iff {A : Mat d d} : isPrimitive A = true ↔ Primitive A := by
  unfold isPrimitive
  split
  next h => rw [beq_iff_eq,(Combine.cyclic h).primitive_iff_period_one]
  next h => exact ⟨fun e => Bool.noConfusion e,fun p => (h p.connected).elim⟩

end SFTDimension
