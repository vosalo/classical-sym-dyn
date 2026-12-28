import SFTDimension.OrderGraph
import SFTDimension.BetweenLattices

/-! 2026-12-26.
A graph chart identifies integral coordinate vectors with actual vectors
in a common ambient rational space. Time/marks are encoded on these
vectors, not on a mere similarity class. Finite graph composition
then represents the prescribed original map.  -/
namespace SFTDimension.OrderGraph.ExactCharts
open Signed
variable {V : Type} {n r : Nat} {T : V → V} {O : Fin r → V → V}

structure Chart (T : V → V) (O : Fin r → V → V) (p : Node n r) where
  embed : Vec n → V
  inject : Function.Injective embed
  time : ∀ x, embed (p.1 x) = T (embed x)
  marks : ∀ i x, embed (p.2 i x) = O i (embed x)

variable {p q s : Node n r}
variable (C : Chart T O p) (D : Chart T O q) (E : Chart T O s)

theorem Chart.iter (k : Nat) (x : Vec n) :
    C.embed (p.1.iter k x) = BetweenLattices.iter T k (C.embed x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change C.embed (p.1 (p.1.iter k x)) = T (BetweenLattices.iter T k (C.embed x))
    rw [C.time,ih]

/-- The factor, after its recorded delay, effects identity on actual
ambient vectors. This characterization avoids defining rational
inverse powers for the graph completeness reasoning. -/
def Matches (u : Transport p.1 q.1) : Prop :=
  ∀ x, D.embed (u.R x) = BetweenLattices.iter T u.k (C.embed x)

theorem compose {u : Transport p.1 q.1} {v : Transport q.1 s.1}
    (hu : Matches C D u) (hv : Matches D E v) :
    Matches C E (u.comp v) := by
  intro x
  change E.embed (v.R (u.R x)) =
    BetweenLattices.iter T (u.k+v.k) (C.embed x)
  rw [hv,hu,BetweenLattices.iter_add]

private theorem iter_inj (inj : Function.Injective T) (k : Nat) :
    Function.Injective (BetweenLattices.iter T k) := by
  induction k with
  | zero => intro _ _ e; exact e
  | succ k ih => intro _ _ e; exact ih (inj e)

theorem reverse {u : Transport p.1 q.1} (hu : Matches C D u)
    (inj : Function.Injective T) : Matches D C u.flip := by
  intro y
  change C.embed (u.S y) = BetweenLattices.iter T u.l (D.embed y)
  apply iter_inj inj u.k
  rw [←hu,u.se.sr,D.iter,←BetweenLattices.iter_add,Nat.add_comm u.l u.k]

/-- Comparing two routes in the same pair of endpoint embeddings
proves exactly the existing Transport.Aligned relation. No premise
on a bounded lag difference or nonnegative entries is needed. -/
theorem aligned {u v : Transport p.1 q.1}
    (hu : Matches C D u) (hv : Matches C D v) : u.Aligned v := by
  refine ⟨v.k,u.k,Nat.add_comm _ _,fun x => ?_⟩
  apply D.inject
  rw [D.iter,D.iter,hu,hv,←BetweenLattices.iter_add,←BetweenLattices.iter_add,
    Nat.add_comm u.k v.k]

/-- Exact elementary transport from integral chart-coordinate maps
F and G. The two ambient-time equations alone imply the four SE
equations by injectivity of the chart embeddings. This handles
lag-zero basis changes and lag-one inclusion/return alike. -/
def transport (F G : ZMat n n) (k l : Nat)
    (hF : ∀ x, D.embed (F x) = BetweenLattices.iter T k (C.embed x))
    (hG : ∀ x, C.embed (G x) = BetweenLattices.iter T l (D.embed x)) :
    Transport p.1 q.1 where
  R := F
  S := G
  k := k
  l := l
  se := by
    constructor
    · intro x
      apply D.inject
      rw [hF,C.time,D.time,hF,BetweenLattices.turn]
    · intro y
      apply C.inject
      rw [hG,D.time,C.time,hG,BetweenLattices.turn]
    · intro x
      apply C.inject
      rw [hG,hF,C.iter,BetweenLattices.iter_add]
    · intro y
      apply D.inject
      rw [hF,hG,D.iter,Nat.add_comm k l,BetweenLattices.iter_add]

private theorem iter_comm (comm : ∀ x, T (O i x) = O i (T x))
    (k : Nat) (x : V) :
    BetweenLattices.iter T k (O i x) = O i (BetweenLattices.iter T k x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [BetweenLattices.iter,BetweenLattices.iter,ih,comm]

theorem marked {u : Transport p.1 q.1} (hu : Matches C D u)
    (hv : Matches D C u.flip) (comm : ∀ i x, T (O i x) = O i (T x)) :
    OrderGraph.marks (q:=p) (s:=q) u := by
  intro i
  constructor
  · apply ZMat.ext; funext x
    apply D.inject
    change D.embed (u.R (p.2 i x)) = D.embed (q.2 i (u.R x))
    rw [hu,C.marks,D.marks,hu,iter_comm (comm i)]
  · apply ZMat.ext; funext y
    apply C.inject
    change C.embed (u.S (q.2 i y)) = C.embed (p.2 i (u.S y))
    have ev : ∀ x, C.embed (u.S x) = BetweenLattices.iter T u.l (D.embed x) := hv
    rw [ev,D.marks,C.marks,ev,iter_comm (comm i)]

/-- Edge legality, with both directions and the actual time offsets.
To use the bounded graph, combine this with GraphRowHeight. -/
theorem transport_marked (F G : ZMat n n) (k l : Nat)
    (hF : ∀ x, D.embed (F x) = BetweenLattices.iter T k (C.embed x))
    (hG : ∀ x, C.embed (G x) = BetweenLattices.iter T l (D.embed x))
    (comm : ∀ i x, T (O i x) = O i (T x)) :
    OrderGraph.marks (q:=p) (s:=q) (transport C D F G k l hF hG) :=
  marked C D hF hG comm

#print axioms compose
#print axioms reverse
#print axioms aligned
#print axioms transport_marked
end SFTDimension.OrderGraph.ExactCharts
