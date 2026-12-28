import SFTDimension.WatchCriterion

namespace SFTDimension.Shear.Watch
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open MultiBridgeImage Bipartite LoopTransfer VertexRelabel
variable {d e r f n : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {A : Mat d d} {B : Mat e e}
private instance dec (A B : Mat d e) : Decidable (A = B) :=
  decidable_of_iff (∀ i j, mult A i j = mult B i j)
    ⟨AllSFT.by_mult,fun h => by rw [h]; intros; rfl⟩

/-- A true bit requires another primitive cut before the clock. -/
inductive Shape : {d e : Nat} → Bool → Mat d d → Mat e e → Prop where
  | stop {d e n} {A : Mat d d} {B : Mat e e} (c : Layers A n)
      (le : n ≤ d+1) (x : Wait (A.pow n)) (y : Wait (B.pow n)) : Shape false A B
  | step {d e r f z} {P : Mat d d} {X : Mat d e} {H : Mat e e}
      {Q : Mat r r} {Y : Mat r f} {G : Mat f f}
      (p : Primitive P) (q : Primitive Q) (x : Rooted P X H) (y : Rooted Q Y G)
      (s : Shape false H G) : Shape z (upper P X H) (upper Q Y G)

structure Result (z : Bool) (A : Mat d d) (B : Mat e e) where
  n : Nat
  c : Criterion A B n
  cls : Shape z A B

def finish (z : Bool) (A : Mat d d) (B : Mat e e) : Option (Result z A B) :=
  if a : z = false then
    (choices A).findSome? fun i =>
      if h : i.1 ≤ d+1 ∧ hasWait (A.pow i.1) = true ∧ hasWait (B.pow i.1) = true then
        some ⟨i.1,Criterion.base i.2 (hasWait_iff.mp h.2.1) (hasWait_iff.mp h.2.2),
          a.symm ▸ Shape.stop i.2 h.1 (hasWait_iff.mp h.2.1) (hasWait_iff.mp h.2.2)⟩
      else none
  else none

def extend (z : Bool) (p : Primitive P) (q : Primitive Q) (x : Rooted P X H) (y : Rooted Q Y G)
    (s : Result false H G) : Result z (upper P X H) (upper Q Y G) where
  n := s.n
  c := s.c.extend p q x y
  cls := .step p q x y s.cls

abbrev Search := ∀ {d e : Nat} (z : Bool) (A : Mat d d) (B : Mat e e), Option (Result z A B)

def stepAt (g : Search) (z : Bool) (d e r f : Nat) (M : Mat (d+e) (d+e)) (N : Mat (r+f) (r+f))
    (P : Mat d d) (X : Mat d e) (H : Mat e e) (Q : Mat r r) (Y : Mat r f) (G : Mat f f) :
    Option (Result z M N) :=
  if t : M = upper P X H ∧ N = upper Q Y G ∧ isPrimitive P = true ∧ isPrimitive Q = true ∧
      connected X H = true ∧ connected Y G = true then
    (g false H G).map fun s =>
      Eq.mpr (congrArg (fun Z => Result z Z N) t.1)
        (Eq.mpr (congrArg (Result z (upper P X H)) t.2.1)
          (extend z (isPrimitive_iff.mp t.2.2.1) (isPrimitive_iff.mp t.2.2.2.1)
            (connected_iff.mp t.2.2.2.2.1) (connected_iff.mp t.2.2.2.2.2) s))
  else none

def splitAt (g : Search) (z : Bool) (d e r f : Nat) (M : Mat (d+e) (d+e)) (N : Mat (r+f) (r+f)) :=
  stepAt g z d e r f M N (nw M) (ne M) (seBlock M) (nw N) (ne N) (seBlock N)

def trial (g : Search) (z : Bool) (M : Mat d d) (N : Mat e e) (a b c t : Nat) :
    Option (Result z M N) :=
  if h : d = a+b then
    if i : e = c+t then
      (h.symm ▸ (i.symm ▸ splitAt g z a b c t : (L : Mat (a+b) (a+b)) → (K : Mat e e) →
        Option (Result z L K)) : (L : Mat d d) → (K : Mat e e) → Option (Result z L K)) M N
    else none
  else none

def parse : Nat → Search
  | 0,_,_,z,M,N => finish z M N
  | k+1,d,e,z,M,N =>
    (finish z M N).or ((indices (d+1) (d+1)).findSome? fun i =>
      (indices (e+1) (e+1)).findSome? fun j => trial (@parse k) z M N i.1.val i.2.val j.1.val j.2.val)

theorem parse_iff {z : Bool} (k : Nat) (le : d ≤ k) :
    (parse k z A B).isSome = true ↔ Shape z A B := by
  refine ⟨fun h => ((parse k z A B).get h).cls,?_⟩
  intro h
  induction h generalizing k with
  | @stop d e n A B c l x y =>
    have t : (finish false A B).isSome = true := by
      rw [finish,dif_pos rfl]
      apply List.findSome?_isSome_iff.mpr
      refine ⟨_,choice_in c l,?_⟩
      dsimp only
      rw [dif_pos ⟨l,hasWait_iff.mpr x,hasWait_iff.mpr y⟩]; rfl
    cases k with
    | zero => exact t
    | succ k => simp [parse,Option.isSome_or,t]
  | @step d e r f z P X H Q Y G p q x y h ih =>
    have := p.1
    cases k with
    | zero => omega
    | succ k =>
      rw [parse,Option.isSome_or]
      apply (Bool.or_eq_true _ _).mpr
      right
      apply List.findSome?_isSome_iff.mpr
      refine ⟨(⟨d,by omega⟩,⟨e,by omega⟩),mem_indices _,?_⟩
      apply List.findSome?_isSome_iff.mpr
      refine ⟨(⟨r,by omega⟩,⟨f,by omega⟩),mem_indices _,?_⟩
      change (trial (@parse k) z (upper P X H) (upper Q Y G) d e r f).isSome = true
      rw [trial,dif_pos rfl,dif_pos rfl]
      obtain ⟨a1,a2,a3⟩ := blocks (X:=X) (P:=P) (H:=H)
      obtain ⟨b1,b2,b3⟩ := blocks (X:=Y) (P:=Q) (H:=G)
      change (splitAt (@parse k) z d e r f (upper P X H) (upper Q Y G)).isSome = true
      rw [splitAt,a1,a2,a3,b1,b2,b3,stepAt,dif_pos ⟨rfl,rfl,isPrimitive_iff.mpr p,isPrimitive_iff.mpr q,
        connected_iff.mpr x,connected_iff.mpr y⟩,Option.isSome_map]
      exact ih k (by omega)

#print axioms parse_iff
end SFTDimension.Shear.Watch
