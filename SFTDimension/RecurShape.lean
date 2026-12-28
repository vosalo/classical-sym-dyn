import SFTDimension.WatchFinal

/-! Primitive initial blocks may be removed repeatedly in a single vertex order.
The remaining block must admit a bounded clock with eventual returns. -/
namespace SFTDimension.Shear.Recur
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open MultiBridgeImage Bipartite LoopTransfer VertexRelabel
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

inductive Shape : {d : Nat} → Mat d d → Prop where
  | stop {d n} {A : Mat d d} (c : Layers A n) (le : n ≤ d+1) (x : Wait (A.pow n)) : Shape A
  | step {d e} {P : Mat d d} {X : Mat d e} {H : Mat e e}
      (p : Primitive P) (s : Shape H) : Shape (upper P X H)

namespace Shape

theorem clock (s : Shape A) : ∃ n, 0 < n ∧ Wait (A.pow n) := by
  induction s with
  | stop c _ x => exact ⟨_,c.pos,x⟩
  | @step d e P X H p _ ih =>
    obtain ⟨n,hn,w⟩ := ih
    exact ⟨n,hn,Watch.wait_root hn p X w⟩

theorem recurrent (s : Shape A) : ∀ i, Reach A i i := by
  obtain ⟨_,hn,w⟩ := s.clock
  exact Watch.Criterion.recurrent hn w

private instance dec (A B : Mat d e) : Decidable (A = B) :=
  decidable_of_iff (∀ i j, mult A i j = mult B i j)
    ⟨AllSFT.by_mult,fun h => by rw [h]; intros; rfl⟩

def finish (A : Mat d d) : Option (PLift (Shape A)) :=
  (choices A).findSome? fun i =>
    if h : i.1 ≤ d+1 ∧ hasWait (A.pow i.1) = true then
      some ⟨.stop i.2 h.1 (hasWait_iff.mp h.2)⟩
    else none

abbrev Search := ∀ {d : Nat} (A : Mat d d), Option (PLift (Shape A))

def stepAt (g : Search) (d e : Nat) (M : Mat (d+e) (d+e))
    (P : Mat d d) (X : Mat d e) (H : Mat e e) : Option (PLift (Shape M)) :=
  if t : M = upper P X H ∧ isPrimitive P = true then
    (g H).map fun s => ⟨t.1.symm ▸ Shape.step (X:=X) (isPrimitive_iff.mp t.2) s.down⟩
  else none

def splitAt (g : Search) (d e : Nat) (M : Mat (d+e) (d+e)) :=
  stepAt g d e M (nw M) (ne M) (seBlock M)

def trial (g : Search) (M : Mat d d) (a b : Nat) : Option (PLift (Shape M)) :=
  if h : d = a+b then
    (h.symm ▸ splitAt g a b : (L : Mat d d) → Option (PLift (Shape L))) M
  else none

def parse : Nat → Search
  | 0,_,M => finish M
  | k+1,d,M =>
    (finish M).or ((indices (d+1) (d+1)).findSome? fun i => trial (@parse k) M i.1.val i.2.val)

theorem parse_iff (k : Nat) (le : d ≤ k) : (parse k A).isSome = true ↔ Shape A := by
  refine ⟨fun h => ((parse k A).get h).down,?_⟩
  intro s
  induction s generalizing k with
  | @stop d n A c l x =>
    have t : (finish A).isSome = true := by
      rw [finish]
      apply List.findSome?_isSome_iff.mpr
      refine ⟨_,choice_in c l,?_⟩
      dsimp only
      rw [dif_pos ⟨l,hasWait_iff.mpr x⟩]; rfl
    cases k with
    | zero => exact t
    | succ k => simp [parse,Option.isSome_or,t]
  | @step d e P X H p _ ih =>
    have := p.1
    cases k with
    | zero => omega
    | succ k =>
      rw [parse,Option.isSome_or]
      apply (Bool.or_eq_true _ _).mpr
      right
      apply List.findSome?_isSome_iff.mpr
      refine ⟨(⟨d,by omega⟩,⟨e,by omega⟩),mem_indices _,?_⟩
      change (trial (@parse k) (upper P X H) d e).isSome = true
      rw [trial,dif_pos rfl]
      obtain ⟨a,b,c⟩ := blocks (X:=X) (P:=P) (H:=H)
      change (splitAt (@parse k) d e (upper P X H)).isSome = true
      rw [splitAt,a,b,c,stepAt,dif_pos ⟨rfl,isPrimitive_iff.mpr p⟩,Option.isSome_map]
      exact ih k (by omega)

end Shape

def Formed (A : Mat d d) := ∃ a : Names d d, Shape (back a A)
def detects (A : Mat d d) := (names d d).any fun a => (Shape.parse d (back a A)).isSome

theorem detects_iff : detects A = true ↔ Formed A := by
  rw [detects,List.any_eq_true]
  exact ⟨fun ⟨a,_,h⟩ => ⟨a,(Shape.parse_iff _ (Nat.le_refl _)).mp h⟩,
    fun ⟨a,h⟩ => ⟨a,mem_names a,(Shape.parse_iff _ (Nat.le_refl _)).mpr h⟩⟩

def Domain (A : Mat d d) := Formed (prune A).M
def guard (A : Mat d d) := detects (prune A).M

theorem guard_iff : guard A = true ↔ Domain A := detects_iff

theorem of_shape (s : Shape A) : Domain A := by
  unfold Domain
  rw [prune]
  split
  · let a : Names d d := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
    have eq : back a A = A := by apply mat_ext; intro i j; rw [read_back]; rfl
    exact ⟨a,by change Shape (back a A); rw [eq]; exact s⟩
  next v h =>
    have u : ¬ Reach A v v :=
      of_decide_eq_true (List.find?_some (p:=fun i => decide (¬ Reach A i i)) h)
    exact (u (s.recurrent v)).elim

theorem of_watch_shape {z : Bool} (s : Watch.Shape z A B) : Shape A := by
  induction s with
  | stop c l x _ => exact .stop c l x
  | step p _ _ _ _ ih => exact .step p ih

theorem watch (x : Watch.Domain A) : Domain A := by
  obtain ⟨a,s⟩ := x
  exact ⟨a,of_watch_shape s⟩

#print axioms guard_iff
#print axioms of_shape
#print axioms watch
end SFTDimension.Shear.Recur
