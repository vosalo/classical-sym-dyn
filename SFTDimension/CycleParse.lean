import SFTDimension.CycleDecision

/-! Recognition and normalization for arbitrary vertex numbering, including
zero blocks anywhere in the partial order. -/
namespace SFTDimension.CycleFire
open Bridge Bipartite LoopTransfer VertexRelabel BridgeDecompose
variable {d e n : Nat} {A : Mat d d} {B : Mat e e}

inductive Blocks (n : Nat) : {d : Nat} → Mat d d → Prop where
  | empty (A : Mat 0 0) : Blocks n A
  | step {d e : Nat} {P : Mat d d} {H : Mat e e} (a : Blocks n P) (pos : 0 < e)
      (b : H = zero e e ∨ H.pow n = Mat.id e) (X : Mat d e) : Blocks n (upper P X H)

structure Normal (n : Nat) (A : Mat d d) where
  size : Nat
  core : Mat size size
  good : Tower n core
  chain : Strong core A

private def appendCol (Q : Mat d d) (X : Mat d e) : Mat d (d+e) where
  act x := cat (Q x) (X x)
  add x y i := by
    cases i using Fin.addCases with
    | left i => simp only [cat,Fin.addCases_left]; exact Q.add _ _ _
    | right i => simp only [cat,Fin.addCases_right]; exact X.add _ _ _
  pos x h i := by
    cases i using Fin.addCases with
    | left i => simp only [cat,Fin.addCases_left]; exact Q.pos _ h _
    | right i => simp only [cat,Fin.addCases_right]; exact X.pos _ h _

-- A computable forward rectangle is needed for pulling subsequent columns.
structure Record (n : Nat) (A : Mat d d) where
  size : Nat
  core : Mat size size
  factor : Mat size d
  good : Tower n core
  chain : Product core A factor
  blocks : Blocks n A

private instance dec (A B : Mat d e) : Decidable (A = B) :=
  decidable_of_iff (∀ i j, mult A i j = mult B i j)
    ⟨AllSFT.by_mult,fun h => by rw [h]; intros; rfl⟩

private def extend (r : Record n A) (X : Mat d e) (H : Mat e e) (p : 0 < e)
    (b : H = zero e e ∨ H.pow n = Mat.id e) : Record n (upper A X H) :=
  if z : H = zero e e then
    ⟨r.size,r.core,r.factor.thenM (appendCol A X),r.good,by
      rw [z]
      apply r.chain.append
      refine .edge (elementary_of_factors _ (BridgeUnpad.takeLeft d e) ?_ ?_)
      · apply Mat.ext
        funext x
        exact top_cat (A x) (X x)
      · apply Mat.ext
        funext x
        simp [appendCol,Mat.thenM,BridgeUnpad.takeLeft,upper,zero],
      .step r.blocks p b _⟩
  else
    ⟨r.size+e,upper r.core (r.factor.thenM X) H,upper r.factor (zero _ _) (Mat.id e),
      .add r.good (b.resolve_left z) _,liftChain r.chain X H,.step r.blocks p b _⟩

private def attempt (n : Nat) (g : ∀ {d : Nat} (M : Mat d d), Option (Record n M))
    (d e : Nat) (M : Mat (d+e) (d+e)) : Option (Record n M) :=
  let P := block M (fun i : Fin d => i.castAdd e) (fun j : Fin d => j.castAdd e)
  let X := block M (fun i : Fin d => i.castAdd e) (fun j : Fin e => j.natAdd d)
  let H := block M (fun i : Fin e => i.natAdd d) (fun j : Fin e => j.natAdd d)
  if ok : M = upper P X H ∧ 0 < e ∧ (H = zero e e ∨ H.pow n = Mat.id e) then
    (g P).map fun r => Eq.mpr (congrArg (Record n) ok.1) (extend r X H ok.2.1 ok.2.2)
  else none

private theorem succeeds (g : ∀ {d : Nat} (M : Mat d d), Option (Record n M))
    (p : 0 < e) (b : B = zero e e ∨ B.pow n = Mat.id e)
    (X : Mat d e) (h : (g A).isSome) :
    (attempt n g d e (upper A X B)).isSome := by
  have t : block (upper A X B) (fun i : Fin d => i.castAdd e)
      (fun j : Fin d => j.castAdd e) = A := by
    apply AllSFT.by_mult; intro i j; rw [block_mult,tl]
  have u : block (upper A X B) (fun i : Fin d => i.castAdd e)
      (fun j : Fin e => j.natAdd d) = X := by
    apply AllSFT.by_mult; intro i j; rw [block_mult,tr]
  have v : block (upper A X B) (fun i : Fin e => i.natAdd d)
      (fun j : Fin e => j.natAdd d) = B := by
    apply AllSFT.by_mult; intro i j; rw [block_mult,br]
  unfold attempt
  dsimp only
  split
  · rw [Option.isSome_map,t]; exact h
  next bad => exact (bad (by rw [t,u,v]; exact ⟨rfl,p,b⟩)).elim

private def trial (n : Nat) (g : ∀ {d : Nat} (M : Mat d d), Option (Record n M))
    (M : Mat d d) (i j : Nat) : Option (Record n M) :=
  if h : d = i+j then (h.symm ▸ @attempt n g i j : (N : Mat d d) → Option (Record n N)) M
  else none

def parse (n : Nat) : Nat → ∀ {d : Nat} (M : Mat d d), Option (Record n M)
  | 0,_,_ => none
  | _+1,0,M => some ⟨0,M,Mat.id _,.empty _,.nil _,.empty _⟩
  | k+1,d+1,M => (indices (d+2) (d+2)).findSome? fun q =>
      trial n (@parse n k) M q.1.val q.2.val

private theorem recursive (k : Nat) (M : Mat d d) (p : 0 < d) :
    parse n (k+1) M = (indices (d+1) (d+1)).findSome? fun q =>
      trial n (@parse n k) M q.1.val q.2.val := by
  cases d with
  | zero => omega
  | succ => rfl

theorem complete (h : Blocks n A) (k : Nat) (le : d < k) : (parse n k A).isSome := by
  induction h generalizing k with
  | empty => cases k with
    | zero => omega
    | succ => rfl
  | @step d e P H a p b X ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [recursive k _ (by omega)]
      apply List.findSome?_isSome_iff.mpr
      refine ⟨(⟨d,by omega⟩,⟨e,by omega⟩),mem_indices _,?_⟩
      change (trial n (@parse n k) (upper P X H) d e).isSome = true
      unfold trial
      rw [dif_pos rfl]
      exact succeeds (@parse n k) p b X (ih k (by omega))

def Presented (n : Nat) (A : Mat d d) := ∃ q : Names d d, Blocks n (back q A)

def prepare (n : Nat) (A : Mat d d) : Option {_x : Normal n A // Presented n A} :=
  (names d d).findSome? fun q =>
    (parse n (d+1) (back q A)).map fun r =>
      ⟨⟨r.size,r.core,r.good,r.chain.strong.trans (backProd q A).strong⟩,q,r.blocks⟩

theorem prepare_iff (n : Nat) (A : Mat d d) :
    (prepare n A).isSome ↔ Presented n A := by
  constructor
  · intro h
    exact ((prepare n A).get h).property
  · rintro ⟨q,h⟩
    exact List.findSome?_isSome_iff.mpr ⟨q,mem_names q,by
      rw [Option.isSome_map]
      exact complete h _ (Nat.lt_succ_self _)⟩

#print axioms prepare_iff
end SFTDimension.CycleFire
