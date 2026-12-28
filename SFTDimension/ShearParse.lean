import SFTDimension.ShearFinal
import SFTDimension.CycleParse

/-! No chosen ordering or block boundaries are needed for the unmarked decision. -/
namespace SFTDimension.Shear
open Bridge Bipartite LoopTransfer VertexRelabel BridgeDecompose Signed RawMatrixDecision
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

structure Split (A : Mat d d) where
  s : Stack d
  h : s.Valid
  eq : s.mat = A

private instance dec (A B : Mat d e) : Decidable (A = B) :=
  decidable_of_iff (∀ i j, mult A i j = mult B i j)
    ⟨AllSFT.by_mult,fun h => by rw [h]; intros; rfl⟩

private def single (p : Primitive A) : Split A :=
  ⟨.base (mult A),by rw [Stack.Valid,write_mult]; exact p,by rw [Stack.mat,write_mult]⟩

private def extendSplit (p : Primitive A) {X : Mat d e} (x : Rooted A X B) (r : Split B) :
    Split (upper A X B) :=
  ⟨.add (mult A) (mult X) r.s,by
    rw [Stack.Valid,write_mult,write_mult,r.eq]; exact ⟨p,x,r.h⟩,
    by rw [Stack.mat,write_mult,write_mult,r.eq]⟩

private def attempt (g : ∀ {d : Nat} (M : Mat d d), Option (Split M))
    (d e : Nat) (M : Mat (d+e) (d+e)) : Option (Split M) :=
  let P := block M (fun i : Fin d => i.castAdd e) (fun j : Fin d => j.castAdd e)
  let X := block M (fun i : Fin d => i.castAdd e) (fun j : Fin e => j.natAdd d)
  let H := block M (fun i : Fin e => i.natAdd d) (fun j : Fin e => j.natAdd d)
  if ok : M = upper P X H ∧ isPrimitive P = true ∧ connected X H = true then
    (g H).map fun r => Eq.mpr (congrArg Split ok.1)
      (extendSplit (isPrimitive_iff.mp ok.2.1) (connected_iff.mp ok.2.2) r)
  else none

private theorem succeeds (g : ∀ {d : Nat} (M : Mat d d), Option (Split M))
    (p : Primitive A) {X : Mat d e} (x : Rooted A X B) (h : (g B).isSome) :
    (attempt g d e (upper A X B)).isSome := by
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
  · rw [Option.isSome_map,v]; exact h
  next bad => exact (bad (by rw [t,u,v]; exact ⟨rfl,isPrimitive_iff.mpr p,connected_iff.mpr x⟩)).elim

private def trial (g : ∀ {d : Nat} (M : Mat d d), Option (Split M))
    (M : Mat d d) (i j : Nat) : Option (Split M) :=
  if h : d = i+j then (h.symm ▸ @attempt g i j : (N : Mat d d) → Option (Split N)) M
  else none

def parse : Nat → ∀ {d : Nat} (M : Mat d d), Option (Split M)
  | 0,_,_ => none
  | k+1,d,M => if p : isPrimitive M = true then some (single (isPrimitive_iff.mp p))
      else (indices (d+1) (d+1)).findSome? fun q => trial (@parse k) M q.1.val q.2.val

theorem parse_complete {s : Stack d} (h : s.Valid) (k : Nat) (le : d ≤ k) :
    (parse k s.mat).isSome := by
  induction s generalizing k with
  | base P =>
    have := Stack.size h
    cases k with
    | zero => omega
    | succ k => rw [Stack.mat,parse,dif_pos (isPrimitive_iff.mpr h)]; rfl
  | @add d e P X H ih =>
    rw [Stack.Valid] at h
    have := h.1.1
    cases k with
    | zero => omega
    | succ k =>
      rw [parse]
      split
      · rfl
      apply List.findSome?_isSome_iff.mpr
      refine ⟨(⟨d,by omega⟩,⟨e,by omega⟩),mem_indices _,?_⟩
      change (trial (@parse k) (upper (matrix P) (matrix X) H.mat) d e).isSome = true
      unfold trial
      rw [dif_pos rfl]
      exact succeeds (@parse k) h.1 h.2.1 (ih h.2.2 k (by omega))

def Ordered (A : Mat d d) := ∃ (q : Names d d) (s : Stack d), s.Valid ∧ s.mat = back q A

structure Form (A : Mat d d) where
  s : Stack d
  h : s.Valid
  q : Names d d
  eq : s.mat = back q A
  perm : Ordered A
  chain : Strong s.mat A

def arrange (A : Mat d d) : Option (Form A) :=
  (names d d).findSome? fun q =>
    (parse d (back q A)).map fun r =>
      ⟨r.s,r.h,q,r.eq,⟨q,r.s,r.h,r.eq⟩,by rw [r.eq]; exact (backProd q A).strong⟩

theorem arrange_iff (A : Mat d d) : (arrange A).isSome ↔ Ordered A := by
  constructor
  · intro h
    exact ((arrange A).get h).perm
  · rintro ⟨q,s,h,z⟩
    exact List.findSome?_isSome_iff.mpr ⟨q,mem_names q,by
      rw [Option.isSome_map,←z]
      exact parse_complete h _ (Nat.le_refl _)⟩

def raw (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e) : Option Bool :=
  match arrange (matrix P), arrange (matrix Q) with
  | some a, some b => some (a.s.compare b.s a.h b.h).run
  | _, _ => none

theorem raw_spec (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e) :
    match raw P Q with
    | none => ¬ (Ordered (matrix P) ∧ Ordered (matrix Q))
    | some b => Ordered (matrix P) ∧ Ordered (matrix Q) ∧
        (b = true ↔ Topology.Conjugate (matrix P) (matrix Q)) ∧ (b = true ↔ SSE P Q) := by
  unfold raw
  cases a : arrange (matrix P) with
  | none => exact fun m => Bool.noConfusion (show false = true by
      have := (arrange_iff _).mpr m.1; rw [a] at this; exact this)
  | some x =>
    cases b : arrange (matrix Q) with
    | none => exact fun m => Bool.noConfusion (show false = true by
        have := (arrange_iff _).mpr m.2; rw [b] at this; exact this)
    | some y =>
      have t : Strong x.s.mat y.s.mat ↔ Strong (matrix P) (matrix Q) :=
        ⟨fun z => x.chain.symm.trans (z.trans y.chain),fun z => x.chain.trans (z.trans y.chain.symm)⟩
      refine ⟨x.perm,y.perm,?_,?_⟩
      · rw [AllSFT.conjugate_iff,Outcome.run_iff,t]
      · rw [sse_iff,Outcome.run_iff,t]

#print axioms raw
#print axioms raw_spec
end SFTDimension.Shear
