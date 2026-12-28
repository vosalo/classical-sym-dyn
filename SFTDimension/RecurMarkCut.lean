import SFTDimension.RecurChange

/-! Select a cut respected by both maps of a marked equivalence. Only
the leading block on the first side is tested for irreducibility. -/
namespace SFTDimension.Shear.Recur
open Bridge Signed Signed.Effective VertexRelabel LoopTransfer Bipartite
open BridgeEnds BridgeTransport
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

structure Split (v : Data A B) where
  m : Nat
  n : Nat
  r : Nat
  f : Nat
  a : Names (m+n) d
  b : Names (r+f) e
  P : Mat m m
  X : Mat m n
  H : Mat n n
  Q : Mat r r
  Y : Mat r f
  G : Mat f f
  left : back a A = upper P X H
  right : back b B = upper Q Y G
  p : Components.Irreducible P
  fw : Carries (down m n) (down r f) ((duplication a).thenM (v.P.thenM (duplication (flipped b))))
  bw : Carries (down r f) (down m n) ((duplication b).thenM (v.Q.thenM (duplication (flipped a))))

local instance (M N : Mat d e) : Decidable (M = N) :=
  decidable_of_iff (∀ i j, mult M i j = mult N i j)
    ⟨AllSFT.by_mult, fun h => by rw [h]; intros; rfl⟩

local instance (M : Mat d d) : Decidable (Components.Irreducible M) := by
  unfold Components.Irreducible
  infer_instance

local instance (u : Fin d → Bool) (w : Fin e → Bool) (M : Mat d e) :
    Decidable (Carries u w M) := by
  unfold Carries
  infer_instance

private def checkCut (v : Data A B) (m n r f : Nat)
    (a : Names (m+n) d) (b : Names (r+f) e)
    (P : Mat m m) (X : Mat m n) (H : Mat n n)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f) : Option (Split v) :=
  if t : back a A = upper P X H ∧ back b B = upper Q Y G ∧ Components.Irreducible P ∧
      Carries (down m n) (down r f) ((duplication a).thenM (v.P.thenM (duplication (flipped b)))) ∧
      Carries (down r f) (down m n) ((duplication b).thenM (v.Q.thenM (duplication (flipped a)))) then
    some ⟨m,n,r,f,a,b,P,X,H,Q,Y,G,t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2⟩
  else none

private def readCut (v : Data A B) (m n r f : Nat)
    (a : Names (m+n) d) (b : Names (r+f) e) : Option (Split v) :=
  checkCut v m n r f a b (nw (back a A)) (ne (back a A)) (seBlock (back a A))
    (nw (back b B)) (ne (back b B)) (seBlock (back b B))

def select (v : Data A B) : Option (Split v) :=
  (indices (d+1) (d+1)).findSome? fun i =>
    (indices (e+1) (e+1)).findSome? fun j =>
      (names (i.1.val+i.2.val) d).findSome? fun a =>
        (names (j.1.val+j.2.val) e).findSome? fun b =>
          readCut v i.1.val i.2.val j.1.val j.2.val a b

theorem select_some {v : Data A B} (s : Split v) : (select v).isSome = true := by
  obtain ⟨m,n,r,f,a,b,P,X,H,Q,Y,G,l,t,p,fw,bw⟩ := s
  have := names_le a
  have := names_le b
  unfold select
  refine List.findSome?_isSome_iff.mpr ⟨(⟨m,by omega⟩,⟨n,by omega⟩),mem_indices _,?_⟩
  refine List.findSome?_isSome_iff.mpr ⟨(⟨r,by omega⟩,⟨f,by omega⟩),mem_indices _,?_⟩
  refine List.findSome?_isSome_iff.mpr ⟨a,mem_names a,?_⟩
  refine List.findSome?_isSome_iff.mpr ⟨b,mem_names b,?_⟩
  change (readCut v m n r f a b).isSome = true
  obtain ⟨a₁,a₂,a₃⟩ := blocks (X:=X) (P:=P) (H:=H)
  obtain ⟨b₁,b₂,b₃⟩ := blocks (X:=Y) (P:=Q) (H:=G)
  rw [readCut,l,t,a₁,a₂,a₃,b₁,b₂,b₃,checkCut,dif_pos ⟨l,t,p,fw,bw⟩]
  rfl

#print axioms select_some
end SFTDimension.Shear.Recur
