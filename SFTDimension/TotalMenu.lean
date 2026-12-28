import SFTDimension.TotalChange
import SFTDimension.TotalHead
import SFTDimension.TotalJoin

namespace SFTDimension.Shear.Full
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
open VertexRelabel LoopTransfer
variable {d e r f m n : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {A : Mat d d} {B : Mat e e}

local instance (M N : Mat d e) : Decidable (M = N) :=
  decidable_of_iff (∀ i j, mult M i j = mult N i j)
    ⟨AllSFT.by_mult, fun h => by rw [h]; intros; rfl⟩

local instance (M : Mat d d) : Decidable (Components.Irreducible M) := by
  unfold Components.Irreducible
  infer_instance

def matchAt (g : Family n) (d e r f : Nat) (M : Mat (d+e) (d+e)) (N : Mat (r+f) (r+f))
    (P : Mat d d) (X : Mat d e) (H : Mat e e) (Q : Mat r r) (Y : Mat r f) (G : Mat f f) :
    List (Probe n M N) :=
  if t : M = upper P X H ∧ N = upper Q Y G ∧ Components.Irreducible P ∧ 0 < n ∧
      hasWait ((upper Q Y G).pow n) = true then
    Eq.mpr (congrArg (fun Z => List (Probe n Z N)) t.1)
      (Eq.mpr (congrArg (fun Z => List (Probe n (upper P X H) Z)) t.2.1)
        ((heads n P Q).flatMap fun s => (g H G).map fun u =>
          join s u t.2.2.1 X Y t.2.2.2.1 (hasWait_iff.mp t.2.2.2.2)))
  else []

def tryCut (g : Family n) (d e r f : Nat) (M : Mat (d+e) (d+e)) (N : Mat (r+f) (r+f)) :=
  matchAt g d e r f M N (nw M) (ne M) (seBlock M) (nw N) (ne N) (seBlock N)

theorem tryCut_ok (g : Family n) {M : Mat (d+e) (d+e)} {N : Mat (r+f) (r+f)}
    (a : M = upper P X H) (b : N = upper Q Y G)
    (p : Components.Irreducible P) (q : Components.Irreducible Q)
    (hn : 0 < n) (x : Wait (P.pow n)) (w : Wait (N.pow n)) (c : Covers (g H G))
    (v : Data M N) (dv : n ∣ v.k+v.l)
    (j : Carries (down d e) (down r f) v.P) (k : Carries (down r f) (down d e) v.Q) :
    ∃ s ∈ tryCut g d e r f M N, OK s.flags (Transport.ofData v) := by
  subst M N
  obtain ⟨a1,a2,a3⟩ := blocks (X:=X) (P:=P) (H:=H)
  obtain ⟨b1,b2,b3⟩ := blocks (X:=Y) (P:=Q) (H:=G)
  rw [tryCut,a1,a2,a3,b1,b2,b3,matchAt,dif_pos ⟨rfl,rfl,p,hn,hasWait_iff.mpr w⟩]
  obtain ⟨s,u,t,i,z⟩ := split_cover (heads_cover p q x) c v dv j k
  exact ⟨join s t p X Y hn w,List.mem_flatMap.mpr ⟨s,u,List.mem_map.mpr ⟨t,i,rfl⟩⟩,z⟩

def cuts (g : Family n) (A : Mat d d) (B : Mat e e) : List (Probe n A B) :=
  (indices (d+1) (d+1)).flatMap fun i =>
    (indices (e+1) (e+1)).flatMap fun j =>
      (names (i.1.val+i.2.val) d).flatMap fun a =>
        (names (j.1.val+j.2.val) e).flatMap fun b =>
          (tryCut g i.1.val i.2.val j.1.val j.2.val (back a A) (back b B)).map
            (fun s => s.change a b)

theorem cuts_mem {m l i j : Nat} {a : Names (m+l) d} {b : Names (i+j) e}
    {g : Family n} {s : Probe n (back a A) (back b B)}
    (h : s ∈ tryCut g m l i j (back a A) (back b B)) : s.change a b ∈ cuts g A B := by
  have := names_le a
  have := names_le b
  refine List.mem_flatMap.mpr ⟨(⟨m,by omega⟩,⟨l,by omega⟩),mem_indices _,?_⟩
  refine List.mem_flatMap.mpr ⟨(⟨i,by omega⟩,⟨j,by omega⟩),mem_indices _,?_⟩
  exact List.mem_flatMap.mpr ⟨a,mem_names a,List.mem_flatMap.mpr
    ⟨b,mem_names b,List.mem_map.mpr ⟨s,h,rfl⟩⟩⟩

def menus (n : Nat) : Nat → Family n
  | 0 => emptyList n
  | k+1 => fun A B => emptyList n A B ++ cuts (menus n k) A B

theorem menus_cover (hn : 0 < n) (x : Wait (A.pow n)) (y : Wait (B.pow n)) (k) (le : d ≤ k) :
    Covers (menus n k A B) := by
  induction k generalizing d e with
  | zero =>
    have : d = 0 := by omega
    subst d
    exact emptyCover (Watch.Criterion.recurrent hn y)
  | succ k ih =>
    intro v dv
    rw [menus]
    have rx := Watch.Criterion.recurrent hn x
    have ry := Watch.Criterion.recurrent hn y
    by_cases hz : d = 0
    · subst d
      obtain ⟨s,t,u⟩ := emptyCover (n:=n) ry v dv
      exact ⟨s,List.mem_append.mpr (.inl t),u⟩
    obtain ⟨m,l,r,f,a,b,P,X,H,Q,Y,G,w,aa,bb,p,q,fw,bw,c,z⟩ :=
      Recur.split_both (Recur.split_irr (by omega) rx) ry v
    have ax : Wait ((back a A).pow n) := by rw [pow_back]; exact wait_back a x
    have by' : Wait ((back b B).pow n) := by rw [pow_back]; exact wait_back b y
    rw [aa] at ax
    have ax' := wait_cut ax
    have gy : Wait (G.pow n) := (wait_cut (P:=Q) (X:=Y) (H:=G) (bb ▸ by')).2
    have nm := names_le a
    have mp := p.1
    have se := compose_se (compose_se (rename_zero a A) v.h) (rename_zero b B).flip
    rw [Nat.zero_add,Nat.add_zero] at se
    let j : Data (back a A) (back b B) := ⟨_,_,v.k,v.l,se⟩
    rw [fw] at c
    rw [bw] at z
    obtain ⟨s,t,u⟩ := tryCut_ok (menus n k) aa bb p q hn ax'.1 by'
      (ih ax'.2 gy (by omega)) j dv c z
    exact ⟨s.change a b,List.mem_append.mpr (.inr (cuts_mem t)),change_ok a b s v j rfl rfl u⟩

#print axioms menus_cover
end SFTDimension.Shear.Full
