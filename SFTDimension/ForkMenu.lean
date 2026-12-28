import SFTDimension.ForkTrial
import SFTDimension.ForkRead
namespace SFTDimension.Shear
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
variable {d e r f m : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

open VertexRelabel LoopTransfer
variable {A : Mat d d} {B : Mat e e}

def cuts (g : Menu) (A : Mat d d) (B : Mat e e) : List (Panel A B) :=
  (indices (d+1) (d+1)).flatMap fun i =>
    (indices (e+1) (e+1)).flatMap fun j =>
      (names (i.1.val+i.2.val) d).flatMap fun a =>
        (names (j.1.val+j.2.val) e).flatMap fun b =>
          (tryCut g i.1.val i.2.val j.1.val j.2.val (back a A) (back b B)).map
            (fun s => s.change a b)

theorem cuts_mem {m n i j : Nat} {a : Names (m+n) d} {b : Names (i+j) e}
    {g : Menu} {s : Panel (back a A) (back b B)}
    (h : s ∈ tryCut g m n i j (back a A) (back b B)) : s.change a b ∈ cuts g A B := by
  have := names_le a
  have := names_le b
  refine List.mem_flatMap.mpr ⟨(⟨m,by omega⟩,⟨n,by omega⟩),mem_indices _,?_⟩
  refine List.mem_flatMap.mpr ⟨(⟨i,by omega⟩,⟨j,by omega⟩),mem_indices _,?_⟩
  exact List.mem_flatMap.mpr ⟨a,mem_names a,List.mem_flatMap.mpr
    ⟨b,mem_names b,List.mem_map.mpr ⟨s,h,rfl⟩⟩⟩

def menus : Nat → Menu
  | 0 => nilList
  | k+1 => fun A B => nilList A B ++ cuts (menus k) A B

theorem menus_cover (x : Wait A) (y : Wait B) (k) (le : d ≤ k) :
    Covered (menus k A B) := by
  induction k generalizing d e with
  | zero =>
    have : d = 0 := by omega
    subst d
    exact nilCover y
  | succ k ih =>
    intro v
    rw [menus]
    by_cases hz : d = 0
    · subst d
      obtain ⟨s,t,u⟩ := nilCover y v
      exact ⟨s,List.mem_append.mpr (.inl t),u⟩
    obtain ⟨m,n,r,f,a,b,P,X,H,Q,Y,G,w,aa,bb,p,q,fw,bw,c,z⟩ := split_both x y (by omega) v
    have ax : Wait (back a A) := wait_back a x
    have by' : Wait (back b B) := wait_back b y
    have hx : Wait H := Wait.tail (P:=P) (X:=X) (aa ▸ ax)
    have gy : Wait G := Wait.tail (P:=Q) (X:=Y) (bb ▸ by')
    have nm := names_le a
    have mp := p.1
    obtain ⟨s,t,u⟩ := tryCut_ok (menus k) aa bb p q by' (ih hx gy (by omega)) w c z
    exact ⟨s.change a b,List.mem_append.mpr (.inr (cuts_mem t)),change_ok a b s v w fw bw u⟩

def dag (A : Mat d d) (B : Mat e e) : Bool := (menus d A B).any Panel.run

theorem dag_iff (x : Wait A) (y : Wait B) : dag A B = true ↔ Strong A B := by
  rw [dag,List.any_eq_true]
  constructor
  · rintro ⟨s,_,h⟩
    obtain ⟨u,t,k⟩ := s.run_iff.mp h
    obtain ⟨_,_,p,_⟩ := ((s.correct _ t).mp k).2
    exact p.strong
  · intro h
    obtain ⟨D,p⟩ := h.product
    obtain ⟨E,k,a⟩ := BridgeProducts.shift_equivalence p
    let t : Data A B := ⟨D,E,0,k,by simpa using a⟩
    obtain ⟨s,m,b⟩ := menus_cover x y d (Nat.le_refl _) t
    exact ⟨s,m,s.run_iff.mpr ⟨_,b,(s.correct _ _).mpr (Attains.of_product p)⟩⟩

def Panel.check (s : Panel A B) (v : Data A B) :=
  if h : OK s.flags (Transport.ofData v) then s.test _ h else false

def dagMarked (v : Data A B) := (menus d A B).any fun s => s.check v

theorem dagMarked_iff (x : Wait A) (y : Wait B) (v : Data A B) :
    dagMarked v = true ↔ Attains A B (integral v.P) := by
  rw [dagMarked,List.any_eq_true]
  constructor
  · rintro ⟨s,_,a⟩
    unfold Panel.check at a
    split at a
    next t => exact (s.correct _ t).mp a
    contradiction
  · intro a
    obtain ⟨s,m,h⟩ := menus_cover x y d (Nat.le_refl _) v
    refine ⟨s,m,?_⟩
    rw [Panel.check,dif_pos h]
    exact (s.correct _ h).mpr a

#print axioms dag
#print axioms dag_iff
#print axioms dagMarked_iff
end SFTDimension.Shear
