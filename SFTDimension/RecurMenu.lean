import SFTDimension.RecurExtend
namespace SFTDimension.Shear.Recur
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
open VertexRelabel LoopTransfer
variable {d e r f m n : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {A : Mat d d} {B : Mat e e}

def base (c : Layers A n) (x : Wait (A.pow n)) (y : Wait (B.pow n)) : Sheet A B :=
  let s := Watch.Criterion.base c x y
  ⟨s.obs,n,c.pos,x,y,s.exactTest⟩

def bases (A : Mat d d) (B : Mat e e) : List (Sheet A B) :=
  (choices A).filterMap fun i =>
    if h : hasWait (A.pow i.1) = true ∧ hasWait (B.pow i.1) = true then
      some (base i.2 (hasWait_iff.mp h.1) (hasWait_iff.mp h.2))
    else none

theorem bases_cover (c : Layers A n) (le : n ≤ d+1) (x : Wait (A.pow n))
    (y : ∀ i, Reach B i i) : Covered (bases A B) := by
  intro v
  have g := se_power_wait c.pos (B:=B) ⟨_,_,_,v.h⟩ x y
  refine ⟨base c x g,List.mem_filterMap.mpr ⟨_,choice_in c le,?_⟩,?_⟩
  · dsimp only; rw [dif_pos ⟨hasWait_iff.mpr x,hasWait_iff.mpr g⟩]
  · constructor <;> intro i h <;> change i ∈ ([] : List (ZMat d d × ZMat e e)) at h <;> cases h

abbrev Menu := ∀ {d e : Nat} (A : Mat d d) (B : Mat e e), List (Sheet A B)
private instance dec (A B : Mat d e) : Decidable (A = B) :=
  decidable_of_iff (∀ i j, mult A i j = mult B i j)
    ⟨AllSFT.by_mult,fun h => by rw [h]; intros; rfl⟩

def matchAt (g : Menu) (d e r f : Nat) (M : Mat (d+e) (d+e)) (N : Mat (r+f) (r+f))
    (P : Mat d d) (X : Mat d e) (H : Mat e e) (Q : Mat r r) (Y : Mat r f) (G : Mat f f) :
    List (Sheet M N) :=
  if t : M = upper P X H ∧ N = upper Q Y G ∧ isPrimitive P = true ∧ isPrimitive Q = true then
    Eq.mpr (congrArg (fun Z => List (Sheet Z N)) t.1)
      (Eq.mpr (congrArg (fun Z => List (Sheet (upper P X H) Z)) t.2.1)
        ((g H G).map fun s => s.more (isPrimitive_iff.mp t.2.2.1) (isPrimitive_iff.mp t.2.2.2)
          X Y))
  else []

def tryCut (g : Menu) (d e r f : Nat) (M : Mat (d+e) (d+e)) (N : Mat (r+f) (r+f)) :=
  matchAt g d e r f M N (nw M) (ne M) (seBlock M) (nw N) (ne N) (seBlock N)

theorem tryCut_ok (g : Menu) {M : Mat (d+e) (d+e)} {N : Mat (r+f) (r+f)}
    (a : M = upper P X H) (b : N = upper Q Y G) (p : Primitive P) (q : Primitive Q)
    (c : Covered (g H G)) (v : Data M N)
    (j : Carries (down d e) (down r f) v.P) (k : Carries (down r f) (down d e) v.Q) :
    ∃ s ∈ tryCut g d e r f M N, OK s.obs.flags (Transport.ofData v) := by
  subst M N
  obtain ⟨a1,a2,a3⟩ := blocks (X:=X) (P:=P) (H:=H)
  obtain ⟨b1,b2,b3⟩ := blocks (X:=Y) (P:=Q) (H:=G)
  rw [tryCut,a1,a2,a3,b1,b2,b3,matchAt,dif_pos ⟨rfl,rfl,isPrimitive_iff.mpr p,isPrimitive_iff.mpr q⟩]
  exact covered_cut c p q v j k

def cuts (g : Menu) (A : Mat d d) (B : Mat e e) : List (Sheet A B) :=
  (indices (d+1) (d+1)).flatMap fun i =>
    (indices (e+1) (e+1)).flatMap fun j =>
      (names (i.1.val+i.2.val) d).flatMap fun a =>
        (names (j.1.val+j.2.val) e).flatMap fun b =>
          (tryCut g i.1.val i.2.val j.1.val j.2.val (back a A) (back b B)).map
            (fun s => s.change a b)

theorem cuts_mem {m n i j : Nat} {a : Names (m+n) d} {b : Names (i+j) e}
    {g : Menu} {s : Sheet (back a A) (back b B)}
    (h : s ∈ tryCut g m n i j (back a A) (back b B)) : s.change a b ∈ cuts g A B := by
  have := names_le a
  have := names_le b
  refine List.mem_flatMap.mpr ⟨(⟨m,by omega⟩,⟨n,by omega⟩),mem_indices _,?_⟩
  refine List.mem_flatMap.mpr ⟨(⟨i,by omega⟩,⟨j,by omega⟩),mem_indices _,?_⟩
  exact List.mem_flatMap.mpr ⟨a,mem_names a,List.mem_flatMap.mpr
    ⟨b,mem_names b,List.mem_map.mpr ⟨s,h,rfl⟩⟩⟩

def menus : Nat → Menu
  | 0 => bases
  | k+1 => fun A B => bases A B ++ cuts (menus k) A B

def ident (d : Nat) : Names d d := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

theorem align {l : Nat} {C : Mat l l} (p : Primitive P) (y : ∀ i, Reach C i i)
    (v : Data (upper P X H) C) :
    ∃ (i j : Nat) (b : Names (i+j) l) (D : Mat i i) (T : Mat i j) (F : Mat j j)
        (w : Data (upper P X H) (back b C)),
      back b C = upper D T F ∧ Primitive D ∧ (∀ a, Reach F a a) ∧
      w.P = v.P.thenM (duplication (flipped b)) ∧ w.Q = (duplication b).thenM v.Q ∧
      Carries (down d e) (down i j) w.P ∧ Carries (down i j) (down d e) w.Q := by
  have a := v.h
  have cl := down_closed P X H
  obtain ⟨i,j,b,D,T,F,g,t⟩ := split_closed (closed_push cl a.forward)
  obtain ⟨left,right⟩ := rename_carries b t
  have s := compose_se a (rename_zero b C).flip
  have fw : Carries (BridgeEnds.down d e) (BridgeEnds.down i j) (v.P.thenM (duplication (flipped b))) :=
    (carries_push _ _).thenM right
  have bw : Carries (BridgeEnds.down i j) (BridgeEnds.down d e) ((duplication b).thenM v.Q) :=
    left.thenM (carries_se cl a)
  let w : Data (upper P X H) (back b C) := ⟨_,_,_,0,s⟩
  have ueq : w.P = v.P.thenM (duplication (flipped b)) := rfl
  have veq : w.Q = (duplication b).thenM v.Q := rfl
  have ts := s
  rw [g] at ts
  obtain ⟨_,_,_,_,_,_,_,_,u,v⟩ := aligned_parts ts fw bw
  have r (k) : Reach (upper D T F) k k := by
    obtain ⟨n,hn,w⟩ := (y (b.sigma k)).pow
    apply positive_power_reach hn
    rw [←g,pow_back,read_back]; exact w
  refine ⟨_,_,b,D,T,F,w,g,primitive_of_recurrent_se p ?_ u,
    ?_,ueq,veq,fw,bw⟩
  · intro k
    obtain ⟨n,hn,w⟩ := (r (k.castAdd j)).pow
    rw [power_upper,upper_ll] at w
    exact positive_power_reach hn w
  · intro k
    obtain ⟨n,hn,w⟩ := (r (k.natAdd i)).pow
    rw [power_upper,upper_rr] at w
    exact positive_power_reach hn w

theorem menus_cover (x : Shape A) (y : ∀ i, Reach B i i) (k) (le : d ≤ k) :
    Covered (menus k A B) := by
  induction x generalizing e k with
  | stop c l w =>
    have h := bases_cover c l w y
    cases k with
    | zero => exact h
    | succ k =>
      intro v
      obtain ⟨s,t,z⟩ := h v
      exact ⟨s,List.mem_append.mpr (.inl t),z⟩
  | @step d f P X H p _ ih =>
    have := p.1
    cases k with
    | zero => omega
    | succ k =>
      intro v
      obtain ⟨i,j,b,Q,Y,G,w,g,q,gy,fw,bw,u,z⟩ := align p y v
      obtain ⟨s,m,t⟩ := tryCut_ok (menus k) (X:=X) (H:=H) rfl g p q (ih gy k (by omega)) w u z
      let a := ident (d+f)
      refine ⟨s.change a b,List.mem_append.mpr (.inr (cuts_mem (a:=a) (b:=b) m)),?_⟩
      exact change_ok (A:=upper P X H) (B:=B) a b s v w fw bw t

def all (A : Mat d d) (B : Mat e e) :=
  (names d d).flatMap fun a => (menus d (back a A) B).map (fun s => s.change a (ident e))

theorem all_cover (x : Formed A) (y : ∀ i, Reach B i i) : Covered (all A B) := by
  obtain ⟨a,g⟩ := x
  intro v
  let w : Data (back a A) B := ⟨_,_,0,(v.k+v.l),compose_se (rename_zero a A) v.h⟩
  obtain ⟨s,m,h⟩ := menus_cover g y d (Nat.le_refl _) w
  exact ⟨_,List.mem_flatMap.mpr ⟨a,mem_names a,List.mem_map.mpr ⟨s,m,rfl⟩⟩,
    change_ok (A:=A) (B:=B) a (ident e) s v w rfl rfl h⟩

#print axioms all_cover
end SFTDimension.Shear.Recur
