import SFTDimension.ForkCut
import SFTDimension.ForkBoth
import SFTDimension.ForkChange
import SFTDimension.ForkSource
import SFTDimension.ShearSupply

/-! Full component supply over arbitrary reachability orders. -/
namespace SFTDimension.Shear
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open MultiBridgeImage BridgeEnds BridgeTransport Bipartite VertexRelabel LoopTransfer
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e r f l : Nat} {A : Mat d d} {B : Mat e e} {C : Mat l l} {D : Mat l l}
  {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

/-- A vertex inclusion that preserves path counts and includes the
entire communicating class of each vertex in its range. -/
structure Whole (A : Mat d d) (B : Mat e e) where
  name : Fin d → Fin e
  inj : Function.Injective name
  powers : ∀ n i j, mult (A.pow n) i j = mult (B.pow n) (name i) (name j)
  full : ∀ i j, Reach B (name i) j → Reach B j (name i) → ∃ k, name k = j

theorem Whole.reach (a : Whole A B) (i j) :
    Reach A i j ↔ Reach B (a.name i) (a.name j) := by
  constructor
  · intro h
    obtain ⟨n,k,t⟩ := h.pow
    exact positive_power_reach k (by rwa [←a.powers])
  · intro h
    obtain ⟨n,k,t⟩ := h.pow
    exact positive_power_reach k (by rwa [a.powers])

def Whole.comp (a : Whole A B) (b : Whole B C) : Whole A C where
  name i := b.name (a.name i)
  inj := fun _ _ h => a.inj (b.inj h)
  powers n i j := (a.powers n i j).trans (b.powers n _ _)
  full i j p q := by
    obtain ⟨u,rfl⟩ := b.full _ _ p q
    obtain ⟨v,h⟩ := a.full _ _ ((b.reach _ _).mpr p) ((b.reach _ _).mpr q)
    exact ⟨v,congrArg b.name h⟩

def Whole.rename (a : Names r d) (A : Mat d d) : Whole (back a A) A where
  name := a.sigma
  inj := fun i j h => (a.left i).symm.trans ((congrArg a.rho h).trans (a.left j))
  powers n i j := by rw [pow_back,read_back]
  full _ j _ _ := ⟨a.rho j,a.right j⟩

def Whole.head (P : Mat d d) (X : Mat d e) (H : Mat e e) : Whole P (upper P X H) where
  name i := i.castAdd e
  inj := fun _ _ h => Fin.ext (congrArg (@Fin.val (d+e)) h)
  powers n i j := by rw [power_upper,upper_ll]
  full i j _ q := by
    cases j using Fin.addCases with
    | left j => exact ⟨j,rfl⟩
    | right j =>
      have bad := reach_closed (down_closed P X H) q (down_right j)
      rw [down_left] at bad
      contradiction

def Whole.tail (P : Mat d d) (X : Mat d e) (H : Mat e e) : Whole H (upper P X H) where
  name i := i.natAdd d
  inj := by intros i j h; apply Fin.ext; simp [Fin.ext_iff] at h; exact h
  powers n i j := by rw [power_upper,upper_rr]
  full i j p _ := by
    cases j using Fin.addCases with
    | right j => exact ⟨j,rfl⟩
    | left j =>
      have bad := reach_closed (down_closed P X H) p (down_right i)
      rw [down_left] at bad
      contradiction

theorem Whole.component (a : Whole P D) (p : Primitive P) :
    ∃ (U : Component D) (z : Names d U.members.length), P = back z U.matrix := by
  obtain ⟨n,k,c⟩ := powers_positive p
  have reach (i j) : Reach D (a.name i) (a.name j) :=
    (a.reach i j).mp (positive_power_reach k (c n (Nat.le_refl _) i j))
  let t : Fin d := ⟨0,p.1⟩
  let U := Component.atVertex (reach t t)
  have incl (i) : a.name i ∈ U.members := mem_vertices.mpr ⟨reach _ _,reach _ _⟩
  let s := fun i => U.index (a.name i) (incl i)
  have get (i) : U.members.get (s i) = a.name i := U.get_index _ _
  have onto (j : Fin U.members.length) : ∃ i, s i = j := by
    obtain ⟨i,u⟩ := a.full t (U.members.get j) (Component.internal (incl t) (U.members.get_mem j))
      (Component.internal (U.members.get_mem j) (incl t))
    exact ⟨i,U.get_injective ((get _).trans u)⟩
  let r := fun j => Classical.choose (onto j)
  have right (j) : s (r j) = j := Classical.choose_spec (onto j)
  have left (i) : r (s i) = i :=
    a.inj ((get _).symm.trans ((congrArg U.members.get (right (s i))).trans (get _)))
  refine ⟨U,⟨s,r,left,right⟩,?_⟩
  apply AllSFT.by_mult
  intro i j
  rw [read_back,U.mult_matrix]
  change mult P i j = mult D (U.members.get (s i)) (U.members.get (s j))
  rw [get,get]
  exact a.powers 1 i j

def FullBlocks (A : Mat d d) := ∀ n (P : Mat n n), Whole P A → Primitive P →
    ∀ r (Q : Mat r r), Primitive Q → ∀ v : Data P Q, Attains P Q (integral v.P)

theorem FullBlocks.of_components (w : Wait A) (h : ∀ C : Component A, Supplied C.matrix) :
    FullBlocks A := by
  intro n P a p r Q q v
  obtain ⟨U,z,rfl⟩ := a.component p
  have b := (wait_components.mp w).2 U
  have u := compose_se (rename_zero z U.matrix).flip v.h
  let t : Data U.matrix Q := ⟨_,_,0,v.k+v.l,u⟩
  exact Attains.cancel_left (Rename.back_out z U.matrix) v.h.forward (supplied b q (h U) t)

theorem FullBlocks.pull (h : FullBlocks A) (a : Whole B A) : FullBlocks B :=
  fun n P u => h n P (u.comp a)

theorem supply_step (p : Primitive P) (q : Primitive Q)
    (w : Wait (upper P X H)) (g : Wait (upper Q Y G))
    (h : FullBlocks (upper P X H))
    (ih : Wait H → Wait G → FullBlocks H → ∀ v : Data H G, Attains H G (integral v.P))
    (v : Data (upper P X H) (upper Q Y G))
    (c : Carries (down d e) (down r f) v.P) (z : Carries (down r f) (down d e) v.Q) :
    Attains (upper P X H) (upper Q Y G) (integral v.P) := by
  obtain ⟨D,T,E,F,U,J,a,b,k,l⟩ := aligned_parts v.h c z
  have t : Preserves (Transport.ofData v) :=
    ⟨by change Tri (integral v.P); rw [a]; exact tri_upper _ _ _,
     by change Tri (integral v.Q); rw [b]; exact tri_upper _ _ _⟩
  apply (fork_iff p q g t (keeps_nat.mpr (fan_carries p v.h z))
    (keeps_nat.mpr (fan_carries q v.h.flip c))).mpr
  change Attains P Q (src (integral v.P)) ∧ Attains H G (dst (integral v.P))
  rw [a,src_upper,dst_upper]
  exact ⟨h _ P (Whole.head P X H) p _ Q q ⟨D,F,v.k,v.l,k⟩,
    ih w.tail g.tail (h.pull (Whole.tail P X H)) ⟨E,J,v.k,v.l,l⟩⟩

private theorem fit {a b : Nat} (f : Fin a → Fin b) (h : Function.Injective f) : a ≤ b := by
  have aux : ∀ L : List (Fin b), (∀ i, f i ∈ L) → a ≤ L.length := by
    induction a with
    | zero => intro L _; omega
    | succ a ih =>
      intro L mem
      let z : Fin (a+1) := ⟨a,by omega⟩
      let q := fun i : Fin a => f i.castSucc
      have inj : Function.Injective q := fun _ _ e => Fin.castSucc_inj.mp (h e)
      have good (i : Fin a) : q i ∈ L.erase (f z) := by
        have ne : f i.castSucc ≠ f z := fun e => Nat.ne_of_lt i.isLt (congrArg Fin.val (h e))
        exact (List.mem_erase_of_ne ne).mpr (mem _)
      have k := ih q inj _ good
      rw [List.length_erase_of_mem (mem z)] at k
      have := List.length_pos_of_mem (mem z)
      omega
  simpa using aux (List.finRange b) (fun i => List.mem_finRange _)

theorem FullBlocks.attains (w : Wait A) (g : Wait B) (h : FullBlocks A) (v : Data A B) :
    Attains A B (integral v.P) := by
  induction d using Nat.strongRecOn generalizing e with
  | ind d ih =>
    by_cases pos : 0 < d
    · obtain ⟨m,n,r,f,a,b,P,X,H,Q,Y,G,t,k,l,p,q,u,_,c,z⟩ := split_both w g pos v
      have le : m+n ≤ d := fit a.sigma (Whole.rename a A).inj
      have lt : n < d := by have := p.1; omega
      apply (rebase (backProd a A) (Rename.back_out b B) v.h.forward).mp
      change Attains (back a A) (back b B)
        (integral ((duplication a).thenM (v.P.thenM (duplication (flipped b)))))
      rw [←u]
      have x : Wait (back a A) := wait_back a w
      have y : Wait (back b B) := wait_back b g
      have h' := h.pull (Whole.rename a A)
      obtain ⟨R,S,u1,u2,tv⟩ := t
      change Attains (back a A) (back b B) (integral R)
      rw [k] at x h' tv ⊢
      rw [l] at y tv ⊢
      exact supply_step p q x y h' (fun s t h v => ih n lt s t h v) ⟨R,S,u1,u2,tv⟩ c z
    · have eq : v.P.thenM v.Q = A := by
        apply AllSFT.by_mult; intro i _; exact (pos (Nat.zero_lt_of_lt i.isLt)).elim
      have rev : v.Q.thenM v.P = B := by
        apply AllSFT.by_mult; intro i _
        obtain ⟨j,k⟩ := recurrent_row g.recurs (v.k+v.l) i
        rw [←show v.Q.thenM v.P = B.pow (v.k+v.l) from Mat.ext (funext v.h.sr)] at k
        obtain ⟨x,_⟩ := split_pos k
        exact (pos (Nat.zero_lt_of_lt x.isLt)).elim
      exact Attains.of_product (.edge (elementary_of_factors _ _ eq rev))

theorem fork_supplied (w : Wait A) (g : Wait B) (h : ∀ C : Component A, Supplied C.matrix)
    (v : Data A B) : Attains A B (integral v.P) :=
  FullBlocks.attains w g (FullBlocks.of_components w h) v

theorem fork_every_map (w : Wait A) (g : Wait B) (h : ∀ C : Component A, Supplied C.matrix)
    (u : Iso A B) : ∃ F : BlockIso A B, canonical F = u.act := by
  obtain ⟨R,S,k,l,a,z⟩ := present u
  rw [z,realizes_iff_path]
  exact (attain_path (map_rep R a.forward k) a.forward).mp (fork_supplied w g h ⟨R,S,k,l,a⟩)

theorem fork_ordinary_iff (w : Wait A) (g : Wait B) (h : ∀ C : Component A, Supplied C.matrix) :
    (∃ R S n, SE A B R S n) ↔ Strong A B := by
  constructor
  · rintro ⟨R,S,n,a⟩
    obtain ⟨_,_,u,_⟩ := (fork_supplied w g h ⟨R,S,n,0,a⟩).2
    exact u.strong
  · intro u
    obtain ⟨R,p⟩ := u.product
    obtain ⟨S,n,k⟩ := BridgeProducts.shift_equivalence p
    exact ⟨R,S,n,k⟩

#print axioms fork_supplied
#print axioms fork_every_map
#print axioms fork_ordinary_iff
end SFTDimension.Shear
