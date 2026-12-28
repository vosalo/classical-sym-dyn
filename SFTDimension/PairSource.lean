import SFTDimension.PairCompress

/-! Drop all the unsupported columns in one restriction. The identity
chain with reverse rectangle B^k restricts on the source side because
every nonzero column of B^k is a nonzero column of R. -/
namespace SFTDimension.ExactPair
open ArithMixDescent Bipartite BridgeTransport MultiBridgeImage

/-- For a directed graph on e vertices, any endpoint of an e-step
path is an endpoint of a path of every length. -/
theorem support_limit {e : Nat} (hit : Nat → Fin e → Prop) (edge : Fin e → Fin e → Prop)
    (base : ∀ i, hit 0 i) (step : ∀ n j, hit (n+1) j ↔ ∃ i, hit n i ∧ edge i j)
    (k : Nat) (j : Fin e) (h : hit e j) : hit k j := by
  classical
  have down (n : Nat) (t : Fin e) (p : hit (n+1) t) : hit n t := by
    induction n generalizing t with
    | zero => exact base t
    | succ n ih =>
      obtain ⟨i,u,v⟩ := (step _ _).mp p
      exact (step _ _).mpr ⟨i,ih i u,v⟩
  have mono {n m : Nat} (le : n ≤ m) (t : Fin e) (p : hit m t) : hit n t := by
    induction m with
    | zero =>
      obtain rfl : n = 0 := by omega
      exact p
    | succ m ih =>
      by_cases z : n = m+1
      · subst n; exact p
      exact ih (by omega) (down m t p)
  apply Classical.byContradiction
  intro off
  have strict (n : Nat) (le : n ≤ e) : ∃ t, hit n t ∧ ¬ hit (n+1) t := by
    apply Classical.byContradiction
    intro eq
    have up (t : Fin e) (p : hit n t) : hit (n+1) t :=
      Classical.byContradiction fun z => eq ⟨t,p,z⟩
    have all (r : Nat) (t : Fin e) (p : hit n t) : hit r t := by
      induction r generalizing t with
      | zero => exact base t
      | succ r ih =>
        obtain ⟨i,u,v⟩ := (step _ _).mp (up t p)
        exact (step _ _).mpr ⟨i,ih i u,v⟩
    exact off (all k j (mono le j h))
  have lost (n : Nat) (le : n ≤ e+1) :
      ∃ l : List (Fin e), l.Nodup ∧ l.length = n ∧ ∀ t ∈ l, ¬ hit n t := by
    induction n with
    | zero => exact ⟨[],by simp⟩
    | succ n ih =>
      obtain ⟨t,p,q⟩ := strict n (by omega)
      obtain ⟨l,nd,len,g⟩ := ih (by omega)
      refine ⟨t::l,List.nodup_cons.mpr ⟨fun z => g t z p,nd⟩,by simp [len],?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|u
      · exact q
      · exact fun v => g i u (down n i v)
  obtain ⟨l,nd,len,_⟩ := lost (e+1) (Nat.le_refl _)
  have w := length_le (ys:=List.finRange e) nd (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange,len] at w
  omega

theorem cols_supported {d e k : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {S : Mat e d} (h : SE A B R S k) :
    ∀ i j, 0 < mult (B.pow e) i j → ∃ t, 0 < mult R t j := by
  let hit (n : Nat) (j : Fin e) := ∃ i, 0 < mult (B.pow n) i j
  let edge (i j : Fin e) := 0 < mult B i j
  have base (i : Fin e) : hit 0 i := ⟨i,by simp [Mat.pow,Mat.id,mult,unitVec]⟩
  have step (n : Nat) (j : Fin e) : hit (n+1) j ↔ ∃ i, hit n i ∧ edge i j := by
    constructor
    · rintro ⟨l,p⟩
      change 0 < mult ((B.pow n).thenM B) l j at p
      obtain ⟨i,u,v⟩ := split_pos p
      exact ⟨i,⟨l,u⟩,v⟩
    · rintro ⟨i,⟨l,u⟩,v⟩
      exact ⟨l,then_pos u v⟩
  intro i j p
  obtain ⟨l,q⟩ := support_limit hit edge base step k j ⟨i,p⟩
  have sr : S.thenM R = B.pow k := Mat.ext (funext h.sr)
  rw [←sr] at q
  obtain ⟨t,_,r⟩ := split_pos q
  exact ⟨t,r⟩

theorem drop_cols_of_support {d e k : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} (fw : R.thenM B = A.thenM R)
    (support : ∀ i j, 0 < mult (B.pow k) i j → ∃ t, 0 < mult R t j) :
    ∃ (f : Nat) (u : Fin f → Fin e),
      PairedProduct (sub u u B) B (sub u id (Mat.id e)) (sub id u (B.pow k)) k ∧
      (sub id u R).thenM (sub u id (Mat.id e)) = R ∧
      Listing ⟨fun i => ∃ j, 0 < mult R j i, fun _ => True⟩ u := by
  let X : Zone e := ⟨fun i => ∃ j, 0 < mult R j i, fun _ => True⟩
  have pow : Links (whole e) X (B.pow k) := by
    intro i j p
    exact ⟨fun _ => support i j p,fun _ => trivial⟩
  have chain : PairedProduct B B (Mat.id e) (B.pow k) k := by
    have p := PairedProduct.padL (.nil B) k
    rw [Nat.zero_add] at p
    exact p
  by_cases z : k = 0
  · subst k
    refine ⟨e,id,?_,?_,?_,fun _ => trivial,fun _ _ => rfl⟩
    · rw [sub_id,sub_id,sub_id]
      exact chain
    · rw [sub_self,sub_id]
      rfl
    · intro i
      exact (pow i i (by simp [Mat.pow,Mat.id,mult,unitVec])).1 trivial
  classical
  have a : Links X X B := by
    intro i j p
    refine ⟨?_,fun _ => trivial⟩
    rintro ⟨l,r⟩
    have q := then_pos r p
    rw [fw] at q
    obtain ⟨t,_,s⟩ := split_pos q
    exact ⟨t,s⟩
  have b : Links (whole e) (whole e) B := by simp [Links,whole]
  have r : Links (whole d) X R := fun i _ p => ⟨fun _ => ⟨i,p⟩,fun _ => trivial⟩
  have t : Links X (whole e) (Mat.id e) := fun _ _ _ => ⟨fun _ => trivial,fun _ => trivial⟩
  let mask (i : Fin e) := decide (X.src i ∧ X.dst i)
  have x : Listing X (kept mask).get := Listing.kept mask (by intro i; simp [mask])
  have pair := restrict_both chain (Nat.pos_of_ne_zero z) a b t pow x (Listing.whole e)
  rw [sub_id] at pair
  refine ⟨_,_,pair,?_,x⟩
  rw [(Listing.whole d).mul x (Listing.whole e) r t,sub_self]
  rfl

theorem drop_cols_exact {d e k : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {S : Mat e d} (fw : R.thenM B = A.thenM R) (sr : S.thenM R = B.pow k) :
    ∃ (f : Nat) (u : Fin f → Fin e),
      PairedProduct (sub u u B) B (sub u id (Mat.id e)) (sub id u (B.pow k)) k ∧
      (sub id u R).thenM (sub u id (Mat.id e)) = R ∧
      Listing ⟨fun i => ∃ j, 0 < mult R j i, fun _ => True⟩ u := by
  apply drop_cols_of_support fw
  intro i j p
  rw [←sr] at p
  obtain ⟨t,_,r⟩ := split_pos p
  exact ⟨t,r⟩

theorem drop_cols_bound {d e k : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {S : Mat e d} (h : SE A B R S k) :
    ∃ (f : Nat) (u : Fin f → Fin e),
      PairedProduct (sub u u B) B (sub u id (Mat.id e)) (sub id u (B.pow e)) e ∧
      (sub id u R).thenM (sub u id (Mat.id e)) = R ∧
      Listing ⟨fun i => ∃ j, 0 < mult R j i, fun _ => True⟩ u := by
  have fw : R.thenM B = A.thenM R := Mat.ext (funext fun x => (h.forward x).symm)
  exact drop_cols_of_support fw (cols_supported h)

#print axioms cols_supported
#print axioms drop_cols_bound

theorem drop_cols {d e k : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}
    (h : SE A B R S k) :
    ∃ (f : Nat) (u : Fin f → Fin e) (Y : Mat f f) (P : Mat f e) (Q : Mat e f) (n : Nat),
      n ≤ k ∧ PairedProduct Y B P Q n ∧ (sub id u R).thenM P = R ∧ Y = sub u u B ∧
      Listing ⟨fun i => ∃ j, 0 < mult R j i, fun _ => True⟩ u := by
  have fw : R.thenM B = A.thenM R := Mat.ext (funext fun x => (h.forward x).symm)
  have sr : S.thenM R = B.pow k := Mat.ext (funext h.sr)
  obtain ⟨f,u,p,q,l⟩ := drop_cols_exact fw sr
  exact ⟨f,u,_,_,_,k,Nat.le_refl _,p,q,rfl,l⟩

#print axioms drop_cols
end SFTDimension.ExactPair
