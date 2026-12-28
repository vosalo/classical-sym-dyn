import SFTDimension.ForkLCM

/-! A single correspondence must preserve all path residues, even
between incomparable recurrent classes of a power. -/
namespace SFTDimension.Shear
open Bipartite Components BridgeTransport MultiBridgeImage LocalDecision
variable {d e p m r : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

def Routes (A : Mat d d) (p r : Nat) (i j : Fin d) :=
  ∃ n, Cyclic.Reach A i j (n*p+r)

theorem routes_iff {i j : Fin d} :
    Routes A p r i j ↔ ∃ k, (i = k ∨ Reach (A.pow p) i k) ∧ Cyclic.Reach A k j r := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨k,u,v⟩ := h.split
    refine ⟨k,?_,v⟩
    by_cases hn : n = 0
    · subst n; rw [Nat.zero_mul] at u; exact .inl u.eq_zero
    exact .inr (positive_power_reach (n:=n) (by omega) (by rwa [CycleFire.pow_mul]))
  · rintro ⟨k,h,v⟩
    rcases h with rfl|a
    · exact ⟨0,by simpa using v⟩
    obtain ⟨n,_,z⟩ := a.pow
    rw [CycleFire.pow_mul] at z
    exact ⟨n,(show Cyclic.Reach A i k (n*p) from z).add v⟩

instance (A : Mat d d) (p r : Nat) (i j) : Decidable (Routes A p r i j) :=
  decidable_of_iff _ routes_iff.symm

def Partners (R : Mat d e) (S : Mat e d) (A : Mat d d) (p : Nat) (i : Fin d) (j : Fin e) :=
  0 < mult R i j ∧ ∃ t, 0 < mult (S.thenM (A.pow (t*p))) j i

theorem long_loop (hp : 0 < p) (h : ∀ i, Reach A i i) (dv : p ∣ m) (i : Fin d) :
    ∃ t, Cyclic.Reach A i i (m+t*p) := by
  obtain ⟨k,hk⟩ := dv
  obtain ⟨n,hn,z⟩ := (power_recurrent hp h i).pow
  have v := (show Cyclic.Reach (A.pow p) i i n from z).repeat k
  rw [Cyclic.Reach,CycleFire.pow_mul] at v
  refine ⟨n*k-k,?_⟩
  rw [hk,Nat.mul_comm p k,←Nat.add_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left k hn)]
  exact v

theorem partners_total (hp : 0 < p) (x : ∀ i, Reach A i i) (y : ∀ i, Reach B i i)
    (a : SE A B R S m) (dv : p ∣ m) :
    (∀ i, ∃ j, Partners R S A p i j) ∧ (∀ j, ∃ i, Partners R S A p i j) := by
  constructor
  · intro i
    obtain ⟨t,z⟩ := long_loop hp x dv i
    have eq : R.thenM (S.thenM (A.pow (t*p))) = A.pow (m+t*p) := by
      apply Mat.ext; funext w
      rw [Mat.pow_add,←a.rs]; rfl
    rw [Cyclic.Reach,←eq] at z
    obtain ⟨j,g,h⟩ := split_pos z
    exact ⟨j,g,t,h⟩
  · intro j
    obtain ⟨t,z⟩ := long_loop hp y dv j
    have eq : (S.thenM (A.pow (t*p))).thenM R = B.pow (m+t*p) := by
      apply Mat.ext; funext w
      change R (A.pow (t*p) (S w)) = _
      rw [Dim.commute_pow R a.forward,a.sr,B.pow_add m]
    rw [Cyclic.Reach,←eq] at z
    obtain ⟨i,g,h⟩ := split_pos z
    exact ⟨i,h,t,g⟩

theorem partners_routes (a : SE A B R S m) (dv : p ∣ m)
    {i k : Fin d} {j l : Fin e} (u : Partners R S A p i j) (v : Partners R S A p k l) :
    Routes A p r i k ↔ Routes B p r j l := by
  obtain ⟨q,hq⟩ := dv
  obtain ⟨f,t,g⟩ := u
  obtain ⟨b,w,c⟩ := v
  constructor
  · rintro ⟨n,z⟩
    have eq : ((S.thenM (A.pow (t*p))).thenM (A.pow (n*p+r))).thenM R =
        B.pow (m+(t*p+(n*p+r))) := by
      apply Mat.ext; funext x
      change R (A.pow (n*p+r) (A.pow (t*p) (S x))) = _
      rw [←A.pow_add,Dim.commute_pow R a.forward,a.sr,B.pow_add m]
    have a' := then_pos (then_pos g z) b
    rw [eq,hq,Nat.mul_comm p q] at a'
    exact ⟨q+(t+n),by simpa only [Nat.add_mul,Nat.add_assoc] using a'⟩
  · rintro ⟨n,z⟩
    have eq : (R.thenM (B.pow (n*p+r))).thenM (S.thenM (A.pow (w*p))) =
        A.pow (m+(n*p+r)+w*p) := by
      apply Mat.ext; funext x
      change A.pow (w*p) (S (B.pow (n*p+r) (R x))) = _
      rw [Dim.commute_pow S a.backward,a.rs,←A.pow_add,←A.pow_add,Nat.add_assoc m]
    have a' := then_pos (then_pos f z) c
    rw [eq,hq,Nat.mul_comm p q,Nat.add_right_comm _ _ (w*p)] at a'
    exact ⟨q+w+n,by simpa only [Nat.add_mul,Nat.add_assoc] using a'⟩

theorem routes_succ {i j : Fin d} : Routes A p (r+1) i j ↔
    ∃ k, Routes A p r i k ∧ Routes A p 1 k j := by
  constructor
  · rintro ⟨n,h⟩
    rw [←Nat.add_assoc] at h
    obtain ⟨k,g,u⟩ := h.split
    exact ⟨k,⟨n,g⟩,0,by simpa using u⟩
  · rintro ⟨k,⟨n,h⟩,l,g⟩
    refine ⟨n+l,?_⟩
    rw [Nat.add_mul,show n*p+l*p+(r+1)=n*p+r+(l*p+1) by omega]
    exact h.add g

def Preserved (A : Mat d d) (B : Mat e e) (p : Nat) (F : Fin d → Fin e → Bool) (r : Nat) :=
  ∀ i j k l, F i j = true → F k l = true → (Routes A p r i k ↔ Routes B p r j l)

def OntoBoth (F : Fin d → Fin e → Bool) :=
  (∀ i, ∃ j, F i j = true) ∧ (∀ j, ∃ i, F i j = true)

def SameRoutes (A : Mat d d) (B : Mat e e) (p : Nat) :=
  ∃ F, OntoBoth F ∧ ∀ r, Preserved A B p F r

theorem two_residues {F : Fin d → Fin e → Bool} (q : OntoBoth F)
    (u : Preserved A B p F 0) (v : Preserved A B p F 1) : ∀ r, Preserved A B p F r := by
  intro r
  induction r with
  | zero => exact u
  | succ r ih =>
    intro i j k l f g
    rw [routes_succ,routes_succ]
    constructor
    · rintro ⟨x,a,b⟩
      obtain ⟨y,h⟩ := q.1 x
      exact ⟨y,(ih _ _ _ _ f h).mp a,(v _ _ _ _ h g).mp b⟩
    · rintro ⟨y,a,b⟩
      obtain ⟨x,h⟩ := q.2 y
      exact ⟨x,(ih _ _ _ _ f h).mpr a,(v _ _ _ _ h g).mpr b⟩

instance (F : Fin d → Fin e → Bool) : Decidable (OntoBoth F) := by unfold OntoBoth; infer_instance
instance (A : Mat d d) (B : Mat e e) (p : Nat) (F : Fin d → Fin e → Bool) (r : Nat) :
    Decidable (Preserved A B p F r) := by unfold Preserved; infer_instance

def sameTest (A : Mat d d) (B : Mat e e) (p : Nat) :=
  (vectors (vectors [false,true] e) d).any fun F =>
    decide (OntoBoth F ∧ Preserved A B p F 0 ∧ Preserved A B p F 1)

theorem sameTest_iff : sameTest A B p = true ↔ SameRoutes A B p := by
  rw [sameTest,List.any_eq_true]
  constructor
  · rintro ⟨F,_,h⟩
    obtain ⟨q,a,b⟩ := of_decide_eq_true h
    exact ⟨F,q,two_residues q a b⟩
  · rintro ⟨F,q,g⟩
    exact ⟨F,mem_vectors (mem_vectors (by intro b; cases b <;> simp)) F,decide_eq_true ⟨q,g 0,g 1⟩⟩

theorem same_of_se (hp : 0 < p) (x : ∀ i, Reach A i i) (y : ∀ j, Reach B j j)
    (a : SE A B R S m) (dv : p ∣ m) : SameRoutes A B p := by
  classical
  obtain ⟨h,k⟩ := partners_total hp x y a dv
  refine ⟨fun i j => decide (Partners R S A p i j),?_,?_⟩
  · unfold OntoBoth
    simpa using And.intro h k
  · intro r i j l w u v
    exact partners_routes a dv (of_decide_eq_true u) (of_decide_eq_true v)

theorem same_pruned (h : Strong A B) (hp : 0 < p) : SameRoutes (prune A).M (prune B).M p := by
  obtain ⟨R,b⟩ := ((prune A).chain.symm.trans (h.trans (prune B).chain)).product
  obtain ⟨S,m,q,v⟩ := pad_reverse hp b
  exact same_of_se hp (prune A).recurrent (prune B).recurrent q v

end SFTDimension.Shear
