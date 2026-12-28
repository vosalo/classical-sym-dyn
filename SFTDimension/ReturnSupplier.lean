import SFTDimension.CommonHubPairCounts
import SFTDimension.Supply

/-! A finite supercritical first-return supply follows from one
strictly supercritical based count. This avoids an extra analytic
renewal identity or division by an infinite generating function. -/
namespace SFTDimension.ReturnRenewal

open Supply
variable {G : Graph} {n : Nat}

private theorem sum_append_nat (a b : List Nat) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih,Nat.add_assoc]

private theorem sum_mono_nat {α : Type} (l : List α) (f g : α→Nat)
    (h : ∀ i∈l, f i≤g i) : (l.map f).sum≤(l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun i hi=>h i (by simp [hi])))

private theorem sum_mul_nat {α : Type} (l : List α) (f : α→Nat) (u : Nat) :
    (l.map f).sum*u=(l.map fun i=>f i*u).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.add_mul,ih]

theorem mass_list (f : Nat→Nat) (u v D k : Nat) :
    mass f u v D k=((List.finRange k).map fun i=>f (i.val+1)*v^(i.val+1)*u^(D-(i.val+1))).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mass,ih,List.finRange_succ_last,List.map_append,List.map_map,sum_append_nat]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Fin.val_last]
    rfl

theorem mass_scale (f : Nat→Nat) (u v D k : Nat) (hk : k≤D) :
    mass f u v (D+1) k=mass f u v D k*u := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass,mass,ih (by omega),Nat.add_mul,show D+1-(k+1)=D-(k+1)+1 by omega,
      Nat.pow_succ u (D-(k+1))]
    ac_rfl

theorem mass_rich_succ (f : Nat→Nat) (u v D : Nat) (up : 0<u)
    (rich : u^D<mass f u v D D) :
    u^(D+1)<mass f u v (D+1) (D+1) := by
  rw [mass,mass_scale _ _ _ _ _ (by omega),Nat.pow_succ]
  have e := Nat.mul_lt_mul_of_pos_right rich up
  omega

theorem mass_rich_later (f : Nat→Nat) (u v D E : Nat) (up : 0<u)
    (rich : u^D<mass f u v D D) (le : D≤E) :
    u^E<mass f u v E E := by
  induction le with
  | refl => exact rich
  | step _ ih => exact mass_rich_succ f u v _ up ih

/-- Subcritical finite first-return prefixes uniformly bound every
cleared-denominator based count by the proposed rate. -/
theorem subcritical_based (b f : Nat→Nat)
    (ba : ∀ k, Card (Loop G k) (b k)) (fa : ∀ k, Card (First G k) (f k))
    (u v : Nat) (sub : ∀ D, mass f u v D D≤u^D) :
    ∀ n, b n*v^n≤u^n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      have h := Card.unique (ba 0) base_zero
      simp [h]
    | succ k =>
      have re := renewal b f ba fa (n:=k+1) (by omega)
      rw [re,sum_mul_nat]
      have h := sub (k+1)
      rw [mass_list] at h
      apply Nat.le_trans _ h
      apply sum_mono_nat
      intro i hi
      have e := ih (k+1-(i.val+1)) (by have := i.isLt; omega)
      have exp : k+1=(i.val+1)+(k+1-(i.val+1)) := by have := i.isLt; omega
      have pow : v^(k+1)=v^(i.val+1)*v^(k+1-(i.val+1)) :=
        (congrArg (fun x=>v^x) exp).trans (Nat.pow_add ..)
      have prod : f (i.val+1)*b (k+1-(i.val+1))*v^(k+1)=
          (f (i.val+1)*v^(i.val+1))*(b (k+1-(i.val+1))*v^(k+1-(i.val+1))) := by
        rw [pow]; ac_rfl
      rw [prod]
      exact Nat.mul_le_mul_left _ e

/-- Just one sufficiently large based count certifies the existence
of a finite supercritical supplier. It is not necessary to know
the asymptotic first-return growth rate. -/
theorem rich_exists (b f : Nat→Nat)
    (ba : ∀ k, Card (Loop G k) (b k)) (fa : ∀ k, Card (First G k) (f k))
    (u v : Nat) (rich : ∃ n, u^n<b n*v^n) :
    ∃ D, u^D<mass f u v D D := by
  apply Classical.byContradiction
  intro no
  have sub : ∀ D, mass f u v D D≤u^D := fun D=>Nat.le_of_not_gt (fun e=>no ⟨D,e⟩)
  obtain ⟨n,h⟩ := rich
  exact Nat.not_lt_of_ge (subcritical_based b f ba fa u v sub n) h

/-- A common physical supplier menu buys all required copy loops
strictly beyond the supplier cutoff, so its cost is rank independent.
Eventual first-return richness is the only remaining abundance input. -/
theorem family_menu (b f : Nat→Nat)
    (ba : ∀ k, Card (Loop G k) (b k)) (fa : ∀ k, Card (First G k) (f k))
    (u v : Nat) (pos : 0<v) (rate : v<u) (rich : ∃ n, u^n<b n*v^n)
    (abundant : ∃ L, ∀ k≥L, 7≤f k) :
    ∃ (F : Supply.Family) (l : Nat),
      F.A=f ∧ F.u=u ∧ F.v=v ∧ F.D<l ∧
      0<f l ∧ 0<f (l+1) ∧ 7≤f (l+2) ∧ 0<f (l+3) := by
  obtain ⟨D,hD⟩ := rich_exists b f ba fa u v rich
  obtain ⟨L,hL⟩ := abundant
  let c := max L 1
  let E := max D (c+1)
  have he := mass_rich_later f u v D E (by omega) hD (by unfold E; omega)
  let F : Supply.Family := ⟨f,E,u,v,pos,rate,he,c,
    by
      have h1 := hL c (by unfold c; omega)
      have h2 := hL (c+1) (by unfold c; omega)
      refine ⟨?_,?_,by omega,by omega⟩
      · unfold c; omega
      · unfold E; omega⟩
  let l := E+1
  have h0 := hL l (by unfold l E c; omega)
  have h1 := hL (l+1) (by unfold l E c; omega)
  have h2 := hL (l+2) (by unfold l E c; omega)
  have h3 := hL (l+3) (by unfold l E c; omega)
  exact ⟨F,l,rfl,rfl,rfl,by change E<l; unfold l; omega,by omega,by omega,h2,by omega⟩

end SFTDimension.ReturnRenewal
