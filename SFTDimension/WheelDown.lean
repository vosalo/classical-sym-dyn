import SFTDimension.ForkFinal

/-! Restriction of a prescribed time-one forward rectangle to a
phase-zero section. The padded section has zero rows at other phases,
so restricting a shift equivalence uses strictly positive return lag. -/
namespace SFTDimension.Shear
open Bipartite Components BridgeTransport MultiBridgeImage
variable {d e p m : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

def Layers.slice (c : Layers A p) (t : Layers B p) (R : Mat d e) :=
  mask (fun i => decide (c.color i = 0)) (fun j => decide (t.color j = 0)) true R

def Layers.phase0 (c : Layers A p) (i : Fin d) := decide (c.color i = 0)

theorem Layers.phase_closed (c : Layers A p) (m : Nat) :
    Closed c.phase0 (A.pow (m*p)) := by
  intro i j hi g
  unfold phase0 at *
  rwa [c.advance _ i j g,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (c.bound i)]

theorem Layers.phase_one (c : Layers A p) : Closed c.phase0 (A.pow p) := by
  simpa only [Nat.one_mul] using c.phase_closed 1

theorem Layers.base_pow (c : Layers A p) (pos : 0 < m) :
    c.base.pow m = c.slice c (A.pow (m*p)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rw [Nat.one_mul]; rfl
    | succ k =>
      change (c.base.pow (k+1)).thenM c.base = _
      rw [ih (by omega)]
      unfold slice base
      erw [Carries.mask_then (c.phase_closed (k+1)) c.phase_one true, Nat.succ_mul (k+1)]
      exact congrArg (mask c.phase0 c.phase0 true) (Mat.ext (funext fun x => (A.pow_add _ _ x).symm))

theorem Layers.slice_carried (c : Layers A p) (t : Layers B p)
    (fw : ∀ i j, 0 < mult R i j → t.color j = c.color i) : Carries c.phase0 t.phase0 R := by
  intro i j hi g
  unfold phase0 at *
  rwa [fw i j g]

theorem Layers.slice_commute (c : Layers A p) (t : Layers B p)
    (fw : ∀ i j, 0 < mult R i j → t.color j = c.color i)
    (h : ∀ x, R (A x) = B (R x)) :
    ∀ x, c.slice t R (c.base x) = t.base (c.slice t R x) := by
  have r := c.slice_carried t fw
  have eq : c.base.thenM (c.slice t R) = (c.slice t R).thenM t.base := by
    unfold slice base
    erw [Carries.mask_then c.phase_one r true, Carries.mask_then r t.phase_one true]
    exact congrArg (mask c.phase0 t.phase0 true) (Mat.ext (funext (Dim.commute_pow R h p)))
  intro x
  exact congrArg (fun M => M.act x) eq

theorem slice_se (c : Layers A p) (t : Layers B p) (h : SE A B R S (m*p))
    (fw : ∀ i j, 0 < mult R i j → t.color j = c.color i)
    (bw : ∀ i j, 0 < mult S i j → c.color j = t.color i) (pos : 0 < m) :
    SE c.base t.base (c.slice t R) (t.slice c S) m := by
  have r := c.slice_carried t fw
  have s := t.slice_carried c bw
  refine ⟨c.slice_commute t fw h.forward, t.slice_commute c bw h.backward,?_,?_⟩
  · have eq : (c.slice t R).thenM (t.slice c S) = c.base.pow m := by
      rw [c.base_pow pos]
      unfold Layers.slice
      erw [r.mask_then s true,show R.thenM S = A.pow (m*p) from Mat.ext (funext h.rs)]
      rfl
    exact fun x => congrArg (fun M => M.act x) eq
  · have eq : (t.slice c S).thenM (c.slice t R) = t.base.pow m := by
      rw [t.base_pow pos]
      unfold Layers.slice
      erw [s.mask_then r true,show S.thenM R = B.pow (m*p) from Mat.ext (funext h.sr)]
      rfl
    exact fun x => congrArg (fun M => M.act x) eq

theorem slice_power_product (c : Layers A p) (t : Layers B p) (y : ∀ i, Reach B i i)
    (fw : ∀ i j, 0 < mult R i j → t.color j = c.color i) (a : Product (A.pow p) (B.pow p) R) :
    Product c.base t.base (c.slice t R) := by
  obtain ⟨b,hb,cw,masks,V,k,se,cv⟩ := transport a c.phase0 c.phase_one
  have eq : b = t.phase0 := by
    funext j
    obtain ⟨n,hn,hj⟩ := (power_recurrent c.pos y j).pow
    have z : 0 < mult ((B.pow p).pow (n*k)) j j := (show Cyclic.Reach (B.pow p) j j n from hj).repeat k
    let l := n*k-k
    have e : (B.pow p).pow (n*k) = ((B.pow p).pow l).thenM (V.thenM R) := by
      have g : n*k = l+k := (Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hn)).symm
      apply Mat.ext; funext r
      rw [g,Mat.pow_add,←se.sr]; rfl
    rw [e] at z
    obtain ⟨i,f,g⟩ := split_pos z
    obtain ⟨i',f',g'⟩ := split_pos g
    change b j = decide (t.color j = 0)
    rw [fw _ _ g']
    exact Bool.eq_iff_iff.mpr ⟨fun hj => cv _ _ (under_pow hb l _ _ hj f) f',fun hu => cw _ _ hu g'⟩
  subst b
  exact masks true

theorem slice_product (c : Layers A p) (t : Layers B p) (y : ∀ i, Reach B i i)
    (fw : ∀ i j, 0 < mult R i j → t.color j = c.color i) (a : Product A B R) :
    Product c.base t.base (c.slice t R) := by
  exact slice_power_product c t y fw (power_product c.pos a)

theorem slice_down (c : Layers A p) (t : Layers B p) (y : ∀ i, Reach B i i)
    (fw : ∀ i j, 0 < mult R i j → t.color j = c.color i)
    (a : Attains A B (Signed.integral R)) :
    Attains c.base t.base (Signed.integral (c.slice t R)) := by
  obtain ⟨k,g⟩ := a.late
  let n := k+1
  obtain ⟨D,u,v⟩ := g (n*p) (Nat.le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_right _ c.pos))
  have z : R.thenM (B.pow (n*p)) = D := Mat.ext (congrArg Signed.ZMat.act v)
  rw [←z] at u
  have same (i j) (h : 0 < mult (R.thenM (B.pow (n*p))) i j) : t.color j = c.color i := by
    obtain ⟨l,r,s⟩ := split_pos h
    rw [t.advance _ _ _ s,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (t.bound _),fw _ _ r]
  have e : (c.slice t R).thenM (t.base.pow n) = c.slice t (R.thenM (B.pow (n*p))) := by
    rw [t.base_pow (show 0 < n by unfold n; omega)]
    exact (c.slice_carried t fw).mask_then (t.phase_closed n) true
  exact ⟨c.slice_commute t fw a.1,n,_,slice_product c t y same u,fun x => congrArg (fun M => M.act x) e⟩

#print axioms slice_se
#print axioms slice_down
end SFTDimension.Shear
