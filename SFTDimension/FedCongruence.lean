import SFTDimension.FedFinite

/-! Simultaneous coverage of the primitive sign characters and an arbitrary
finite reduction at a common delay. No finite-order sink is assumed. -/
namespace SFTDimension.CycleFire
open Bridge Signed Signed.Effective Signed.DenseImage JointSigned TerminalReadout ClockTrace ArithMixMod

variable {d r m z : Nat} {P : Mat d d} {Q : Mat r r}

def returnPeriod (Q : Mat r r) (z : Nat) (hz : 0 < z) :
    {m : Nat // 0 < m ∧ EqM z (Q.pow (z^r)) (Q.pow (z^r+m))} := by
  let test := fun m=>decide (0 < m ∧ EqM z (Q.pow (z^r)) (Q.pow (z^r+m)))
  have ex : ∃ m, test m = true := by
    obtain ⟨m,hm,h⟩ := ArithMixMod.periodic hz Q (Nat.le_refl _)
    exact ⟨m,decide_eq_true ⟨hm,h⟩⟩
  let t := MinimalRules.least test ex 0 (by intros; omega)
  exact ⟨t.val,of_decide_eq_true t.property.1⟩

private theorem residue_step {l : Nat}
    (h : EqM z (Q.pow l) (Q.pow (l+m))) (a : Nat) :
    EqM z (Q.pow l) (Q.pow (l+m*a)) := by
  have pow (i j) : (Q.pow i).thenM (Q.pow j)=Q.pow (i+j) := (Mat.ext (funext (Q.pow_add _ _))).symm
  induction a with
  | zero => rw [Nat.mul_zero,Nat.add_zero]; exact .refl _ _
  | succ a ih =>
    have e := h.mul (EqM.refl z (Q.pow (m*a)))
    rw [pow,pow,show l+m+m*a=l+m*(a+1) by rw [Nat.mul_succ]; omega] at e
    exact ih.trans e

private theorem residue_match {l : Nat}
    (h : EqM z (Q.pow l) (Q.pow (l+m))) {i j : Nat} (e : i%m=j%m) :
    EqM z (Q.pow (l+i)) (Q.pow (l+j)) := by
  have w (a : Nat) : EqM z (Q.pow (l+a%m)) (Q.pow (l+a)) := by
    have t := (residue_step h (a/m)).mul (EqM.refl z (Q.pow (a%m)))
    have pow (u v) : (Q.pow u).thenM (Q.pow v)=Q.pow (u+v) := (Mat.ext (funext (Q.pow_add _ _))).symm
    rw [pow,pow,Nat.add_assoc,Nat.add_comm (m*(a/m)),Nat.mod_add_div] at t
    exact t
  have b := w i
  rw [e] at b
  exact b.symm.trans (w j)

private theorem recover_congruence {l : Nat} (per : EqM z (Q.pow l) (Q.pow (l+m)))
    (s a v : Data P Q) (k : Data P P) {i j : Nat}
    (e : (delta s a).k+i=k.k+j)
    (g : EqM z ((delta s a).P.thenM (P.pow i)) (k.P.thenM (P.pow j)))
    (u : EqM z a.P v.P) (f : a.k%m=v.k%m) :
    ∃ b c : Nat, s.k+b=(comp k v).k+c ∧
      EqM z (s.P.thenM (Q.pow b)) ((comp k v).P.thenM (Q.pow c)) := by
  refine ⟨a.k+a.l+(i+(l+v.k)),j+(l+a.k),?_,?_⟩
  · change s.k+a.l+i=k.k+j at e
    change _ = k.k+v.k+_
    omega
  have p := (g.mul u).mul (residue_match per f.symm)
  rw [←comp_pad a (delta s a) i,←comp_pad v k j] at p
  have fw : (comp (delta s a) a).P=s.P.thenM (Q.pow (a.k+a.l)) := by
    have eq : a.Q.thenM a.P = Q.pow (a.k+a.l) := Mat.ext (funext a.h.sr)
    rw [←eq]; rfl
  have pow (w : Mat d r) (x y) : (w.thenM (Q.pow x)).thenM (Q.pow y)=w.thenM (Q.pow (x+y)) :=
    (Mat.ext (funext (fun z=>Q.pow_add _ _ (w z)))).symm
  rw [fw,pow,pow,pow] at p
  exact p

def congruenceList (p : Primitive P) (q : Primitive Q) (z : Nat) (hz : 0 < z) :=
  jointList p q (returnPeriod Q z hz).val z (returnPeriod Q z hz).property.1

theorem congruence_cover (p : Primitive P) (q : Primitive Q) {z : Nat} (hz : 0 < z)
    (s : Data P Q) :
    ∃ t ∈ congruenceList p q z hz, Agree s.iso t.iso ∧
      ∃ a b : Nat, s.k+a=t.k+b ∧ EqM z (s.P.thenM (Q.pow a)) (t.P.thenM (Q.pow b)) := by
  let L := sourceSide P Q
  let R := targetSide P Q
  let m := returnPeriod Q z hz
  have hm := m.property.1
  have cov := L.walk_coverage R p q (atlas P Q)
  unfold congruenceList jointList
  cases h : (sourceSide P Q).packet (targetSide P Q) p q with
  | none =>
    change L.packet R p q = none at h
    rw [h] at cov
    exact False.elim (cov ⟨s.iso⟩)
  | some val =>
    obtain ⟨t,gs⟩ := val
    change L.packet R p q = some (t,gs) at h
    rw [h] at cov
    obtain ⟨w,hw,hk⟩ := cov s
    let a := replay w t
    obtain ⟨v,hv,eq,j,g⟩ := pump_cover hz hm t hw
    obtain ⟨k,mem,zero,i,l,e,_,res⟩ := L.kernelList_cover p hm hz (delta s a) hk
    have ag : Agree (delta s a).iso k.iso := by
      have un := L.loop_unipotent p (delta s a) hk
      intro c gap
      have pos : 0 < c := by have := gap.1; omega
      exact (chi_unipotent un pos).trans (zero c pos).symm
    refine ⟨comp k v,List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨k,mem,rfl⟩⟩,
      eqv.trans (delta_agree s a) (comp_agree ag g),?_⟩
    exact recover_congruence m.property.2 s a v k e res eq j

#print axioms congruenceList
#print axioms congruence_cover
end SFTDimension.CycleFire
