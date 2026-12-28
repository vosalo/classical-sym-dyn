import SFTDimension.FedPump
import SFTDimension.FedCombine
import SFTDimension.FedAnn

namespace SFTDimension.CycleFire
open Bridge Signed Signed.Effective Signed.DenseImage JointSigned TerminalReadout ClockTrace

variable {d e r f n m z : Nat} {P : Mat d d} {Q : Mat r r} {G : Mat f f} {H : Mat e e}
 {X : Mat d f} {Y : Mat r f}

def jointList (p : Primitive P) (q : Primitive Q) (m z : Nat) (hm : 0 < m) :
    List (Data P Q) :=
  match (sourceSide P Q).packet (targetSide P Q) p q with
  | none => []
  | some (t,gs) =>
    (pump z m gs t).flatMap fun w =>
      ((sourceSide P Q).kernelList p m z hm).map fun u => comp u w

theorem joint_cover (p : Primitive P) (q : Primitive Q) (hm : 0 < m)
    (hz : 0 < z) (gc : G.pow m = Mat.id f) (ann : Respects P Q Y G z)
    (s : Data P Q) (u : Hit P G X Y s.P s.k) :
    ∃ t ∈ jointList p q m z hm, Agree s.iso t.iso ∧ Hit P G X Y t.P t.k := by
  let L := sourceSide P Q
  let R := targetSide P Q
  have cov := L.walk_coverage R p q (atlas P Q)
  unfold jointList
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
    exact replace_hit hm gc ann (delta_recover s a u) e res eq j

def jointDecision (p : Primitive P) (q : Primitive Q) (X : Mat d e) (H : Mat e e)
    (Y : Mat r f) (G : Mat f f) (m z : Nat) (hm : 0 < m) :=
  (jointList p q m z hm).any fun t =>
    (alignments H G).any fun E => works G (X.thenM E) Y t

theorem joint_decision {X : Mat d e} (p : Primitive P) (q : Primitive Q)
    (he : 0 < e) (hf : 0 < f) (hn : 0 < n) (hm : 0 < m)
    (hc : H.pow n = Mat.id e) (gc : G.pow m = Mat.id f)
    (a : Fed P X H) (b : Fed Q Y G) (hz : 0 < z) (ann : Respects P Q Y G z) :
    jointDecision p q X H Y G m z hm = true ↔ Topology.Conjugate (upper P X H) (upper Q Y G) := by
  rw [AllSFT.conjugate_iff,fed_iff p q he hf hn hm hc gc a b]
  simp only [jointDecision,List.any_eq_true,works_iff p q]
  constructor
  · rintro ⟨s,_,E,g,u,v⟩
    exact ⟨E,g,(hit_iff p q hm gc).mpr ⟨s,u,v⟩⟩
  · rintro ⟨E,g,h⟩
    obtain ⟨s,u,v⟩ := (hit_iff p q hm gc).mp h
    obtain ⟨t,mem,ag,w⟩ := joint_cover p q hm hz gc ann s v
    exact ⟨t,mem,E,g,same_compatible p q s t ag u,w⟩

theorem respects_of_ann (h : Annihilates P G z) : Respects P Q Y G z :=
  fun _ _ _ _ eq => h _ _ (eq.mul (ArithMixMod.EqM.refl z Y))

#print axioms joint_decision
#print axioms jointList
end SFTDimension.CycleFire
