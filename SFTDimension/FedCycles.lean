import SFTDimension.FedFinite
import SFTDimension.FedFull
import SFTDimension.FedGuard
import SFTDimension.FedTransport
import SFTDimension.FedRight

namespace SFTDimension.CycleFire
open Bridge Signed Signed.Effective LocalCost MissingPeriod

variable {d e r f n m z : Nat} {P : Mat d d} {Q : Mat r r} {G : Mat f f} {H : Mat e e}
 {X : Mat d e} {Y : Mat r f}

theorem square_torsion (sq : SquareBound P n z) (hc : H.pow n = Mat.id e) (X : Mat d e) :
    Torsion P X H z := by
  obtain ⟨U,V,a⟩ := sq
  obtain ⟨A,B,b⟩ := Same.shift (P:=P) (U.thenM X) hc
  obtain ⟨C,D,c⟩ := Same.shift (P:=P) (V.thenM X) hc
  refine ⟨plus B C,plus A D,Mat.ext ?_⟩
  funext x j
  have t := congrArg (fun M => X (M x) j) a
  have l := congrArg (fun M => M x j) b
  have v := congrArg (fun M => M x j) c
  simp only [plus,Mat.thenM,zero,Mat.add] at t l v ⊢
  omega

theorem cycle_torsion (p : Primitive P) (q : Primitive Q)
    (he : 0 < e) (hf : 0 < f) (hn : 0 < n) (hm : 0 < m)
    (hc : H.pow n = Mat.id e) (gc : G.pow m = Mat.id f)
    (a : Fed P X H) (b : Fed Q Y G)
    (s : Strong (upper P X H) (upper Q Y G)) (v : Torsion P X H z) :
    Torsion Q Y G z := by
  obtain ⟨E,u,D,pd,l⟩ := (fed_iff p q he hf hn hm hc gc a b).mp s
  obtain ⟨F,k,w⟩ := BridgeProducts.shift_equivalence pd
  have t := transport_order (k:=0) w (mem_alignments.mp u).2 l v
  have r := Same.left t (turn Q (k*m-k))
  rw [times_zero] at r
  change Same Q G (((Q.pow (k*m-k)).thenM (scaleId _ z)).thenM
    ((Q.pow (k+0)).thenM Y)) _ at r
  rw [←scale_natural] at r
  change Same Q G ((scaleId _ z).thenM (((Q.pow (k*m-k)).thenM (Q.pow (k+0))).thenM Y)) _ at r
  rw [←powers, Nat.add_zero,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hm)] at r
  exact ((Same.shift (P:=Q) Y (repeats gc k)).left (scale_natural Q z).symm).trans r

def finiteConnector (P : Mat d d) (X : Mat d e) (H : Mat e e) :=
  ∃ z, 0 < z ∧ Torsion P X H z

def cycleDecision (p : Primitive P) (q : Primitive Q) (X : Mat d e) (H : Mat e e)
    (Y : Mat r f) (G : Mat f f) : Option Bool :=
  if fullGuard P then some (fullTest (trace P) (fact f) P X H Q Y G)
  else if fullGuard Q then some (fullTest (trace Q) (fact f) P X H Q Y G)
  else match torsionOrder Q Y G with
    | some z => some (jointDecision p q X H Y G (fact f) z (fact_pos f))
    | none => if finiteOrder P X H then some false else none

theorem cycle_spec (p : Primitive P) (q : Primitive Q)
    (he : 0 < e) (hf : 0 < f) (hn : 0 < n) (hm : 0 < m)
    (hc : H.pow n = Mat.id e) (gc : G.pow m = Mat.id f)
    (a : Fed P X H) (b : Fed Q Y G) :
    match cycleDecision p q X H Y G with
    | some t => t = true ↔ Topology.Conjugate (upper P X H) (upper Q Y G)
    | none => ¬ IsFull P ∧ ¬ IsFull Q ∧ ¬ finiteConnector P X H ∧ ¬ finiteConnector Q Y G := by
  unfold cycleDecision
  by_cases h : fullGuard P = true
  · rw [if_pos h]
    obtain ⟨w,hw,u⟩ := (fullGuard_iff p).mp h
    rw [scalar_trace u]
    exact full_decision p q he hf hn (fact_pos f) hc (order_fact hm gc) a b hw (.inl u)
  · have np := h
    rw [if_neg np]
    by_cases h : fullGuard Q = true
    · rw [if_pos h]
      obtain ⟨w,hw,u⟩ := (fullGuard_iff q).mp h
      rw [scalar_trace u]
      exact full_decision p q he hf hn (fact_pos f) hc (order_fact hm gc) a b hw (.inr u)
    · have nq := h
      rw [if_neg nq]
      cases t : torsionOrder Q Y G with
      | some z =>
        obtain ⟨hz,y⟩ := torsion_sound t
        exact joint_decision p q he hf hn (fact_pos f) hc (order_fact hm gc) a b hz
          (fun _ _ => torsion_transfer hz y)
      | none =>
        have ny := torsion_none.mp t
        by_cases x : finiteOrder P X H = true
        · rw [if_pos x] 
          obtain ⟨z,hz,v⟩ := finiteOrder_iff.mp x
          exact iff_of_false (by decide) (fun u => ny ⟨z,hz,cycle_torsion p q he hf hn hm hc gc
            a b (AllSFT.conjugate_iff.mp u) v⟩)
        · rw [if_neg x] 
          exact ⟨mt (fullGuard_iff p).mpr np,mt (fullGuard_iff q).mpr nq,
            mt finiteOrder_iff.mpr x,ny⟩

#print axioms cycle_spec
end SFTDimension.CycleFire
