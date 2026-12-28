import SFTDimension.FedDecision

namespace SFTDimension.CycleFire
open Bridge BridgeGrowth Bipartite Signed Signed.Effective RawMatrixDecision

variable {d e r f : Nat} {P : Mat d d} {Q : Mat r r} {G : Mat f f} {H : Mat e e}
 {X : Mat d e} {Y : Mat r f}

def Domain (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f) :=
  Primitive P ∧ Primitive H ∧ Primitive Q ∧ Primitive G ∧
  PositiveEntry X ∧ PositiveEntry Y ∧ (EventualTor P X H ∨ EventualTor Q Y G)

def twoBlock (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f) : Option Bool :=
  if a : isPrimitive P ∧ isPrimitive H ∧ isPrimitive Q ∧ isPrimitive G ∧
      (∃ i j, 0 < mult X i j) ∧ (∃ i j, 0 < mult Y i j) then
    decideBlocks (isPrimitive_iff.mp a.1) (isPrimitive_iff.mp a.2.1)
      (isPrimitive_iff.mp a.2.2.1) (isPrimitive_iff.mp a.2.2.2.1) X Y
  else none

theorem twoBlock_spec (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f) :
    match twoBlock P X H Q Y G with
    | none => ¬ Domain P X H Q Y G
    | some t => Domain P X H Q Y G ∧
      (t = true ↔ Topology.Conjugate (upper P X H) (upper Q Y G)) := by
  unfold twoBlock
  by_cases a : isPrimitive P ∧ isPrimitive H ∧ isPrimitive Q ∧ isPrimitive G ∧
      (∃ i j, 0 < mult X i j) ∧ (∃ i j, 0 < mult Y i j)
  · rw [dif_pos a]
    simp only [isPrimitive_iff] at a
    obtain ⟨p,h,q,g,x,y⟩ := a
    have s := blocks_spec p h q g (X:=X) (Y:=Y) x y
    cases t : decideBlocks p h q g X Y with
    | none =>
      rw [t] at s
      exact fun u => u.2.2.2.2.2.2.elim s.1 s.2
    | some z =>
      rw [t] at s
      exact ⟨⟨p,h,q,g,x,y,s.1⟩,s.2⟩
  · rw [dif_neg a]
    simp only [isPrimitive_iff] at a
    exact fun ⟨p,h,q,g,x,y,_⟩ => a ⟨p,h,q,g,x,y⟩

def rawBlocks (P : Rect d d) (X : Rect d e) (H : Rect e e)
    (Q : Rect r r) (Y : Rect r f) (G : Rect f f) :=
  twoBlock (matrix P) (matrix X) (matrix H) (matrix Q) (matrix Y) (matrix G)

def join (P : Rect d d) (X : Rect d e) (H : Rect e e) : Rect (d+e) (d+e) :=
  mult (upper (matrix P) (matrix X) (matrix H))

theorem raw_blocks (P : Rect d d) (X : Rect d e) (H : Rect e e)
    (Q : Rect r r) (Y : Rect r f) (G : Rect f f) :
    match rawBlocks P X H Q Y G with
    | none => ¬ Domain (matrix P) (matrix X) (matrix H) (matrix Q) (matrix Y) (matrix G)
    | some t => Domain (matrix P) (matrix X) (matrix H) (matrix Q) (matrix Y) (matrix G) ∧
      (t = true ↔ SSE (join P X H) (join Q Y G)) := by
  have v := twoBlock_spec (matrix P) (matrix X) (matrix H) (matrix Q) (matrix Y) (matrix G)
  unfold rawBlocks
  split
  next h => rw [h] at v; exact v
  next t h =>
    rw [h] at v
    rw [sse_iff,join,join,write_mult,write_mult,←AllSFT.conjugate_iff]
    exact v

def periodicSink (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f) : Option Bool :=
  if a : isPrimitive P ∧ isPrimitive Q ∧ 0 < e ∧ 0 < f ∧ cyclicTest H ∧ cyclicTest G ∧
      fedTest P X H ∧ fedTest Q Y G then
    cycleDecision (isPrimitive_iff.mp a.1) (isPrimitive_iff.mp a.2.1) X H Y G
  else none

def CycleDomain (P : Mat d d) (X : Mat d e) (H : Mat e e) :=
  Primitive P ∧ 0 < e ∧ (∃ n, 0 < n ∧ H.pow n = Mat.id e) ∧ Fed P X H

theorem periodic_spec (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f) :
    match periodicSink P X H Q Y G with
    | some t => t = true ↔ Topology.Conjugate (upper P X H) (upper Q Y G)
    | none => CycleDomain P X H → CycleDomain Q Y G →
      ¬ IsFull P ∧ ¬ IsFull Q ∧ ¬ finiteConnector P X H ∧ ¬ finiteConnector Q Y G := by
  unfold periodicSink
  by_cases a : isPrimitive P ∧ isPrimitive Q ∧ 0 < e ∧ 0 < f ∧ cyclicTest H ∧ cyclicTest G ∧
      fedTest P X H ∧ fedTest Q Y G
  · rw [dif_pos a]
    simp only [isPrimitive_iff,cyclicTest_iff] at a
    obtain ⟨p,q,u,v,⟨n,hn,c⟩,⟨m,hm,l⟩,x,y⟩ := a
    have s := cycle_spec p q u v hn hm c l ((fedTest_iff p hn c).mp x) ((fedTest_iff q hm l).mp y)
    cases e : cycleDecision p q X H Y G with
    | some z => rw [e] at s; exact s
    | none => rw [e] at s; exact fun _ _ => s
  · rw [dif_neg a]
    simp only [isPrimitive_iff,cyclicTest_iff] at a
    rintro ⟨p,u,⟨n,hn,c⟩,x⟩ ⟨q,v,⟨m,hm,l⟩,y⟩
    exact False.elim (a ⟨p,q,u,v,⟨n,hn,c⟩,⟨m,hm,l⟩,
      (fedTest_iff p hn c).mpr x,(fedTest_iff q hm l).mpr y⟩)

#print axioms raw_blocks
#print axioms twoBlock_spec
#print axioms periodic_spec
end SFTDimension.CycleFire
