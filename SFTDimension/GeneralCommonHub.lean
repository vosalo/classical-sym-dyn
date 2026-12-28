import SFTDimension.PrimitivePivot
import SFTDimension.SignedTrace

/-! Preparation for arbitrary primitive nonsingleton inputs, preserving
the prescribed ordered dimension isomorphism through the pivot charts.
The final two live charts have common inventories; this is not yet a
conjugacy between the two shifts. -/
namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal CommonHubPivotPreparation
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem transpose_branching (pa : BridgeGrowth.Branching A) : BridgeGrowth.Branching (tr A) := by
  obtain ⟨k,i,j,h⟩ := pa
  exact ⟨k,j,i,by rw [←tr_pow,mult_tr]; exact h⟩

theorem deleted_reverse (a : Arrow A) :
    TerminalAbundance.deleted (CommonHubReverseCode.revArrow a)=tr (TerminalAbundance.deleted a) := by
  apply matrix_ext
  intro i j
  rw [TerminalAbundance.mult_deleted,mult_tr,mult_tr,TerminalAbundance.mult_deleted]
  have e : (i=(CommonHubReverseCode.revArrow a).src ∧ j=(CommonHubReverseCode.revArrow a).dst)
      ↔ (j=a.src ∧ i=a.dst) := by
    change (i=a.dst ∧ j=a.src) ↔ _
    exact and_comm
  by_cases h : j=a.src ∧ i=a.dst
  · rw [if_pos h,if_pos (e.mpr h)]
  · rw [if_neg h,if_neg (fun x=>h (e.mp x))]

theorem fixed_card_iso (I : BlockIso A B) (k : Nat) (kp : 0<k) :
    MissingPeriod.trace (A.pow k)=MissingPeriod.trace (B.pow k) := by
  let f (x : PointFixed A k) : PointFixed B k := ⟨I.act x.val,(I.period x.val k).mpr x.property⟩
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have e := congrArg (fun z : PointFixed B k=>I.inv z.val) he
    simpa only [f,I.left] using e
  have surj : Function.Surjective f := by
    intro y
    refine ⟨⟨I.inv y.val,(I.flip.period y.val k).mpr y.property⟩,Subtype.ext (I.right _)⟩
  exact Card.unique (Card.transport (pointFixed_card (A:=A) kp) f inj surj) (pointFixed_card (A:=B) kp)

theorem row_nonzero {R : Mat d e} {S : Mat e d} {lag : Nat}
    (h : SE A B R S lag) (pa : Primitive A) (i : Fin d) : ∃ j,0<mult R i j := by
  apply Classical.byContradiction
  intro no
  have zr : R (unitVec i)=fun _=>0 := by
    funext j
    have g : ¬0<mult R i j := fun z=>no ⟨j,z⟩
    have pos := R.pos (unitVec i) (by intro a; unfold unitVec; split <;> omega) j
    have eq := mult_cast R i j
    omega
  have zz : A.pow lag (unitVec i)=fun _=>0 := by rw [←h.rs,zr,Mat.zero]
  obtain ⟨k,_,positive⟩ := BridgeGrowth.powers_positive pa
  have pos := positive (lag+k) (by omega) i i
  have pos' : (0:Int) < A.pow (lag+k) (unitVec i) i := by rw [←mult_cast]; exact Int.natCast_pos.mpr pos
  rw [A.pow_add,zz,Mat.zero] at pos'
  change (0:Int)<0 at pos'
  omega

/-- A strictly positive rectangular intertwiner representing the
*specified* dimension isomorphism, with its finite time correction. -/
theorem positive_rep (U : Iso A B) (pa : Primitive A) (pb : Primitive B) :
    ∃ (R : Mat d e) (l : Nat), Represents U.act R l ∧
      A.thenM R=R.thenM B ∧ ∀ i j,0<mult R i j := by
  obtain ⟨k,l,R,S,hR,_,h⟩ := U.shift_equivalence
  obtain ⟨t,_,positive⟩ := BridgeGrowth.powers_positive pb
  refine ⟨R.thenM (B.pow t),k+t,hR.pad t,?_,?_⟩
  · apply Mat.ext; funext x
    change B.pow t (R (A x))=B (B.pow t (R x))
    rw [h.forward,Mat.pow_turn]
  · intro i j
    obtain ⟨v,hv⟩ := row_nonzero h pa i
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hv (positive t (Nat.le_refl _) v j)) (BridgeGrowth.via R (B.pow t) i v j)

end SFTDimension.CommonHubMatching

namespace SFTDimension.ReturnRenewal
open Bipartite CommonHubPivotPreparation
variable {G : Graph} {r : Nat} {h : CyclicLive G G.hub}

def cyclicRoute {n : Nat} (p : Cyclic G n) (pos : 0<n) : Route G :=
  ⟨fun i=>p.vertex (modIndex n pos i),fun i=>p.word (modIndex n pos i),fun i=>by
    change G.step (p.vertex (modIndex n pos i)) (p.word (modIndex n pos i)) (p.vertex (modIndex n pos (i+1)))
    rw [modIndex_next]; exact p.next _⟩

theorem UnitChart.live_vertex_occurs (C : UnitChart (liveGraph h) r) (i : Fin r) :
    ∃ x : Point C.matrix,(x.word 0).src=i := by
  obtain ⟨n,p,j,hj⟩ := (C.vertex i).property
  have pos : 0<n := Nat.zero_lt_of_lt j.isLt
  let q := cyclicRoute (liveGraph.trim h p) pos
  let x := C.encodeRoute q
  refine ⟨x.shift j.val,?_⟩
  change (x.word (↑j.val+0)).src=i
  rw [Int.add_zero]
  change C.index (q.vertex j.val)=i
  have e : q.vertex j.val=C.vertex i := by
    apply Subtype.ext
    change p.vertex (modIndex n pos j.val)=(C.vertex i).val
    rw [modIndex_nat]; exact hj
  rw [e,C.index_vertex]

end SFTDimension.ReturnRenewal

namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal CommonHubCount CommonHubPivotPreparation PeriodBound
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- If all target vertices occur, a supplied block conjugacy from
a primitive presentation makes the entire target matrix primitive.
The hypothesis on vertices excludes invisible transient components. -/
theorem primitive_of_occurring (pa : Primitive A) (I : BlockIso A B)
    (e_pos : 0<e) (occurs : ∀ i : Fin e, ∃ y : Point B,(y.word 0).src=i) : Primitive B := by
  obtain ⟨b,hb⟩ := PeriodBound.mixing pa
  let n := 2*I.m+1+b
  refine ⟨e_pos,n,by unfold n; omega,?_⟩
  intro i j
  obtain ⟨y,yi⟩ := occurs i
  obtain ⟨z,zj⟩ := occurs j
  obtain ⟨w,_,first,second⟩ := TwoWindows.pair_fixed (hb b (Nat.le_refl _)) I.m (I.inv y) (I.inv z) 0 0
  have e₁ := I.forward (I.inv y) w 0 I.m first
  have e₂ := I.forward (I.inv z) w 0 ((n:Int)+I.m) second
  rw [I.right] at e₁ e₂
  let path := packPoint (I.act w) I.m n
  have src : path.src=i := by
    rw [packPoint_src,←congrArg Arrow.src e₁]; exact yi
  have dst : path.dst=j := by
    unfold path packPoint
    rw [(Classical.choose_spec (pack_point_exists (I.act w) I.m n)).2.1,Int.add_comm,
      ←congrArg Arrow.src e₂]; exact zj
  have h := Nat.zero_lt_of_lt path.copy.isLt
  rw [src,dst] at h
  rw [←mult_cast]
  exact Int.natCast_pos.mpr h

end SFTDimension.CommonHubMatching

namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal Rectangle IsolatedInventory CommonHubPivotPreparation PeriodicAction
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- Two actual mixing, time-one presentations with a common return
inventory, a common avoiding inventory and primitive branching
deletions on the complete nonhub sets. The dimension actions of
both recodings are tracked. -/
structure PreparedPair (A : Mat d d) (B : Mat e e) where
  G : Graph
  H : Graph
  liveA : CyclicLive G G.hub
  liveB : CyclicLive H H.hub
  r : Nat
  s : Nat
  C : UnitChart (liveGraph liveA) r
  D : UnitChart (liveGraph liveB) s
  forwardA : BlockIso A C.matrix
  forwardB : BlockIso B D.matrix
  dimA : Iso A C.matrix
  dimB : Iso B D.matrix
  tracksA : Tracks dimA.act forwardA.act
  tracksB : Tracks dimB.act forwardB.act
  primA : Primitive C.matrix
  primB : Primitive D.matrix
  f : Nat→Nat
  sameReturns : ∀ k, 0<k →
    Card (HubPaddingSupply.ReturnPrefix.Based C.table C.hub k) (f k) ∧
    Card (HubPaddingSupply.ReturnPrefix.Based D.table D.hub k) (f k)
  sameAvoiding : ∀ k, 0<k → ∃ a,
    Card (AvoidFixed C.table C.hub k) a ∧ Card (AvoidFixed D.table D.hub k) a
  u : Nat
  v : Nat
  σ : Fin u → Fin r
  τ : Fin v → Fin s
  injA : Function.Injective σ
  coverA : ∀ j, (∃ i,σ i=j) ↔ j≠C.hub
  deleteA : Primitive (C.deletion σ)
  branchA : BridgeGrowth.Branching (C.deletion σ)
  injB : Function.Injective τ
  coverB : ∀ j, (∃ i,τ i=j) ↔ j≠D.hub
  deleteB : Primitive (D.deletion τ)
  branchB : BridgeGrowth.Branching (D.deletion τ)

/-- Common hub preparation for arbitrary primitive nonsingleton
matrices, given an ordered dimension isomorphism and agreement of
periodic traces. The latter is a necessary, decidable condition.
No supposition of conjugacy or of a starting positive route is used. -/
theorem general_prepared (pa : Primitive A) (pb : Primitive B)
    (na : MissingPeriod.hasCutoff A=true) (nb : MissingPeriod.hasCutoff B=true)
    (U : Iso A B)
    (traces : ∀ k,0<k→MissingPeriod.trace (A.pow k)=MissingPeriod.trace (B.pow k)) :
    Nonempty (PreparedPair A B) := by
  obtain ⟨_,M,I,p,pm,dp,bp,_,_⟩ := primitive_pivot pa na
  obtain ⟨_,N,J,q,pn,dq,bq,_,_⟩ := primitive_pivot pb nb
  obtain ⟨V,hV⟩ := TrackedWindows.primitive_traversal pa pm I
  obtain ⟨W,hW⟩ := TrackedWindows.primitive_traversal pb pn J
  let V' := (V.flip.thenIso U).thenIso W
  obtain ⟨R,_,_,inter,positive⟩ := positive_rep V' pm pn
  let q' := CommonHubReverseCode.revArrow q
  have pq' : Primitive (TerminalAbundance.deleted q') := by
    rw [deleted_reverse]; exact transpose_primitive dq
  have bq' : BridgeGrowth.Branching (TerminalAbundance.deleted q') := by
    rw [deleted_reverse]; exact transpose_branching bq
  have tr' (k : Nat) (kp : 0<k) :
      MissingPeriod.trace (M.pow k)=MissingPeriod.trace (N.pow k) :=
    (fixed_card_iso I k kp).symm.trans ((traces k kp).trans (fixed_card_iso J k kp))
  obtain ⟨_,_,_,ha,hb,r,s,C,D,f,u,v,σ,τ,L,T,_,_,_,_,_,_,_,hf,avo,si,scover,pσ,bσ,ti,tcover,pτ,bτ⟩ :=
    common_live_presentations p q' inter positive tr' dp bp pq' bq'
  have pc := primitive_of_occurring pm L (by have := C.hub.isLt; omega) C.live_vertex_occurs
  have pd := primitive_of_occurring pn T (by have := D.hub.isLt; omega) D.live_vertex_occurs
  obtain ⟨V'',hV''⟩ := TrackedWindows.primitive_traversal pm pc L
  obtain ⟨W'',hW''⟩ := TrackedWindows.primitive_traversal pn pd T
  exact ⟨⟨_,_,ha,hb,r,s,C,D,I.thenIso L,J.thenIso T,V.thenIso V'',W.thenIso W'',
    hV.comp hV'',hW.comp hW'',pc,pd,f,hf,avo,u,v,σ,τ,si,scover,pσ,bσ,ti,tcover,pτ,bτ⟩⟩

end SFTDimension.CommonHubMatching

namespace SFTDimension.CommonHubMatching
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- The extra trace premise of `general_prepared` is redundant:
    the existing signed traversal theorem supplies all orbit counts.
    No positive traversal between the two shifts is used. -/
theorem general_prepared_of_iso (pa : Primitive A) (pb : Primitive B)
    (na : MissingPeriod.hasCutoff A=true) (nb : MissingPeriod.hasCutoff B=true)
    (U : Iso A B) : Nonempty (PreparedPair A B) := by
  apply general_prepared pa pb na nb U
  exact NegativeTests.orbit_iff.mpr (congrFun (Signed.same_counts U))

#print axioms general_prepared_of_iso
end SFTDimension.CommonHubMatching
