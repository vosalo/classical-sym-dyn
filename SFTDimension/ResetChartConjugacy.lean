import SFTDimension.UnitChartDynamics
import SFTDimension.CommonHubReverseCode

/-! Actual two-sided, time-one block conjugacies onto the live unit
charts. Cyclic liveness of every occurring state is proved by closing
a finite determining window, not by assuming arbitrary states occur. -/
namespace SFTDimension.SuffixMatchReset.Spec
open Bipartite ReturnRenewal
variable {d H : Nat} {A : Mat d d} (S : Spec A H)

theorem state_live {b : Nat} (bridge : ∀ u v : Fin d, Nonempty (PeriodBound.Walk A u v b))
    (x : Point A) (i : Int) : CyclicLive (resetGraph S) (S.stateAt x i) := by
  let m := H+1
  let n := 2*(2*m+1+b)
  obtain ⟨z,fixed,agrees,_⟩ := TwoWindows.pair_fixed bridge m x x i i
  have eq := S.stateAt_local x z i m (fun l lo hi=>agrees l (by unfold m; omega) (by omega))
  let p := toCyclic S (fixedEncode S (⟨z,fixed⟩ : PointFixed A n))
  have lt : m<n := by unfold n; omega
  exact ⟨n,p,⟨m,lt⟩,eq.symm⟩

def toRoute (p : S.Route) : ReturnRenewal.Route (resetGraph S) :=
  ⟨p.state,p.edge,p.step⟩

def fromRoute (p : ReturnRenewal.Route (resetGraph S)) : S.Route :=
  ⟨p.vertex,p.edge,p.step⟩

theorem to_from (p : ReturnRenewal.Route (resetGraph S)) : S.toRoute (S.fromRoute p)=p := by
  cases p; rfl

theorem from_to (p : S.Route) : S.fromRoute (S.toRoute p)=p := by
  cases p; rfl

variable {b : Nat} (bridge : ∀ u v : Fin d, Nonempty (PeriodBound.Walk A u v b))
variable {h : CyclicLive (resetGraph S) S.hub} {r : Nat} (C : UnitChart (liveGraph h) r)

noncomputable def chartEncode (x : Point A) : Point C.matrix :=
  C.encodeRoute (liveGraph.trimRoute h (S.toRoute (S.encode x)) (S.state_live bridge x))

def chartDecode (y : Point C.matrix) : Point A :=
  S.decode (S.fromRoute (liveGraph.forgetRoute h (C.decodeRoute y)))

theorem chart_left (x : Point A) : S.chartDecode C (S.chartEncode bridge C x)=x := by
  unfold chartDecode chartEncode
  rw [C.decode_encode,liveGraph.forget_trimRoute,S.from_to,S.decode_encode]

theorem chart_right (y : Point C.matrix) : S.chartEncode bridge C (S.chartDecode C y)=y := by
  unfold chartEncode chartDecode
  calc
    _ = C.encodeRoute (C.decodeRoute y) := ?_
    _ = y := C.encode_decode y
  congr 1
  apply ReturnRenewal.Route.ext
  · funext i; apply Subtype.ext
    exact S.exact_state (S.fromRoute (liveGraph.forgetRoute h (C.decodeRoute y))) i
  · rfl

theorem chart_forward : Local (H+1) (S.chartEncode bridge C) := by
  intro x y i j agree
  have e := S.encodeEdge_local x y i j (fun l lo hi=>agree l (by omega) (by omega))
  apply C.encode_name_eq
  · apply Subtype.ext; exact congrArg Prod.fst e
  · exact congrArg (fun p=>p.2.1) e
  · apply Subtype.ext; exact congrArg (fun p=>p.2.2) e

theorem chart_backward : Local 0 (S.chartDecode C) := by
  intro x y i j agree
  have e := agree 0 (by omega) (by omega)
  simp only [Int.add_zero] at e
  exact congrArg (fun a=>(C.readArrow a).val) e

/-- The actual weighted matrix with parallel names, not an abstract
period-count representation, presents the original shift. -/
noncomputable def chartIso : BlockIso A C.matrix :=
  ⟨S.chartEncode bridge C,S.chartDecode C,S.chart_left bridge C,S.chart_right bridge C,
    H+1,0,S.chart_forward bridge C,S.chart_backward C⟩

end SFTDimension.SuffixMatchReset.Spec

namespace SFTDimension.CommonHubReverseCode
open Bipartite ReturnRenewal SuffixMatchReset CommonHubMatching
variable {d H : Nat} {B : Mat d d} (S : Spec (CommonHubMatching.tr B) H)

def toRoute (p : Reflected S) : Route (Graph.reverse (resetGraph S)) :=
  ⟨p.state,p.edge,p.step⟩

def fromRoute (p : Route (Graph.reverse (resetGraph S))) : Reflected S :=
  ⟨p.vertex,p.edge,p.step⟩

theorem to_from (p : Route (Graph.reverse (resetGraph S))) : toRoute S (fromRoute S p)=p := by
  cases p; rfl

theorem from_to (p : Reflected S) : fromRoute S (toRoute S p)=p := by cases p; rfl

variable {b : Nat} (bridge : ∀ u v : Fin d, Nonempty (PeriodBound.Walk (CommonHubMatching.tr B) u v b))
variable {h : CyclicLive (Graph.reverse (resetGraph S)) S.hub} {r : Nat}
  (C : UnitChart (liveGraph h) r)

include bridge in
theorem state_live (x : Point B) (i : Int) :
    CyclicLive (Graph.reverse (resetGraph S)) ((encode S x).state i) :=
  liveGraph.reverse_live (S.state_live bridge (reversePoint x) (-i))

noncomputable def chartEncode (x : Point B) : Point C.matrix :=
  C.encodeRoute (liveGraph.trimRoute h (toRoute S (encode S x)) (state_live S bridge x))

def chartDecode (y : Point C.matrix) : Point B :=
  decode S (fromRoute S (liveGraph.forgetRoute h (C.decodeRoute y)))

theorem chart_left (x : Point B) : chartDecode S C (chartEncode S bridge C x)=x := by
  unfold chartDecode chartEncode
  rw [C.decode_encode,liveGraph.forget_trimRoute,from_to,decode_encode]

theorem chart_right (y : Point C.matrix) : chartEncode S bridge C (chartDecode S C y)=y := by
  unfold chartEncode chartDecode
  calc
    _ = C.encodeRoute (C.decodeRoute y) := ?_
    _ = y := C.encode_decode y
  congr 1
  apply Route.ext
  · funext i; apply Subtype.ext
    exact congrArg (fun p : Reflected S=>p.state i)
      (encode_decode S (fromRoute S (liveGraph.forgetRoute h (C.decodeRoute y))))
  · funext i
    exact congrArg (fun p : Reflected S=>p.edge i)
      (encode_decode S (fromRoute S (liveGraph.forgetRoute h (C.decodeRoute y))))

theorem chart_forward : Local (H+1) (chartEncode S bridge C) := by
  intro x y i j agree
  have e := encode_local S x y i j (fun l lo hi=>agree l (by omega) (by omega))
  apply C.encode_name_eq
  · apply Subtype.ext; exact congrArg Prod.fst e
  · exact congrArg (fun p=>p.2.1) e
  · apply Subtype.ext; exact congrArg (fun p=>p.2.2) e

theorem chart_backward : Local 0 (chartDecode S C) := by
  intro x y i j agree
  have e := agree 0 (by omega) (by omega)
  simp only [Int.add_zero] at e
  unfold chartDecode
  rw [decode_word,decode_word]
  exact congrArg (fun a=>unrevArrow (C.readArrow a).val) e

/-- Two reflections cancel. This is a conjugacy in the original time. -/
noncomputable def chartIso : BlockIso B C.matrix :=
  ⟨chartEncode S bridge C,chartDecode S C,chart_left S bridge C,chart_right S bridge C,
    H+1,0,chart_forward S bridge C,chart_backward S C⟩

end SFTDimension.CommonHubReverseCode

namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal Rectangle IsolatedInventory SuffixMatchReset CommonHubCount
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e}

/-- Conditional common preparation at time one, with full nonhub
deletions primitive and branching on both sides. No target conjugacy
between A and B is used as a hypothesis. -/
theorem common_live_presentations (p : Arrow A) (q : Arrow (tr B))
    (inter : A.thenM R=R.thenM B)
    (positive : ∀ i j, 0<mult R i j)
    (traces : ∀ n,0<n → MissingPeriod.trace (A.pow n)=MissingPeriod.trace (B.pow n))
    (pa : Primitive (TerminalAbundance.deleted p)) (ba : BridgeGrowth.Branching (TerminalAbundance.deleted p))
    (pb : Primitive (TerminalAbundance.deleted q)) (bb : BridgeGrowth.Branching (TerminalAbundance.deleted q)) :
    ∃ (H : Nat) (F : TerminalFamily A R q.dst H) (K : TerminalFamily (tr B) (tr R) F.pivot.dst H),
      ∃ (ha : CyclicLive (resetGraph F.spec) F.spec.hub)
        (hb : CyclicLive (Graph.reverse (resetGraph K.spec)) K.spec.hub)
        (r s : Nat) (C : UnitChart (liveGraph ha) r) (D : UnitChart (liveGraph hb) s)
        (f : Nat→Nat) (u v : Nat) (σ : Fin u→Fin r) (τ : Fin v→Fin s)
        (I : BlockIso A C.matrix) (J : BlockIso B D.matrix),
        0<H ∧ F.pivot=p ∧ K.pivot=q ∧ I.m=H+1 ∧ I.n=0 ∧ J.m=H+1 ∧ J.n=0 ∧
        (∀ k, 0<k → Card (HubPaddingSupply.ReturnPrefix.Based C.table C.hub k) (f k) ∧
          Card (HubPaddingSupply.ReturnPrefix.Based D.table D.hub k) (f k)) ∧
        (∀ k, 0<k → ∃ a, Card (AvoidFixed C.table C.hub k) a ∧ Card (AvoidFixed D.table D.hub k) a) ∧
        Function.Injective σ ∧ (∀ j, (∃ i,σ i=j) ↔ j≠C.hub) ∧ Primitive (C.deletion σ) ∧ BridgeGrowth.Branching (C.deletion σ) ∧
        Function.Injective τ ∧ (∀ j, (∃ i,τ i=j) ↔ j≠D.hub) ∧ Primitive (D.deletion τ) ∧ BridgeGrowth.Branching (D.deletion τ) := by
  obtain ⟨H,F,K,ha,hb,r,s,C,D,f,u,v,σ,τ,Hp,fp,kp,hf,avo,si,scover,pσ,bσ,ti,tcover,pτ,bτ⟩ :=
    common_live_primitive p q inter positive traces pa ba pb bb
  have pa' : Primitive (TerminalAbundance.deleted F.pivot) := fp.symm ▸ pa
  have pb' : Primitive (TerminalAbundance.deleted K.pivot) := kp.symm ▸ pb
  obtain ⟨a,br₁⟩ := F.spec.avoidWalks_of_primitive pa'
  obtain ⟨b,br₂⟩ := K.spec.avoidWalks_of_primitive pb'
  let I := F.spec.chartIso (fun i j=>Nonempty.intro (Classical.choose (br₁ a (Nat.le_refl _) i j))) C
  let J := CommonHubReverseCode.chartIso K.spec
    (fun i j=>Nonempty.intro (Classical.choose (br₂ b (Nat.le_refl _) i j))) D
  exact ⟨H,F,K,ha,hb,r,s,C,D,f,u,v,σ,τ,I,J,Hp,fp,kp,rfl,rfl,rfl,rfl,hf,avo,si,scover,pσ,bσ,ti,tcover,pτ,bτ⟩

end SFTDimension.CommonHubMatching
