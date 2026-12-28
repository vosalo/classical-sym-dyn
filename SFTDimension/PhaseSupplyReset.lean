import SFTDimension.PhaseSupplyDouble

/-! Choose the reset depth after the fixed pivot deletion's two-orbit
cutoff. This removes the circularity between the eventual avoiding
cutoff of the prepared graph and the later extraction/analytic cutoffs. -/
namespace SFTDimension.PhaseSupply
open Bipartite PeriodBound OrbitCount
open TerminalAbundance CommonHubPivotPreparation CommonHubMatching
open ReturnRenewal SuffixMatchReset
variable {d n H r : Nat} {A : Mat d d}

def AvoidsHub (o : Fin d) (x : Point A) : Prop := ∀ i,(x.word i).src≠o

def HubOrbitSupply (A : Mat d d) (o : Fin d) : Prop :=
  ∀ n,0<n → (∀ x : Point A, Least x n → AvoidsHub o x) ∨
    ∃ x y : Point A, Least x n ∧ Least y n ∧ ¬Same x y ∧ AvoidsHub o x ∧ AvoidsHub o y

theorem block_least {e : Nat} {B : Mat e e} (I : BlockIso A B) (x : Point A) (hx : Least x n) :
    Least (I.act x) n :=
  ⟨hx.1,(I.period x n).mpr hx.2.1,fun j jp small eq=>hx.2.2 _ jp small ((I.period x j).mp eq)⟩

theorem block_distinct {e : Nat} {B : Mat e e} (I : BlockIso A B) {x y : Point A} (ne : ¬ Same x y) :
    ¬ Same (I.act x) (I.act y) := by
  rintro ⟨i,he⟩
  apply ne
  have t := congrArg I.inv he
  rw [I.backward.shift,I.left,I.left] at t
  exact ⟨i,t⟩

variable (S : Spec A H) {b : Nat}
variable (bridge : ∀ u v : Fin d,Nonempty (PeriodBound.Walk A u v b))
variable {h : CyclicLive (resetGraph S) S.hub} (C : UnitChart (liveGraph h) r)

theorem chart_hub_iff (x : Point A) (i : Int) :
    ((S.chartEncode bridge C x).word i).src=C.hub ↔ (S.encode x).state i=S.hub := by
  change C.index (⟨(S.encode x).state i,S.state_live bridge x i⟩ : (liveGraph h).Vertex)=C.hub ↔ _
  constructor
  · intro eq
    have e:=congrArg C.vertex eq
    rw [C.at_index,C.hub_eq] at e
    exact congrArg Subtype.val e
  · intro eq
    have e:(⟨(S.encode x).state i,S.state_live bridge x i⟩ : (liveGraph h).Vertex)=(liveGraph h).hub := Subtype.ext eq
    rw [e,← C.hub_eq,C.index_vertex]

theorem chart_avoids_pivot (x : Point A) (avoid : ∀ i,x.word i≠S.pivot) :
    AvoidsHub C.hub (S.chartEncode bridge C x) :=
  fun i hit => S.avoiding_lifts x avoid i ((chart_hub_iff S bridge C x i).mp hit)

theorem chart_avoids_small (small : n≤H) (x : Point A) (hx : Least x n) :
    AvoidsHub C.hub (S.chartEncode bridge C x) := by
  intro i hit
  have atHub := (chart_hub_iff S bridge C x i).mp hit
  have eq := congrArg (fun z=> (S.encode z).state i) hx.2.1
  dsimp only at eq
  rw [S.encode_shift] at eq
  change (S.encode x).state ((n:Int)+i)=(S.encode x).state i at eq
  have np := hx.1
  have sep := S.separated (S.encode x) atHub (eq.trans atHub) (by omega : i<(n:Int)+i)
  omega

include bridge in
/-- The left chart is already phase-rich at every positive period:
no subsequent precision choice occurs in this theorem. -/
theorem chart_supply (L : Nat) (large : L≤H)
    (two : ∀ n≥L, ∃ x y : Point (deleted S.pivot), Least x n ∧ Least y n ∧ ¬ Same x y) :
    HubOrbitSupply C.matrix C.hub := by
  intro n np
  let I := S.chartIso bridge C
  by_cases small : n≤H
  · left
    intro x hx
    have hi := block_least I.flip x hx
    have t := chart_avoids_small S bridge C small (I.inv x) hi
    change AvoidsHub C.hub (I.act (I.inv x)) at t
    rwa [I.right] at t
  · right
    obtain ⟨x,y,hx,hy,ne⟩ := two n (by omega)
    have nx : ¬ Same (liftedPoint S.pivot x) (liftedPoint S.pivot y) := by
      rintro ⟨i,he⟩
      exact ne ⟨i,liftedPoint_injective _ he⟩
    refine ⟨I.act (liftedPoint S.pivot x),I.act (liftedPoint S.pivot y),
      block_least I _ (liftedPoint_least _ x hx),block_least I _ (liftedPoint_least _ y hy),block_distinct I nx,?_,?_⟩
    · exact chart_avoids_pivot S bridge C _ (fun i=>lift_ne S.pivot (x.word i))
    · exact chart_avoids_pivot S bridge C _ (fun i=>lift_ne S.pivot (y.word i))

#print axioms chart_supply
end SFTDimension.PhaseSupply
