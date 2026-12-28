import SFTDimension.PreparedSupplierMenu
import SFTDimension.FirstMassEquivalence
import SFTDimension.FirstReturnBudget

/-! Common first-return counts alone transport the full positive
named mass estimate. No comparison conjugacy between shifts is
required; draining at the finite cutoff is performed separately. -/
namespace SFTDimension.ReturnPathMass
open Rectangle Retiming ReturnRenewal
open HubPaddingSupply.ReturnPrefix
open Lean.Grind Semiring Std AnalyticMatrix
variable {d e : Nat} {A : Counts d} {B : Counts e} {o : Fin d} {p : Fin e}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {s M : K} {N : Nat}
set_option linter.unusedSectionVars false

theorem FirstMassAt.common_counts (ra : FirstMassAt A o s M N)
    (goodA : Good A) (finA : IsolateShort.FiniteTable A)
    (goodB : Good B) (finB : IsolateShort.FiniteTable B)
    (f : Nat→Nat) (common : ∀k,0<k→k≤N→Card (Based A o k) (f k) ∧ Card (Based B p k) (f k)) :
    FirstMassAt B p s M N := by
  obtain ⟨C,rC,_,_,zC,_,_⟩ :=
    MarkedBorder.variable_drain (o:=o) goodA finA (fun _=>N) N (fun _=>Nat.le_refl _)
  obtain ⟨D,rD,_,_,zD,_,_⟩ :=
    MarkedBorder.variable_drain (o:=p) goodB finB (fun _=>N) N (fun _=>Nat.le_refl _)
  obtain ⟨g,gkeep⟩ := rC.conj_keeps o (fun _ a=>a.2.1)
  obtain ⟨h,hkeep⟩ := rD.conj_keeps p (fun _ a=>a.2.1)
  let g' := RankTiling.Iso.ofSame g
  let h' := RankTiling.Iso.ofSame h
  have gk : RankTiling.Keeps o o g' := gkeep
  have hk : RankTiling.Keeps p p h' := hkeep
  have cshort : NoShortEntries C o N := fun i s t h=>zC i ⟨s,t,h⟩
  have dshort : NoShortEntries D p N := fun i s t h=>zD i ⟨s,t,h⟩
  have count (k : Nat) (small : k<N) : C ⟨o,o,k⟩=D ⟨p,p,k⟩ := by
    have pos : 0<k+1 := by omega
    have ca := Card.transport (loop_card (A:=C) (o:=o) pos) loopBased loopBased_inj
      (classify (A:=C) (o:=o) (k:=k+1) (fun j s t h=>cshort j s t (by omega)) pos)
    have cb := Card.transport (loop_card (A:=D) (o:=p) pos) loopBased loopBased_inj
      (classify (A:=D) (o:=p) (k:=k+1) (fun j s t h=>dshort j s t (by omega)) pos)
    obtain ⟨a,b⟩ := common (k+1) pos (by omega)
    have eA := Card.unique ca (based_transport g' gk a)
    have eB := Card.unique cb (based_transport h' hk b)
    have eq := eA.trans eB.symm
    change (C ⟨o,o,k⟩).toNat=(D ⟨p,p,k⟩).toNat at eq
    have ac := rC.good ⟨o,o,k⟩
    have bd := rD.good ⟨p,p,k⟩
    omega
  have rc : FirstMassAt C o s M N :=
    (FirstMassAt.route_iff rC (fun i a=>a.2.1)).mp ra
  have rd := rc.short_compare dshort count
  exact (FirstMassAt.route_iff rD (fun i a=>a.2.1)).mpr rd

theorem FullFirstMassBound.common_counts (ra : FullFirstMassBound A o s M)
    (goodA : Good A) (finA : IsolateShort.FiniteTable A)
    (goodB : Good B) (finB : IsolateShort.FiniteTable B)
    (f : Nat→Nat) (common : ∀k,0<k→Card (Based A o k) (f k) ∧ Card (Based B p k) (f k)) :
    FullFirstMassBound B p s M :=
  of_cuts (fun N=>(ra.at_cut (N:=N)).common_counts goodA finA goodB finB f (fun k pos _=>common k pos))

#print axioms FirstMassAt.common_counts
#print axioms FullFirstMassBound.common_counts
end SFTDimension.ReturnPathMass

namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal ReturnPathMass Lean.Grind Semiring Std
variable {d e : Nat} {A : Mat d d} {B : Mat e e}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {s M : K}

theorem PreparedPair.common_mass (P : PreparedPair A B)
    (left : FullFirstMassBound P.C.table P.C.hub s M) :
    FullFirstMassBound P.D.table P.D.hub s M :=
  left.common_counts P.C.good P.C.finite P.D.good P.D.finite P.f P.sameReturns

#print axioms PreparedPair.common_mass
end SFTDimension.CommonHubMatching
