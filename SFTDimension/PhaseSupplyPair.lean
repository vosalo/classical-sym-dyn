import SFTDimension.PhaseSupplyReset

/-! Simultaneous common-hub preparation with every period's principal
supply chosen in the correct quantifier order. Distinct shifts need only
have the given ordered dimension isomorphism. -/
namespace SFTDimension.PhaseSupply
open Bipartite ReturnRenewal Rectangle IsolatedInventory SuffixMatchReset CommonHubCount
open CommonHubPivotPreparation PeriodicAction CommonHubMatching
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

structure RichPair (A : Mat d d) (B : Mat e e) where
  P : PreparedPair A B
  rich : HubOrbitSupply P.C.matrix P.C.hub

theorem general_prepared_rich (pa : Primitive A) (pb : Primitive B)
    (na : MissingPeriod.hasCutoff A=true) (nb : MissingPeriod.hasCutoff B=true)
    (U : Iso A B) : Nonempty (RichPair A B) := by
  have traces := NegativeTests.orbit_iff.mpr (congrFun (Signed.same_counts U))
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
  -- The new cutoff depends only on the already selected pivot deletion.
  obtain ⟨T0,two⟩:=eventual_two_orbits dp bp
  obtain ⟨L,hL⟩ := TerminalAbundance.eventual_family (R:=R) p q'.dst dp bp
  obtain ⟨M0,hM⟩ := TerminalAbundance.eventual_family (R:=tr R) q' p.dst pq' bq'
  let H := max (max L M0) (max T0 1)
  have Hp : 0<H := by unfold H; omega
  obtain ⟨F,fp,fspare⟩ := hL H (by unfold H; omega)
  subst p
  obtain ⟨K,kp,kspare⟩ := hM H (by unfold H; omega)
  obtain ⟨b,ab,bc⟩ := common_based inter F K (congrArg Arrow.dst kp)
  have live : ∃ n,0<n ∧ 0<b n := by
    obtain ⟨n,h,p⟩ := terminal_live F (positive _ _)
    have e := Card.unique (ab n) (Terminal.base_card F n)
    exact ⟨n,h,e.symm ▸ p⟩
  obtain ⟨ha,hb,r,s,C,D,f,hf,avo⟩ := live_chart_pair F.spec K.spec tr' b ab bc live
  obtain ⟨x,_,_,last,avoid,no⟩ := fspare F.pivot.dst
  obtain ⟨y,_,_,last',avoid',no'⟩ := kspare K.pivot.dst
  obtain ⟨sp⟩ := F.unselected_of_spare x Hp last avoid no
  rw [←kp] at last' avoid'
  obtain ⟨sq⟩ := K.unselected_of_spare y Hp last' avoid' no'
  obtain ⟨a,br₁⟩ := F.spec.avoidWalks_of_primitive dp
  have pb' : Primitive (TerminalAbundance.deleted K.pivot) := kp.symm ▸ pq'
  obtain ⟨c,br₂⟩ := K.spec.avoidWalks_of_primitive pb'
  obtain ⟨two₁,path₁⟩ := F.spec.live_path_data br₁ sp Hp ha
  obtain ⟨two₂,path₂⟩ := K.spec.reflected_live_path_data br₂ sq Hp hb
  obtain ⟨u,σ,si,scover,pσ,bσ⟩ := C.primitive_full_deletion (2*a+2*H+1) (by omega) two₁ (path₁ _ (Nat.le_refl _))
  obtain ⟨v,τ,ti,tcover,pτ,bτ⟩ := D.primitive_full_deletion (2*c+2*H+1) (by omega) two₂ (path₂ _ (Nat.le_refl _))
  let bridge₁ (i j) := Nonempty.intro (Classical.choose (br₁ a (Nat.le_refl _) i j))
  let bridge₂ (i j) := Nonempty.intro (Classical.choose (br₂ c (Nat.le_refl _) i j))
  let L' := F.spec.chartIso bridge₁ C
  let T' := CommonHubReverseCode.chartIso K.spec bridge₂ D
  have pc := primitive_of_occurring pm L' (by have := C.hub.isLt; omega) C.live_vertex_occurs
  have pd := primitive_of_occurring pn T' (by have := D.hub.isLt; omega) D.live_vertex_occurs
  obtain ⟨V'',hV''⟩ := TrackedWindows.primitive_traversal pm pc L'
  obtain ⟨W'',hW''⟩ := TrackedWindows.primitive_traversal pn pd T'
  have rs := chart_supply F.spec bridge₁ C T0 (by unfold H; omega) two
  exact ⟨⟨⟨_,_,ha,hb,r,s,C,D,I.thenIso L',J.thenIso T',V.thenIso V'',W.thenIso W'',
    hV.comp hV'',hW.comp hW'',pc,pd,f,hf,avo,u,v,σ,τ,si,scover,pσ,bσ,ti,tcover,pτ,bτ⟩,rs⟩⟩

#print axioms general_prepared_rich
end SFTDimension.PhaseSupply
