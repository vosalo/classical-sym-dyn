import SFTDimension.RichRetimedSeed
import SFTDimension.PaidReferenceBounds
import SFTDimension.PaidCommonJet
import SFTDimension.RetimingCapCode

/-! Payment of distinct retimed seed weights. The geometric Prepared
record uses jet depth zero as a shape; the genuine nonzero depth jet
is stored independently with distinct D and W. Thus all exact port
factor identities and chart bounds transfer unchanged. -/
namespace SFTDimension.PrepaidPorts
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
variable {c h n E t m : Nat} {X : State c} {v : Fin c} {D W : Fin X.rank→Nat}
theorem spend_rich_seed (g : RichSeedProfile c (X.hub v) D W h n E t m X.table) (clr : Cleared v X h)
    (L : List (Edge X.rank))
    (into : ∀ i∈L, i.src=X.hub v ∧ i.dst≠X.hub v ∧ i.extra=E)
    (cost : ∀ j,multiplicity L j≤(m:Int)) :
    ∃ (sg : Good (Spend.table X.table L)) (sf : FiniteTable (Spend.table X.table L)),
      let Y : State c := ⟨X.rank,X.core,Spend.table X.table L,sg,sf⟩
      Reach v X Y ∧ Cleared v Y h ∧ SeedProfile c (Y.hub v) D W h n E t Y.table ∧
      (∀ j : Edge X.rank,j.src=X.hub v→j.dst=X.hub v→
        X.table j + products X.table L j=Y.table j) := by
  have cap (j : Edge X.rank) : multiplicity L j≤X.table j := by
    by_cases q : j∈L
    · obtain ⟨s,d,k⟩ := into j q
      have b := (g.connectors j.dst d 0 (Nat.zero_le _)).1
      have eq : j=⟨X.hub v,j.dst,E+0⟩ := Edge.ext s rfl (by change j.extra=E+0; simpa using k)
      rw [←eq] at b
      have z := cost j
      omega
    · rw [multiplicity_zero q]
      exact X.good j
  have buy : ∀ i∈L, i.src=X.hub v ∧ i.dst≠X.hub v := fun i hi => ⟨(into i hi).1,(into i hi).2.1⟩
  obtain ⟨f,_,fk,sf⟩ := Spend.passage X.good X.finite buy cap
  let Y : State c := ⟨X.rank,X.core,Spend.table X.table L,Spend.good X.good cap,sf⟩
  have fixed (j : Edge X.rank) (ne : j.src≠X.hub v) : Y.table j=X.table j :=
    Spend.fixed buy j ne
  refine ⟨Y.good,sf,⟨RankTiling.Iso.ofSame f,fk⟩,?_,?_,?_⟩
  · intro j hj low
    change Y.table (RankTiling.incEdge X.core j)=0
    rw [fixed _ (fun eq=>hj.1 (RankTiling.inc_inj X.core eq))]
    exact clr j hj low
  · refine ⟨g.ordinary,g.marked,?_,?_,?_⟩
    · intro j lt hs ht he hm
      rw [fixed j hs]; exact g.sparse j lt hs ht he hm
    · intro j hj eq lt
      have nh : j.src≠X.hub v := fun eq=>by
        rw [eq] at hj; change c≤v.val at hj; have := v.isLt; omega
      rw [fixed j nh]; exact g.loops j hj eq lt
    · intro j hj k hk
      obtain ⟨e,x⟩ := g.connectors j hj k hk
      have z := cost ⟨X.hub v,j,E+k⟩
      have b := Spend.reserved X.good ⟨X.hub v,j,E+k⟩ 1 (by omega :
        1+multiplicity L ⟨X.hub v,j,E+k⟩≤X.table ⟨X.hub v,j,E+k⟩)
      change 0<Y.table ⟨X.hub v,j,E+k⟩ ∧ 0<Y.table ⟨j,X.hub v,E+k+W j⟩
      rw [fixed ⟨j,X.hub v,E+k+W j⟩ hj]
      change 1≤Y.table ⟨X.hub v,j,E+k⟩ at b
      omega
  · intro j s d
    change X.table j+products X.table L j=Spend.table X.table L j
    rw [Spend.exact_count,multiplicity_zero (fun q=>(into j q).2.1 d),Int.sub_zero]


#print axioms spend_rich_seed
end SFTDimension.PrepaidPorts

namespace SFTDimension.MarkedBorder
open Rectangle
theorem SeedJet.zero_capped {c d E N : Nat} {o : Fin d} {D W : Fin d→Nat}
    {A : Counts d} (g : SeedJet c o D W E N A) : CappedJet c o W E 0 A := by
  refine ⟨g.ordinary,?_,?_,?_⟩
  · intro j ne k small; omega
  · intro j ne k small; omega
  · intro i j ni nj outside k small; omega
end SFTDimension.MarkedBorder

namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {c h n E t m N : Nat} {X : State c} {v : Fin c} {D W : Fin X.rank→Nat}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem prepare_seed_with_reference (g : RichSeedProfile c (X.hub v) D W h n E t (2*m) X.table)
    (clr : Cleared v X h) (a : Fin X.rank) (ane : a≠X.hub v)
    (aw : a.val<c)
    (I O : Fin X.rank→Nat) (HI HO : Nat)
    (bi : ∀j,I j≤HI) (bo : ∀j,O j≤HO)
    (li : ∀j,E<I j) (lo : ∀j,E+W j<O j)
    (nN : N≤n) (iN : ∀j,N≤I j) (oN : ∀j,N≤O j)
    (hn : 2*h≤n) (s u M a0 b e x y S : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (mp : 0≤M) (ap : 0≤a0) (bp : 0≤b) (ep : 0≤e) (xp : 0≤x) (yp : 0≤y)
    (massW : sum X.rank (fun j=>(s*u)^W j)≤S)
    (budOld : u^(h+1)*M≤s^(2*(E+1))*a0)
    (budMark : u^(n+1)*M≤s^(2*(E+1)+2*h)*(b*(s*u)^(2*h)))
    (budEntry : ∀j,u^(I j+1)*M≤s^(E+W j+1)*e)
    (budExit : M≤s^(E+1)*x)
    (budExitTail : ∀j,u^(O j+1)*M≤s^(E+1)*(y*(s*u)^W j))
    (ret : FullFirstMassBound X.table (X.hub v) s M) :
    ∃ P : Prepared X v W E m 0,
      SeedJet c (X.hub v) D W E N P.old ∧
      FullFirstMassBound P.table (srcHub (X.hub v)) s M ∧
      NormBound (s*u) (1+((s*u+(a0+b))+(x+((1+e)+M)))) (logicalPresentation (K:=K) P.old) ∧
      RightWeightBound (s*u) (1+((s*u+(a0+b))+((1+y)+(((1+e)+M)*S))))
        (fun j=>(s*u)^W j) (logicalPresentation (K:=K) P.old) ∧
      WA W (logicalPresentation (K:=K) P.old) ∧
      (∃ f : Conj X.table P.old, Retiming.Keeps (X.hub v) f ∧ Retiming.IntervalLocal (X.hub v) f) := by
  let o := X.hub v
  let L := entrances (m:=m) o E
  let R := exitTable (m:=m) o E W
  let pay := payer (m:=m) o a
  let payL := DistributedReserve.payList (o:=o) pay L
  have aw' : W a=W o := by rw [(g.ordinary _ aw).2,(g.ordinary _ v.isLt).2]
  have pay_into (i : Edge X.rank) (hi : i∈payL) : i.src=o ∧ i.dst≠o ∧ i.extra=E := by
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hi
    have jE := (entrance_mem_iff o E j).mp mem
    exact ⟨rfl,payer_ne o a ane j,jE.2.2⟩
  obtain ⟨sg,sf,reach,cleared,mark,loops⟩ :=
    spend_rich_seed g clr payL pay_into (fun j=>by
      have z := payment_bound (m:=m) o a E j
      simpa only [Int.natCast_mul] using z)
  let Y : State c := ⟨X.rank,X.core,Spend.table X.table payL,sg,sf⟩
  change Reach v X Y at reach
  change SeedProfile c (Y.hub v) D W h n E t Y.table at mark
  have retY : FullFirstMassBound Y.table o s M := by
    obtain ⟨f,fk⟩ := reach
    exact ret.rank_transport X.good X.finite Y.good Y.finite _ fk
  obtain ⟨B,pass,fin,good,bIn,bOut,deleted,protect,one,cap,retB,_,_,un,wtn⟩ :=
    mark.capped_two_border_reference cleared (by omega) W (fun j q=>(mark.ordinary j q).2) (fun _=>Nat.le_refl _) I O HI HO bi bo li lo
      s u M a0 b e x y S sp hs up hu mp ap bp ep xp yp massW budOld budMark budEntry budExit budExitTail retY
  have gLoop (k : Nat) : Y.table ⟨o,o,k⟩≤B ⟨o,o,k⟩ :=
    protect _ (fun q=>q.2.1 rfl) (fun q=>q.2.1 rfl)
  have payBudget (k : Nat) : products X.table payL ⟨o,o,k⟩≤B ⟨o,o,k⟩ := by
    have z := loops ⟨o,o,k⟩ rfl rfl
    have x := X.good ⟨o,o,k⟩
    have y := gLoop k
    change X.table ⟨o,o,k⟩+products X.table payL ⟨o,o,k⟩=Y.table ⟨o,o,k⟩ at z
    omega
  have exitCap (i : Edge (rank X.rank m)) (hi : i∈L) (k : Nat) :
      R ⟨i.dst,srcHub o,k⟩≤X.table ⟨pay i,o,k⟩ := by
    unfold R exitTable
    split
    · next e =>
      have q := e.2.2
      change k=E+W (copyOf o i.dst) at q
      rw [←payer_weight o a W aw' i] at q
      have ex := (g.connectors (pay i) (payer_ne o a ane i) 0 (Nat.zero_le _)).2
      rw [q]
      simp only [Nat.add_zero] at ex
      change ((2*m:Nat):Int)+1≤X.table ⟨pay i,o,E+W (pay i)⟩ at ex
      change 1≤X.table ⟨pay i,o,E+W (pay i)⟩
      omega
    · exact X.good _
  have into (i : Edge (rank X.rank m)) (hi : i∈L) :
      i.src=Rectangle.inc (old_le X.rank m) o ∧ X.rank≤i.dst.val :=
    ⟨((entrance_mem_iff o E i).mp hi).1,((entrance_mem_iff o E i).mp hi).2.1⟩
  have rf := exit_finite (m:=m) o E W (2*h) (fun j=>g.seed_le j)
  obtain ⟨G,ge,gx,gfresh,gg,gf,giso,_,_,_,_⟩ := split_paid (h:=old_le X.rank m)
    good fin into (exit_good o E W) rf (exit_support o E W) exitCap payBudget
  obtain ⟨f,fk,fl⟩ := Spend.strong X.good sg (o:=o) (L:=payL)
    (fun i hi=>⟨(pay_into i hi).1,(pay_into i hi).2.1⟩)
  obtain ⟨p,pk,pl⟩ := cap
  let strong : Conj X.table B := f.thenIso p
  have strongK : Retiming.Keeps o strong := fk.thenIso pk
  have strongL : Retiming.IntervalLocal o strong := fl.thenIso fk pl
  let f' : RankTiling.Iso (lab X.table) (lab B) := .ofSame strong
  have fk' : RankTiling.Keeps o o f' := fun _ h _=>strongK.visit h _
  obtain ⟨q,qk⟩ := giso
  have internal (j : Edge X.rank) (hs : j.src≠o) (ht : j.dst≠o) : B j=X.table j := by
    rw [deleted j hs ht]
    exact Spend.fixed (fun i hi=>⟨(pay_into i hi).1,(pay_into i hi).2.1⟩) j hs
  have menu (k : Nat) : X.table ⟨o,o,k⟩≤B ⟨o,o,k⟩ := by
    have z := loops ⟨o,o,k⟩ rfl rfl
    have y := product_nonneg X.good payL ⟨o,o,k⟩
    have q := gLoop k
    change X.table ⟨o,o,k⟩+products X.table payL ⟨o,o,k⟩=Y.table ⟨o,o,k⟩ at z
    omega
  have seedJet := seed_actual_jet g.toSeed I O nN iN oN bIn bOut internal
  let P : Prepared X v W E m 0 := ⟨B,good,fin,⟨f',fk'⟩,seedJet.zero_capped,
    fun j ne=>(one j ne).1,fun j ne=>(one j ne).2,internal,menu,
    G,ge,gx,gfresh,gg,gf,⟨f'.comp q,fk'.comp qk⟩⟩
  refine ⟨P,seedJet,retB.rank_transport good fin gg gf q qk,un,wtn,?_,⟨strong,strongK,strongL⟩⟩
  exact mark.capped_reference_filtered hn W (fun j q=>(mark.ordinary j q).2) (fun _=>Nat.le_refl _) O lo bOut deleted


#print axioms prepare_seed_with_reference
section ActualJet
variable (P : Prepared X v W E m 0)
theorem separated_seed_jet (jet : SeedJet c (X.hub v) D W E N P.old) : SeparatedJet c (srcHub (m:=m) (X.hub v))
    (weights (X.hub v) W) (loopProfile (X.hub v) D m) E N P.table := by
  let r := rank X.rank m
  let o := X.hub v
  have oldwt (j : Fin r) (h : j.val<X.rank) : weights o W j=W ⟨j.val,h⟩ := by
    have z := old_copy (m:=m) o ⟨j.val,h⟩
    exact congrArg W z
  have oldlp (j : Fin r) (h : j.val<X.rank) : loopProfile o D m j=D ⟨j.val,h⟩ := by
    unfold loopProfile
    rw [if_pos h]
    exact congrArg D (old_copy (m:=m) o ⟨j.val,h⟩)
  have hOld (j : Fin r) (h : j.val<X.rank) (ne : j≠srcHub o) : (⟨j.val,h⟩ : Fin X.rank)≠o :=
    fun z=>ne (Fin.ext (congrArg (fun z : Fin X.rank=>z.val) z))
  refine ⟨?_,?_,?_,?_⟩
  · intro j oj
    have h : j.val<X.rank := Nat.lt_of_lt_of_le oj X.core
    rw [oldwt j h]
    exact jet.ordinary _ oj
  · intro j ne k small
    by_cases h : j.val<X.rank
    · change P.table (incEdge (old_le X.rank m) ⟨o,⟨j.val,h⟩,k⟩)=_
      rw [P.old_nonloop _ (.inr (hOld j h ne))]
      exact jet.entrance _ (hOld j h ne) _ small
    · have g : X.rank≤j.val := by omega
      rw [P.fresh_target _ g]
      simp [g]
  · intro j ne k small
    by_cases h : j.val<X.rank
    · rw [oldwt j h]
      change P.table (incEdge (old_le X.rank m) ⟨⟨j.val,h⟩,o,k⟩)=_
      rw [P.old_nonloop _ (.inl (hOld j h ne))]
      exact jet.exit _ (hOld j h ne) _ small
    · have g : X.rank≤j.val := by omega
      rw [P.fresh_source _ g]
      unfold exitTable weights
      simp [g]
  · intro i j ni nj outside k small
    by_cases hi : i.val<X.rank
    · by_cases hj : j.val<X.rank
      · have ine := hOld i hi ni
        have jne := hOld j hj nj
        have oldOut : c≤(⟨i.val,hi⟩ : Fin X.rank).val ∨ c≤(⟨j.val,hj⟩ : Fin X.rank).val := outside
        have q := jet.marked _ _ ine jne oldOut k small
        rw [oldlp i hi]
        change P.table (incEdge (old_le X.rank m) ⟨⟨i.val,hi⟩,⟨j.val,hj⟩,k⟩)=_
        rw [P.old_nonloop _ (.inl ine)]
        have e : i=j ↔ (⟨i.val,hi⟩ : Fin X.rank)=⟨j.val,hj⟩ :=
          ⟨fun z=>Fin.ext (congrArg (fun z : Fin r=>z.val) z),fun z=>Fin.ext (congrArg (fun z : Fin X.rank=>z.val) z)⟩
        by_cases s : i=j
        · simp only [s,true_and] at q ⊢
          exact q
        · simp only [s,show ¬(⟨i.val,hi⟩ : Fin X.rank)=⟨j.val,hj⟩ from fun z=>s (e.mpr z),false_and,if_false] at q ⊢
          exact q
      · have g : X.rank≤j.val := by omega
        rw [P.fresh_target _ g]
        have ne : i≠j := by intro z; rw [←z] at hj; contradiction
        simp [ni,g,ne]
    · have g : X.rank≤i.val := by omega
      rw [P.fresh_source _ g]
      unfold exitTable loopProfile
      simp [g,nj,hi]

#print axioms SeparatedJet.common_off

#print axioms separated_seed_jet
end ActualJet
end SFTDimension.PrepaidPorts.Board
