import SFTDimension.PreparedPaidBoard
import SFTDimension.CommonWeightedReference
import SFTDimension.MarkedWeightPolicy

/-! Simultaneous actual paid-grid preparation and uniform capped
reference, preserving the original first-return mass at each real
named move. The payment alters no deleted block or weight. -/
namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {c h n E t m N : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem prepare_with_reference (g : RichExtract.Mark X v D h n E t (2*m))
    (clr : Cleared v X h) (a : Fin X.rank) (ane : a≠X.hub v)
    (aw : a.val<c)
    (I O : Fin X.rank→Nat) (HI HO : Nat)
    (bi : ∀j,I j≤HI) (bo : ∀j,O j≤HO)
    (li : ∀j,E<I j) (lo : ∀j,E+D j<O j)
    (nN : N≤n) (iN : ∀j,N≤I j) (oN : ∀j,N≤O j)
    (hn : h≤n) (s u M a0 b e x y S : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (mp : 0≤M) (ap : 0≤a0) (bp : 0≤b) (ep : 0≤e) (xp : 0≤x) (yp : 0≤y)
    (massW : sum X.rank (fun j=>(s*u)^D j)≤S)
    (budOld : u^(h+1)*M≤s^(2*(E+1))*a0)
    (budMark : u^(n+1)*M≤s^(2*(E+1)+h)*(b*(s*u)^h))
    (budEntry : ∀j,u^(I j+1)*M≤s^(E+D j+1)*e)
    (budExit : M≤s^(E+1)*x)
    (budExitTail : ∀j,u^(O j+1)*M≤s^(E+1)*(y*(s*u)^D j))
    (ret : FullFirstMassBound X.table (X.hub v) s M) :
    ∃ P : Prepared X v D E m N,
      FullFirstMassBound P.table (srcHub (X.hub v)) s M ∧
      NormBound (s*u) (1+((s*u+(a0+b))+(x+((1+e)+M)))) (logicalPresentation (K:=K) P.old) ∧
      RightWeightBound (s*u) (1+((s*u+(a0+b))+((1+y)+(((1+e)+M)*S))))
        (fun j=>(s*u)^D j) (logicalPresentation (K:=K) P.old) ∧
      WA D (logicalPresentation (K:=K) P.old) := by
  let o := X.hub v
  let L := entrances (m:=m) o E
  let R := exitTable (m:=m) o E D
  let pay := payer (m:=m) o a
  let payL := DistributedReserve.payList (o:=o) pay L
  have aw' : D a=D o := by rw [g.ordinary _ aw,g.ordinary _ v.isLt]
  have pay_into (i : Edge X.rank) (hi : i∈payL) : i.src=o ∧ i.dst≠o ∧ i.extra=E := by
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hi
    have jE := (entrance_mem_iff o E j).mp mem
    exact ⟨rfl,payer_ne o a ane j,jE.2.2⟩
  obtain ⟨sg,sf,reach,cleared,mark,loops⟩ :=
    spend_mark g clr payL pay_into (fun j=>by
      have z := payment_bound (m:=m) o a E j
      simpa only [Int.natCast_mul] using z)
  let Y : State c := ⟨X.rank,X.core,Spend.table X.table payL,sg,sf⟩
  change Reach v X Y at reach
  change CoreExtract.Mark Y v D h n E t at mark
  have retY : FullFirstMassBound Y.table o s M := by
    obtain ⟨f,fk⟩ := reach
    exact ret.rank_transport X.good X.finite Y.good Y.finite _ fk
  obtain ⟨B,pass,fin,good,bIn,bOut,deleted,protect,one,retB,ent,ext,un,wtn⟩ :=
    capped_two_border_reference mark cleared hn D mark.ordinary (fun _=>Nat.le_refl _) I O HI HO bi bo li lo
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
      change k=E+D (copyOf o i.dst) at q
      rw [←payer_weight o a D aw' i] at q
      have ex := (g.connectors (pay i) (payer_ne o a ane i) 0 (Nat.zero_le _)).2
      rw [q]
      simp only [Nat.add_zero] at ex
      change ((2*m:Nat):Int)+1≤X.table ⟨pay i,o,E+D (pay i)⟩ at ex
      change 1≤X.table ⟨pay i,o,E+D (pay i)⟩
      omega
    · exact X.good _
  have into (i : Edge (rank X.rank m)) (hi : i∈L) :
      i.src=Rectangle.inc (old_le X.rank m) o ∧ X.rank≤i.dst.val :=
    ⟨((entrance_mem_iff o E i).mp hi).1,((entrance_mem_iff o E i).mp hi).2.1⟩
  have rf := exit_finite (m:=m) o E D h (fun j=>mark.duration_le j)
  obtain ⟨G,ge,gx,gfresh,gg,gf,giso,_,_,_,_⟩ := split_paid (h:=old_le X.rank m)
    good fin into (exit_good o E D) rf (exit_support o E D) exitCap payBudget
  obtain ⟨f,fk⟩ := reach
  obtain ⟨p,pk⟩ := pass.action
  let p' : RankTiling.Iso (lab Y.table) (lab B) := .ofSame p
  have pk' : RankTiling.Keeps o o p' := fun _ h _=>pk.visit h _
  let f' := f.comp p'
  have fk' : RankTiling.Keeps o o f' := fk.comp pk'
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
  let P : Prepared X v D E m N := ⟨B,good,fin,⟨f',fk'⟩,capped_actual_jet g.toMark I O nN iN oN bIn bOut internal,
    fun j ne=>(one j ne).1,fun j ne=>(one j ne).2,internal,menu,
    G,ge,gx,gfresh,gg,gf,⟨f'.comp q,fk'.comp qk⟩⟩
  refine ⟨P,retB.rank_transport good fin gg gf q qk,un,wtn,?_⟩
  exact capped_reference_filtered mark hn D mark.ordinary (fun _=>Nat.le_refl _) O lo bOut deleted

#print axioms prepare_with_reference
end SFTDimension.PrepaidPorts.Board

namespace SFTDimension.PrepaidPorts.Board
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open RankFreeCapNorm WeightFilteredAlgebra
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d m : Nat} (o : Fin d) (D : Fin d→Nat) (r : K)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
/-- Copying every weight in every paid identity block multiplies the
weight sum by exactly the number of blocks (including the old block).
There is no maximum-rank-dependent error. -/
theorem weight_sum_eq (m : Nat) :
    sum (rank d m) (fun j=>r^weights o D j)=((m+1:Nat):K)*sum d (fun j=>r^D j) := by
  have sum_eq {a b : Nat} (q : a=b) (f : Fin a→K) : sum a f=sum b (fun j=>f (Fin.cast q.symm j)) := by subst b; rfl
  induction m with
  | zero=>
    have q : rank d 0=d := by unfold rank; simp
    rw [sum_eq q]
    have e (j : Fin d) : weights (m:=0) o D (Fin.cast q.symm j)=D j := by
      unfold weights copyOf; congr 1; exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simp only [e,Nat.zero_add,Semiring.natCast_one,one_mul]
  | succ m ih=>
    have eq : rank d (m+1)=rank d m+d := by unfold rank; rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
    rw [sum_eq eq]
    rw [SeriesBlockComparison.sum_blocks]
    have first (j : Fin (rank d m)) : weights (m:=m+1) o D (Fin.cast eq.symm (Fin.castAdd d j))=weights (m:=m) o D j := rfl
    have last (j : Fin d) : weights (m:=m+1) o D (Fin.cast eq.symm (Fin.natAdd (rank d m) j))=D j := by
      unfold weights copyOf
      congr 1
      apply Fin.ext
      change (d+m*d+j.val)%d=j.val
      rw [Nat.add_mod (d+m*d) j.val,Nat.add_mod d (m*d)]
      simp [Nat.mod_eq_of_lt j.isLt]
    simp only [first,last,ih,Semiring.natCast_add]
    grind

#print axioms weight_sum_eq
end SFTDimension.PrepaidPorts.Board
