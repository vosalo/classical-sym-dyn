import SFTDimension.PaidPortBoard
import SFTDimension.CappedCommonModel

/-! Complete old-chart spend/cap/split construction. The old capped
reference is retained as a genuine table, with a precise formula
relating its paid stabilization to the new physical marked board. -/
namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
variable {c h n E t m N : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}

structure Prepared (X : State c) (v : Fin c) (D : Fin X.rank→Nat) (E m N : Nat) where
  old : Counts X.rank
  oldGood : Good old
  oldFinite : FiniteTable old
  oldReach : ∃ f : RankTiling.Iso (lab X.table) (lab old), RankTiling.Keeps (X.hub v) (X.hub v) f
  oldJet : CappedJet c (X.hub v) D E N old
  oldEntrance : ∀ j,j≠X.hub v→old ⟨X.hub v,j,E⟩=1
  oldExit : ∀ j,j≠X.hub v→old ⟨j,X.hub v,E+D j⟩=1
  oldInternal : ∀ j : Edge X.rank,j.src≠X.hub v→j.dst≠X.hub v→old j=X.table j
  oldMenu : ∀ k,X.table ⟨X.hub v,X.hub v,k⟩ ≤ old ⟨X.hub v,X.hub v,k⟩
  grid : Grid (pad old (rank X.rank m)) (srcHub (m:=m) (X.hub v))
  gridEntry : grid.entrances=entrances (X.hub v) E
  gridExit : grid.exits=exitTable (X.hub v) E D
  gridFresh : ∀ j,grid.fresh j↔X.rank≤j.val
  targetGood : Good grid.table
  targetFinite : FiniteTable grid.table
  targetReach : ∃ f : RankTiling.Iso (lab X.table) (lab grid.table),
    RankTiling.Keeps (X.hub v) (srcHub (m:=m) (X.hub v)) f

namespace Prepared
variable (P : Prepared X v D E m N)

abbrev table := P.grid.table

theorem old_nonloop (j : Edge X.rank) (ne : j.src≠X.hub v ∨ j.dst≠X.hub v) :
    P.table (incEdge (old_le X.rank m) j)=P.old j := by
  unfold table
  rcases ne with hs|ht
  · have nf : ¬P.grid.fresh (incEdge (old_le X.rank m) j).src := by
      rw [P.gridFresh]; change ¬X.rank≤j.src.val; omega
    rw [P.grid.old_deleted _ (fun eq=>hs (inc_inj _ eq)) nf,pad_old]
  · have nf : ¬P.grid.fresh (incEdge (old_le X.rank m) j).dst := by
      rw [P.gridFresh]; change ¬X.rank≤j.dst.val; omega
    by_cases q : j.src=X.hub v
    · rw [P.grid.old_outgoing _ (congrArg (Rectangle.inc (old_le X.rank m)) q)
        (fun eq=>ht (inc_inj _ eq)) nf,pad_old]
    · have ns : ¬P.grid.fresh (incEdge (old_le X.rank m) j).src := by
        rw [P.gridFresh]; change ¬X.rank≤j.src.val; omega
      rw [P.grid.old_deleted _ (fun eq=>q (inc_inj _ eq)) ns,pad_old]

theorem loop_formula (k : Nat) :
    P.table (incEdge (old_le X.rank m) ⟨X.hub v,X.hub v,k⟩)=P.old ⟨X.hub v,X.hub v,k⟩-
      products (exitTable (X.hub v) E D) (entrances (m:=m) (X.hub v) E)
       (incEdge (old_le X.rank m) ⟨X.hub v,X.hub v,k⟩) := by
  unfold table
  rw [P.grid.loop_count _ rfl rfl,pad_old,Grid.usedLoops,P.gridEntry,P.gridExit]

theorem fresh_source (j : Edge (rank X.rank m)) (g : X.rank≤j.src.val) :
    P.table j=exitTable (X.hub v) E D j := by
  unfold table
  rw [P.grid.table_at_fresh_source _ ((P.gridFresh _).mpr g),P.gridExit]

theorem fresh_target (j : Edge (rank X.rank m)) (g : X.rank≤j.dst.val) :
    P.table j=(if j.src=srcHub (X.hub v) ∧ X.rank≤j.dst.val ∧ j.extra=E then 1 else 0) := by
  unfold table
  rw [P.grid.table_incoming _ ((P.gridFresh _).mpr g),Grid.incoming,P.gridEntry,incoming_exact]

theorem early_products_zero (k : Nat) (small : k<2*E+1) :
    products (exitTable (X.hub v) E D) (entrances (m:=m) (X.hub v) E)
       (incEdge (old_le X.rank m) ⟨X.hub v,X.hub v,k⟩)=0 := by
  generalize eq : entrances (m:=m) (X.hub v) E=L
  have data (i : Edge (rank X.rank m)) (hi : i∈L) :
      i.src=srcHub (X.hub v) ∧ i.extra=E := by
    have q := (entrance_mem_iff (X.hub v) E i).mp (eq ▸ hi)
    exact ⟨q.1,q.2.2⟩
  clear eq
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [products,ih (fun i hi=>data i (by simp [hi]))]
    unfold produce
    split
    · next q =>
      have he := (data i (by simp)).2
      unfold exitTable
      have nz : ¬(X.rank≤i.dst.val ∧ (incEdge (old_le X.rank m) ⟨X.hub v,X.hub v,k⟩).dst=srcHub (X.hub v) ∧
        k-i.extra-1=E+D (copyOf (X.hub v) i.dst)) := by
        intro z
        have z' := z.2.2
        have q' : i.extra<k := q.2
        omega
      change (if X.rank≤i.dst.val ∧ (incEdge (old_le X.rank m) ⟨X.hub v,X.hub v,k⟩).dst=srcHub (X.hub v) ∧
        k-i.extra-1=E+D (copyOf (X.hub v) i.dst) then (1:Int) else 0)+0=0
      rw [if_neg nz]
      rfl
    · rfl

theorem menu_retained (k : Nat) (small : k<2*E+1) :
    X.table ⟨X.hub v,X.hub v,k⟩≤P.table (incEdge (old_le X.rank m) ⟨X.hub v,X.hub v,k⟩) := by
  rw [P.loop_formula,early_products_zero (X:=X) (D:=D) (m:=m) (E:=E) (v:=v) k small,Int.sub_zero]
  exact P.oldMenu k

/-- All fresh sterile copies and every real old marked coordinate now
supply exactly the common physical ingress and prescribed seed exit. -/
theorem connector_exact (j : Fin (rank X.rank m)) (ne : j≠srcHub (X.hub v)) :
    P.table ⟨srcHub (X.hub v),j,E⟩=1 ∧
      P.table ⟨j,srcHub (X.hub v),E+weights (m:=m) (X.hub v) D j⟩=1 := by
  by_cases q : j.val<X.rank
  · let z : Fin X.rank := ⟨j.val,q⟩
    have eq : Rectangle.inc (old_le X.rank m) z=j := rfl
    have zne : z≠X.hub v := fun h=>ne (eq.symm.trans (congrArg (Rectangle.inc (old_le X.rank m)) h))
    have wz : weights (m:=m) (X.hub v) D j=D z := by rw [←eq]; exact congrArg D (old_copy _ _)
    rw [wz,←eq]
    change P.table (incEdge (old_le X.rank m) ⟨X.hub v,z,E⟩)=1 ∧
      P.table (incEdge (old_le X.rank m) ⟨z,X.hub v,E+D z⟩)=1
    rw [P.old_nonloop _ (.inr zne),P.old_nonloop _ (.inl zne)]
    exact ⟨P.oldEntrance z zne,P.oldExit z zne⟩
  · have z : X.rank≤j.val := by omega
    rw [P.fresh_target _ z,P.fresh_source _ z]
    constructor
    · rw [if_pos ⟨rfl,z,rfl⟩]
    · unfold exitTable
      rw [if_pos ⟨z,rfl,rfl⟩]

end Prepared

/-- Given the initial rich extraction, pay a fixed number of full
identity blocks before capping, and install those exact copies
afterwards. A single ordinary weight-zero nonhub vertex pays the
extra hub-coordinate copies. -/
theorem prepare (g : RichExtract.Mark X v D h n E t (2*m))
    (clr : Cleared v X h) (a : Fin X.rank) (ane : a≠X.hub v)
    (aw : a.val<c)
    (I O : Fin X.rank→Nat) (HI HO : Nat)
    (bi : ∀j,I j≤HI) (bo : ∀j,O j≤HO)
    (li : ∀j,E<I j) (lo : ∀j,E+D j<O j)
    (nN : N≤n) (iN : ∀j,N≤I j) (oN : ∀j,N≤O j) :
    Nonempty (Prepared X v D E m N) := by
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
  obtain ⟨B,pass,fin,good,bIn,bOut,deleted,protect,one⟩ :=
    capped_two_border mark I O HI HO bi bo li lo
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
  exact ⟨⟨B,good,fin,⟨f',fk'⟩,capped_actual_jet g.toMark I O nN iN oN bIn bOut internal,
    fun j ne=>(one j ne).1,fun j ne=>(one j ne).2,internal,menu,
    G,ge,gx,gfresh,gg,gf,⟨f'.comp q,fk'.comp qk⟩⟩⟩

#print axioms Prepared.connector_exact
#print axioms Prepared.menu_retained
#print axioms prepare
end SFTDimension.PrepaidPorts.Board
