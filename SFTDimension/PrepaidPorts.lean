import SFTDimension.RichExtract
import SFTDimension.RichHubPadding
import SFTDimension.DistributedWeightedReserve
import SFTDimension.CommonWeightedReference

/-! Payment of rank-growing ports is separated from their physical
insertion. Spend abundant unit entrances in the original marked board,
then perform both capped sweeps, keeping the generated hub loops. Only
then split the paid loops into fresh ports. Every fresh entrance has
the SAME tag E as the retained old entrances, and each seed exit uses
E plus the copied weight. The sterile ports do not have principal
loops and are not incorrectly classified as extracted marks. -/
namespace SFTDimension.PrepaidPorts
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply
open MarkedBorder
variable {c h n E t m : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}

/-- Spending a fixed number of copies of the E entrance leaves at
least one unit connector at E and every other protected tag. It has
no effect at all on nonhub rows and cannot consume an old hub loop. -/
theorem spend_mark (g : RichExtract.Mark X v D h n E t m) (clr : Cleared v X h)
    (L : List (Edge X.rank))
    (into : ∀ i∈L, i.src=X.hub v ∧ i.dst≠X.hub v ∧ i.extra=E)
    (cost : ∀ j,multiplicity L j≤(m:Int)) :
    ∃ (sg : Good (Spend.table X.table L)) (sf : FiniteTable (Spend.table X.table L)),
      let Y : State c := ⟨X.rank,X.core,Spend.table X.table L,sg,sf⟩
      Reach v X Y ∧ Cleared v Y h ∧ CoreExtract.Mark Y v D h n E t ∧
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
      change 0<Y.table ⟨X.hub v,j,E+k⟩ ∧ 0<Y.table ⟨j,X.hub v,E+k+D j⟩
      rw [fixed ⟨j,X.hub v,E+k+D j⟩ hj]
      change 1≤Y.table ⟨X.hub v,j,E+k⟩ at b
      omega
  · intro j s d
    change X.table j+products X.table L j=Spend.table X.table L j
    rw [Spend.exact_count,multiplicity_zero (fun q=>(into j q).2.1 d),Int.sub_zero]

/-- Every loop budget calculated at the spend stage survives arbitrary
later operations that increase hub loops. In particular both capped
sweeps and finite hub menu materialization have this monotonicity. -/
theorem split_paid {d e : Nat} {A B : Counts d} {o : Fin d}
    {h : d≤e} {payer : Edge e→Fin d} {L : List (Edge e)} {R : Counts e}
    (b : Good B) (bf : FiniteTable B)
    (into : ∀ i∈L,i.src=Rectangle.inc h o ∧ d≤i.dst.val)
    (rg : Good R) (rf : FiniteTable R)
    (rs : ∀ j : Edge e, ¬(d≤j.src.val ∧ j.dst=Rectangle.inc h o) → R j=0)
    (exitCap : ∀ i∈L, ∀ k, R ⟨i.dst,Rectangle.inc h o,k⟩≤A ⟨payer i,o,k⟩)
    (loops : ∀ k,products A (DistributedReserve.payList (o:=o) payer L) ⟨o,o,k⟩≤B ⟨o,o,k⟩) :
    ∃ (G : Grid (pad B e) (Rectangle.inc h o)),
      G.entrances=L ∧ G.exits=R ∧ (∀ j,G.fresh j↔d≤j.val) ∧
      Good G.table ∧ FiniteTable G.table ∧
      (∃ (g : RankTiling.Iso (lab B) (lab G.table)), RankTiling.Keeps o (Rectangle.inc h o) g) ∧
      (∀ j : Edge d,j.src≠o ∨ j.dst≠o→G.table (incEdge h j)=B j) ∧
      (∀ k,G.table (incEdge h ⟨o,o,k⟩)=B ⟨o,o,k⟩-products R L (incEdge h ⟨o,o,k⟩)) ∧
      (∀ j : Edge e,d≤j.src.val→G.table j=R j) ∧
      (∀ j : Edge e,d≤j.dst.val→G.table j=multiplicity L j) := by
  let w := Rectangle.inc h o
  have pv : ¬d≤w.val := by simp [w,Rectangle.inc]
  have prodSupport (j : Edge e) (ne : ¬(j.src=w ∧ j.dst=w)) : products R L j=0 := by
    generalize hg : L=K
    have each (i : Edge e) (hi : i∈K) : i.src=w := (into i (hg ▸ hi)).1
    clear hg
    induction K with
    | nil => rfl
    | cons i l ih =>
      rw [products,ih (fun i hi => each i (by simp [hi]))]
      unfold produce
      split
      next he =>
        have nw : j.dst≠w := fun eq=>ne ⟨he.1.symm.trans (each i (by simp)),eq⟩
        rw [rs ⟨i.dst,j.dst,j.extra-i.extra-1⟩ (fun b=>nw b.2),Int.add_zero]
      next => rfl
  have budget (j : Edge e) : products R L j≤pad B e j := by
    by_cases hj : j.src=w ∧ j.dst=w
    · have eq : j=incEdge h ⟨o,o,j.extra⟩ := Edge.ext hj.1 hj.2 rfl
      rw [eq,pad_old]
      exact Int.le_trans
        (DistributedReserve.products_le (h:=h) (payer:=payer) (o:=o) (A:=A) R (fun i hi=>(into i hi).1) exitCap j.extra)
        (loops j.extra)
    · rw [prodSupport j hj]
      exact pad_good b j
  let G : Grid (pad B e) w := ⟨fun z=>d≤z.val,pv,
    fun j z=>by rcases z with s|t; exact pad_fresh B j.src s j (.inl rfl); exact pad_fresh B j.dst t j (.inr rfl),
    L,into,R,rg,rf,rs,budget⟩
  obtain ⟨q,_,qk⟩ := G.realizes (pad_good b) (pad_finite bf)
  let q' : RankTiling.Iso (lab (pad B e)) (lab G.table) := .ofSame q.flip
  have kq : RankTiling.Keeps w w q' := HubVisits.Keeps.flip qk
  refine ⟨G,rfl,rfl,fun _=>Iff.rfl,G.table_good,G.table_finite (pad_finite bf),
    ⟨(padding h).comp q',(padding_keeps h o).comp kq⟩,?_,?_,G.table_at_fresh_source,G.table_incoming⟩
  · intro j ne
    rcases ne with hs|ht
    · have ns : (incEdge h j).src≠w := fun eq=>hs (inc_inj h eq)
      have old : ¬G.fresh (incEdge h j).src := by change ¬d≤j.src.val; omega
      rw [G.old_deleted _ ns old,pad_old]
    · have nt : (incEdge h j).dst≠w := fun eq=>ht (inc_inj h eq)
      have old : ¬G.fresh (incEdge h j).dst := by change ¬d≤j.dst.val; omega
      by_cases sh : j.src=o
      · rw [G.old_outgoing _ (congrArg (Rectangle.inc h) sh) nt old,pad_old]
      · have ns : (incEdge h j).src≠w := fun eq=>sh (inc_inj h eq)
        have old' : ¬G.fresh (incEdge h j).src := by change ¬d≤j.src.val; omega
        rw [G.old_deleted _ ns old',pad_old]
  · intro k
    rw [G.loop_count _ rfl rfl,pad_old]
    rfl

#print axioms spend_mark
#print axioms split_paid
end SFTDimension.PrepaidPorts
