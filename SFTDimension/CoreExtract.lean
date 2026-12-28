import SFTDimension.CoreSchedule
import SFTDimension.IsolateLoop
import SFTDimension.IsolatedInventory
import SFTDimension.ReturnPathMass

/-! A fixed ordinary core, growing only by extracted short cycle
vertices. Precision n is independent of the extraction cutoff h. -/
namespace SFTDimension.CoreExtract
open Rectangle CoreSchedule IsolateShort
variable {c h n E t : Nat} {o : Fin c} {X : State c}

structure Mark (X : State c) (o : Fin c) (D : Fin X.rank → Nat)
    (h n E t : Nat) : Prop where
  ordinary : ∀ v, v.val<c → D v=0
  marked : ∀ v, c≤v.val → 0<D v ∧ D v≤h
  sparse : IsolateLoop.Sparse (X.hub o) (fun v => c≤v.val) n X.table
  loops : ∀ j : Edge X.rank, c≤j.src.val → j.src=j.dst → j.extra<n →
    X.table j=if j.extra+1=D j.src then 1 else 0
  connectors : ∀ v, v≠X.hub o → ∀ k≤t,
    0<X.table ⟨X.hub o,v,E+k⟩ ∧
    0<X.table ⟨v,X.hub o,E+k+D v⟩

def Invariant (X : State c) (o : Fin c) (h n E t : Nat) : Prop :=
  ∃ D, Mark X o D h n E t

theorem initial {A : Counts c} (good : Good A) (finite : FiniteTable A)
    (conn : ∀ v : Fin c, v≠o → ∀ k≤t, 0<A ⟨o,v,E+k⟩ ∧ 0<A ⟨v,o,E+k⟩) :
    Invariant ⟨c,Nat.le_refl _,A,good,finite⟩ o h n E t := by
  refine ⟨fun _ => 0,?_⟩
  constructor
  · intro _ _; rfl
  · intro v hv; have q : v.val<c := v.isLt; omega
  · intro j _ _ _ _ bad
    have a : j.src.val<c := j.src.isLt
    have b : j.dst.val<c := j.dst.isLt
    omega
  · intro j bad _ _
    have a : j.src.val<c := j.src.isLt
    omega
  · intro v hv k hk
    exact conn v hv k hk

theorem nonloop (g : Invariant X o h n E t) (i : Edge c)
    (hi : Internal o i) (ne : i.src≠i.dst) (pos : 0<X.coreCounts i) :
    ∃ Y, Reach o X Y ∧ Invariant Y o h n E t ∧
      Y.coreCounts i=X.coreCounts i-1 ∧
      ∀ j, Internal o j → j≠i → j.extra≤i.extra → Y.coreCounts j=X.coreCounts j := by
  obtain ⟨D,g⟩ := g
  let z := RankTiling.incEdge X.core i
  have zs : z.src.val<c := i.src.isLt
  have zd : z.dst.val<c := i.dst.isLt
  have zh : z.src≠X.hub o := fun e => hi.1 (RankTiling.inc_inj X.core e)
  have zh' : z.dst≠X.hub o := fun e => hi.2 (RankTiling.inc_inj X.core e)
  have zn : z.src≠z.dst := fun e => ne (RankTiling.inc_inj X.core e)
  have ok : Good (next X.table z) := lower (P:=fun _ => 0) X.good X.good z pos
  let Y : State c := ⟨X.rank,X.core,next X.table z,ok,finite_next X.finite z⟩
  let x : Letter X.table := ⟨z,0,pos⟩
  let recode : RankTiling.Iso (lab X.table) (lab Y.table) :=
    .ofSame (Merge.elementary X.good x zn)
  refine ⟨Y,⟨recode,fun V p k => HubVisits.elementary X.good x zn zh' V p k⟩,⟨D,?_⟩,self _ _,?_⟩
  · refine ⟨g.ordinary,g.marked,?_,?_,?_⟩
    · intro j lt hs ht he hm
      change j.src≠X.hub o at hs
      change j.dst≠X.hub o at ht
      have old := g.sparse j lt hs ht he hm
      change next X.table z j=0
      by_cases js : z.src=j.src
      · have mark : c≤j.dst.val := hm.resolve_left (by rw [←js]; omega)
        have ne : z≠j := fun e => by rw [←e] at mark; omega
        unfold next change produce
        rw [old,if_neg ne,Int.sub_zero]
        split
        next a =>
          have hn : z.dst≠j.dst := fun e => by rw [←e] at mark; omega
          have e := g.sparse ⟨z.dst,j.dst,j.extra-z.extra-1⟩ (by simp; omega)
            zh' ht hn (.inr mark)
          change X.table ⟨z.dst,j.dst,j.extra-z.extra-1⟩=0 at e
          omega
        next => omega
      · rw [next,untouched _ _ _ js,old,Int.add_zero]
    · intro j hj eq lt
      change next X.table z j=_
      rw [next,untouched _ _ _ (fun e => by rw [←e] at hj; omega),Int.add_zero]
      exact g.loops j hj eq lt
    · intro v nv k hk
      change v≠X.hub o at nv
      obtain ⟨a,b⟩ := g.connectors v nv k hk
      change 0<next X.table z _ ∧ 0<next X.table z _
      have u (j : Edge X.rank) (ne : z≠j) : X.table j≤next X.table z j := by
        unfold next change produce
        rw [if_neg ne,Int.sub_zero]
        split
        · have := X.good ⟨z.dst,j.dst,j.extra-z.extra-1⟩; omega
        · omega
      exact ⟨Int.lt_of_lt_of_le a (u _ (fun e => zh (congrArg Edge.src e))),
        Int.lt_of_lt_of_le b (u _ (fun e => zh' (congrArg Edge.dst e)))⟩
  · intro j _ jn le
    exact fixed _ z _ (fun eq => jn (Edge.ext (RankTiling.inc_inj X.core (congrArg Edge.src eq).symm)
      (RankTiling.inc_inj X.core (congrArg Edge.dst eq).symm) (congrArg Edge.extra eq).symm)) le

theorem loop (hn : h≤n) (g : Invariant X o h n E t) (i : Edge c)
    (hi : Internal o i) (small : i.extra<h) (eq : i.src=i.dst)
    (clear : Cleared o X i.extra) (pos : 0<X.coreCounts i) :
    ∃ Y, Reach o X Y ∧ Invariant Y o h n E t ∧
      Y.coreCounts i=X.coreCounts i-1 ∧
      ∀ j, Internal o j → j≠i → j.extra≤i.extra → Y.coreCounts j=X.coreCounts j := by
  obtain ⟨D,g⟩ := g
  let r := X.rank+1
  let le : X.rank≤r := by omega
  let cl : c≤r := Nat.le_trans X.core le
  let A := RankTiling.pad X.table r
  let w : Fin r := ⟨X.rank,by omega⟩
  let u := Rectangle.inc cl i.src
  let hub := Rectangle.inc cl o
  let old (v : Fin r) : Prop := c≤v.val ∧ v.val<X.rank
  let P : Counts r := fun j => if j.src=hub ∨ j.dst=hub then A j else 0
  have wu : u≠w := fun z => by have k := congrArg Fin.val z; change i.src.val=X.rank at k; have := i.src.isLt; have := X.core; omega
  have wh : w≠hub := fun z => by have k := congrArg Fin.val z; change X.rank=o.val at k; have := o.isLt; have := X.core; omega
  have uh : u≠hub := fun z => hi.1 (RankTiling.inc_inj cl z)
  have oldw : ¬old w := by simp [old,w]
  have oldu : ¬old u := by have v : u.val<c := i.src.isLt; simp [old,show ¬c≤u.val by omega]
  have gp : Good P := by intro j; unfold P; split; exact RankTiling.pad_good X.good j; omega
  have lo : ∀ j, P j≤A j := by intro j; unfold P; split; omega; exact RankTiling.pad_good X.good j
  have ae : A ⟨u,u,i.extra⟩=X.coreCounts i := by
    have e : (⟨u,u,i.extra⟩ : Edge r)=RankTiling.incEdge le (RankTiling.incEdge X.core i) :=
      Edge.ext rfl (by change u=Rectangle.inc cl i.dst; rw [←eq]) rfl
    rw [e]; unfold A; rw [RankTiling.pad_old]
    rfl
  let s : LoopOutsplit.Spec A := ⟨u,w,i.extra,wu,RankTiling.pad_fresh X.table w (by exact Nat.le_refl _),by rwa [ae]⟩
  have ord (v : Fin r) : IsolateLoop.Ordinary hub w old v ↔ v.val<c ∧ v≠hub := by
    have vb : v.val≤X.rank := by have := v.isLt; change v.val< X.rank+1 at this; omega
    constructor
    · rintro ⟨a,b,c'⟩
      have nv : v.val≠X.rank := fun z => b (Fin.ext z)
      refine ⟨?_,a⟩
      unfold old at c'
      omega
    · rintro ⟨a,b⟩
      exact ⟨b,fun e => by rw [e] at a; change X.rank<c at a; have := X.core; omega,
        fun z => by have := z.1; omega⟩
  have enlarge (v : Fin r) : old v ∨ v=w ↔ c≤v.val := by
    have vb : v.val≤X.rank := by have := v.isLt; change v.val<X.rank+1 at this; omega
    constructor
    · rintro (a|a)
      · exact a.1
      · rw [a]; exact X.core
    · intro a
      by_cases vb' : v.val<X.rank
      · exact .inl ⟨a,vb'⟩
      · exact .inr (Fin.ext (by change v.val=X.rank; omega))
  have short (j : Edge r) (ho : IsolateLoop.Ordinary hub w old j.src)
      (jd : j.dst=u) (lt : j.extra<i.extra) : A j=0 := by
    have a := (ord j.src).mp ho
    let j0 : Edge c := ⟨⟨j.src.val,a.1⟩,i.src,j.extra⟩
    have he : j=RankTiling.incEdge le (RankTiling.incEdge X.core j0) :=
      Edge.ext (Fin.ext rfl) jd rfl
    rw [he]; unfold A; rw [RankTiling.pad_old]
    exact clear j0 ⟨fun z => a.2 (Fin.ext (congrArg (fun x : Fin c => x.val) z)),hi.1⟩ lt
  have sparse : IsolateLoop.Sparse hub old n A := by
    intro j lt hs ht ne hm
    change RankTiling.pad X.table r j=0
    unfold RankTiling.pad
    split
    next q =>
      exact g.sparse ⟨⟨j.src.val,q.1⟩,⟨j.dst.val,q.2⟩,j.extra⟩ lt
        (fun z => hs (Fin.ext (congrArg (fun x : Fin X.rank => x.val) z)))
        (fun z => ht (Fin.ext (congrArg (fun x : Fin X.rank => x.val) z)))
        (fun z => ne (Fin.ext (congrArg (fun x : Fin X.rank => x.val) z))) (hm.imp And.left And.left)
    next => rfl
  have res : P s.chosen<A s.chosen := by
    have z := s.pos
    simpa [P,s,LoopOutsplit.Spec.chosen,uh] using z
  obtain ⟨B,move,fb,gb,⟨f,hf⟩,resB,spB,ordB,oldLoopB,newLoopB⟩ :=
    IsolateLoop.extract_from_split s gp lo (RankTiling.pad_finite X.finite)
      ((ord u).mpr ⟨i.src.isLt,uh⟩) wh oldw res short sparse (by change i.extra<n; omega)
  let Y : State c := ⟨r,cl,B,gb,fb⟩
  let Dnew (v : Fin r) := if q:v.val<X.rank then D ⟨v.val,q⟩ else i.extra+1
  refine ⟨Y,?_,⟨Dnew,?_⟩,?_,?_⟩
  · exact ⟨(RankTiling.padding le).comp (.ofSame f), (RankTiling.padding_keeps le (X.hub o)).comp hf⟩
  · constructor
    · intro v hv
      have q : v.val<X.rank := by have := X.core; omega
      simp [Dnew,q]; exact g.ordinary ⟨v.val,q⟩ hv
    · intro v hv
      unfold Dnew
      split
      next q => exact g.marked _ hv
      next => omega
    · intro j lt hs ht ne hm
      exact spB j lt hs ht ne (hm.imp ((enlarge _).mpr) ((enlarge _).mpr))
    · intro j hv de lt
      change B j=if j.extra+1=Dnew j.src then 1 else 0
      by_cases q : j.src.val<X.rank
      · have mark : old j.src := ⟨hv,q⟩
        let z : Edge X.rank := ⟨⟨j.src.val,q⟩,⟨j.dst.val,by rwa [←de]⟩,j.extra⟩
        have ze : z.src=z.dst := Fin.ext (congrArg (fun x : Fin r => x.val) de)
        have je : j=RankTiling.incEdge le z := Edge.ext (Fin.ext rfl) (Fin.ext rfl) rfl
        rw [oldLoopB j mark de]
        unfold A
        rw [je,RankTiling.pad_old,g.loops z hv ze lt]
        simp [Dnew,z,RankTiling.incEdge,Rectangle.inc,q]
      · have jw : j.src=w := ((enlarge j.src).mpr hv).resolve_left (fun a => q a.2)
        have jh : j.src≠hub := fun e => wh (jw.symm.trans e)
        rw [newLoopB j jh (fun e => jh (de.trans e)) (.inl jw) lt]
        simp only [Dnew,dif_neg q]
        have iff : j=IsolateLoop.loopEdge s.w s.k ↔ j.extra+1=i.extra+1 := by
          constructor
          · intro e; exact congrArg (fun z : Edge r => z.extra+1) e
          · intro e; exact Edge.ext jw (de.symm.trans jw) (by change j.extra=i.extra; omega)
        by_cases e : j.extra+1=i.extra+1
        · rw [if_pos (iff.mpr e),if_pos e]
        · rw [if_neg (fun z => e (iff.mp z)),if_neg e]
    · intro v hv k hk
      change v≠hub at hv
      change 0<B ⟨hub,v,E+k⟩ ∧ 0<B ⟨v,hub,E+k+Dnew v⟩
      have rv (j : Edge r) : P j≤B j := Int.le_trans (IsolateLoop.reserve_all (o:=hub) (u:=u) (w:=w) (l:=i.extra) gp j) (resB j)
      by_cases q : v.val<X.rank
      · let z : Fin X.rank := ⟨v.val,q⟩
        have zh : z≠X.hub o := fun e => hv (Fin.ext (congrArg (fun x : Fin X.rank => x.val) e))
        obtain ⟨a,b⟩ := g.connectors z zh k hk
        have e1 : RankTiling.incEdge le ⟨X.hub o,z,E+k⟩ = (⟨hub,v,E+k⟩ : Edge r) := rfl
        have e2 : RankTiling.incEdge le ⟨z,X.hub o,E+k+D z⟩ = (⟨v,hub,E+k+D z⟩ : Edge r) := rfl
        simp only [Dnew,dif_pos q]
        refine ⟨Int.lt_of_lt_of_le ?_ (rv _), Int.lt_of_lt_of_le ?_ (rv _)⟩
        · simp only [P,true_or,if_true]; unfold A; rwa [←e1,RankTiling.pad_old]
        · simp only [P,or_true,if_true]; unfold A; rwa [←e2,RankTiling.pad_old]
      · have vw : v=w := Fin.ext (by have b:=v.isLt; change v.val<X.rank+1 at b; change v.val=X.rank; omega)
        have hu0 : Rectangle.inc X.core i.src≠X.hub o := fun e => hi.1 (RankTiling.inc_inj X.core e)
        obtain ⟨a,b⟩ := g.connectors (Rectangle.inc X.core i.src) hu0 k hk
        rw [g.ordinary _ i.src.isLt,Nat.add_zero] at b
        have a' : 0<P ⟨hub,u,E+k⟩ := by
          simp only [P,true_or,if_true]; unfold A
          exact (RankTiling.pad_old X.table le ⟨X.hub o,Rectangle.inc X.core i.src,E+k⟩).symm ▸ a
        have b' : 0<P ⟨u,hub,E+k⟩ := by
          simp only [P,or_true,if_true]; unfold A
          exact (RankTiling.pad_old X.table le ⟨Rectangle.inc X.core i.src,X.hub o,E+k⟩).symm ▸ b
        simp only [Dnew,dif_neg q]
        rw [vw,show E+k+(i.extra+1)=i.extra+(E+k)+1 by omega]
        exact ⟨Int.lt_of_lt_of_le a' (Int.le_trans (IsolateLoop.reserve_entry (w:=w) (l:=i.extra) gp _) (resB _)),
          Int.lt_of_lt_of_le b' (Int.le_trans (IsolateLoop.reserve_exit (w:=w) (l:=i.extra) gp _) (resB _))⟩
  · change B (RankTiling.incEdge cl i)=X.coreCounts i-1
    have ze : RankTiling.incEdge cl i=s.chosen := Edge.ext rfl (by change Rectangle.inc cl i.dst=u; rw [←eq]) rfl
    rw [ze,ordB _ ((ord u).mpr ⟨i.src.isLt,uh⟩) ((ord u).mpr ⟨i.src.isLt,uh⟩) (Nat.le_refl _)]
    simpa [LoopOutsplit.Spec.chosen,s] using congrArg (fun z : Int => z-1) ae
  · intro j hj ne lt
    change B (RankTiling.incEdge cl j)=X.coreCounts j
    have hd : RankTiling.incEdge cl j≠s.chosen := fun e => ne (Edge.ext
      (RankTiling.inc_inj cl (congrArg Edge.src e))
      ((RankTiling.inc_inj cl (show Rectangle.inc cl j.dst=u from congrArg Edge.dst e)).trans eq)
      (congrArg (fun z : Edge r => z.extra) e))
    rw [ordB _ ((ord _).mpr ⟨j.src.isLt,fun z => hj.1 (RankTiling.inc_inj cl z)⟩)
      ((ord _).mpr ⟨j.dst.isLt,fun z => hj.2 (RankTiling.inc_inj cl z)⟩) lt,if_neg hd,Int.sub_zero]
    exact RankTiling.pad_old X.table le (RankTiling.incEdge X.core j)

/-- At the extraction cutoff, all short hub-avoiding paths consist of
isolated single loops. Sparsity at the independently chosen larger
precision is retained for every marked vertex. -/
theorem normal {D : Fin X.rank → Nat} (g : Mark X o D h n E t)
    (hn : h≤n) (clear : Cleared o X h) : IsolatedInventory.Normal X.table (X.hub o) D h := by
  constructor
  · exact g.ordinary _ o.isLt
  · intro v
    by_cases q : v.val<c
    · rw [g.ordinary _ q]; omega
    · exact (g.marked _ (by omega)).2
  · intro v pv
    have vc : c≤v.val := by
      by_cases q : v.val<c
      · rw [g.ordinary _ q] at pv; omega
      · omega
    have vD := g.marked v vc
    have le : D v-1<n := by omega
    change X.table ⟨v,v,D v-1⟩=1
    rw [g.loops _ vc rfl le,if_pos (by change D v-1+1=D v; omega)]
  · intro j pos hs hd len
    have lt : j.extra<h := by change (j.extra : Int)+1≤(h : Int) at len; omega
    by_cases qs : j.src.val<c
    · by_cases qd : j.dst.val<c
      · let i : Edge c := ⟨⟨j.src.val,qs⟩,⟨j.dst.val,qd⟩,j.extra⟩
        have e : j=RankTiling.incEdge X.core i := Edge.ext (Fin.ext rfl) (Fin.ext rfl) rfl
        have z := clear i ⟨fun z => hs (Fin.ext (congrArg (fun x : Fin c => x.val) z)),
          fun z => hd (Fin.ext (congrArg (fun x : Fin c => x.val) z))⟩ lt
        change X.table (RankTiling.incEdge X.core i)=0 at z
        rw [←e] at z
        omega
      · have z := g.sparse j (by omega) hs hd (fun e => qd (e ▸ qs)) (.inr (by omega))
        omega
    · have eq : j.src=j.dst := by
        by_cases ne : j.src=j.dst
        · exact ne
        · have z := g.sparse j (by omega) hs hd ne (.inl (by omega))
          omega
      refine ⟨eq,?_⟩
      rw [g.loops j (by omega) eq (by omega)] at pos
      change (j.extra : Int)+1=(D j.src : Int)
      split at pos <;> omega

theorem single (hn : h≤n) : SingleEdge o (fun X => Invariant X o h n E t) h := by
  intro X i g hi lt cl pos
  by_cases eq : i.src=i.dst
  · exact loop hn g i hi lt eq cl pos
  · exact nonloop g i hi eq pos

/-- Complete fixed-core preparation, without a rank bound or a
hypothesis of a positive integral comparison between two matrices. -/
theorem prepare (hn : h≤n) (g : Invariant X o h n E t) :
    ∃ Y, Reach o X Y ∧ Cleared o Y h ∧ ∃ D,
      Mark Y o D h n E t ∧ IsolatedInventory.Normal Y.table (Y.hub o) D h := by
  obtain ⟨Y,r,⟨D,m⟩,cl⟩ := CoreSchedule.prepare (single (o:=o) (E:=E) (t:=t) hn) g h (Nat.le_refl _)
  exact ⟨Y,r,cl,D,m,normal m hn cl⟩


/-- The rank of the prepared table depends only on the ordinary core
and the extracted orbit inventory, not on the final sparsity precision. -/
theorem precision_rank {Y Z : State c} {D : Fin Y.rank → Nat} {J : Fin Z.rank → Nat}
    {n' E' t' : Nat}
    (a : Reach o X Y) (b : Reach o X Z)
    (g : Mark Y o D h n E t) (hn : h≤n) (cy : Cleared o Y h)
    (g' : Mark Z o J h n' E' t') (hn' : h≤n') (cz : Cleared o Z h) : Y.rank=Z.rank := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨k,hk⟩ := b
  apply IsolatedInventory.rank_eq (normal g hn cy) (normal g' hn' cz)
      (f.flip.comp k) ((IsolatedInventory.RankTiling_inv_keeps hf).comp hk) c Y.core Z.core
  · intro v
    constructor
    · intro p; by_cases q : v.val<c
      · rw [g.ordinary _ q] at p; omega
      · omega
    · intro q; exact (g.marked _ q).1
  · intro v
    constructor
    · intro p; by_cases q : v.val<c
      · rw [g'.ordinary _ q] at p; omega
      · omega
    · intro q; exact (g'.marked _ q).1


def Mark.reserved {D : Fin X.rank → Nat} (g : Mark X o D h n E t) :
    ReturnPathMass.Connectors X.table (X.hub o) where
  start v := ⟨⟨X.hub o,v.val,E⟩,0,by simpa using (g.connectors v.val v.property 0 (Nat.zero_le _)).1⟩
  stop v := ⟨⟨v.val,X.hub o,E+D v.val⟩,0,by simpa using (g.connectors v.val v.property 0 (Nat.zero_le _)).2⟩
  start_at _ := ⟨rfl,rfl⟩
  stop_at _ := ⟨rfl,rfl⟩

theorem Mark.reserved_bound {D : Fin X.rank → Nat} (g : Mark X o D h n E t)
    (p : ReturnPathMass.Path X.table (X.hub o)) :
    ReturnPathMass.connectorLen g.reserved p≤2*(E+1)+h := by
  have b : D p.dst.val≤h := by
    by_cases q : p.dst.val.val<c
    · rw [g.ordinary _ q]; omega
    · exact (g.marked _ (by omega)).2
  change E+1+(E+D p.dst.val+1)≤2*(E+1)+h
  omega


section Mass
open Lean.Grind Semiring Std SeriesInverse IntegralRounding AddCommMonoid AddCommGroup
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- At fixed extraction cutoff h, the bound is independent of the
separate sparsity precision n, and holds for ALL internal paths,
including those with endpoints outside the original core. -/
theorem Mark.mass_bound {D : Fin X.rank → Nat} (g : Mark X o D h n E t)
    (s u : K) (hs : 0≤s) (hs1 : s≤1) (hu : 0≤u) (hu1 : u≤1)
    (L : Nat) (P : List (ReturnPathMass.Path X.table (X.hub o)))
    (R : List (List (Letter X.table))) (nd : P.Nodup)
    (late : ∀ p∈P, L≤ReturnPathMass.length p.word)
    (included : ∀ p∈P, ReturnPathMass.wrap g.reserved p∈R) :
    s^(2*(E+1)+h) * (P.map fun p => (s*u)^ReturnPathMass.length p.word).sum ≤
      u^L * (R.map fun w => s^ReturnPathMass.length w).sum :=
  ReturnPathMass.uniform_tail g.reserved s u hs hs1 hu hu1 (2*(E+1)+h) L P R nd
    (fun p _ => g.reserved_bound p) late included

end Mass
end SFTDimension.CoreExtract
