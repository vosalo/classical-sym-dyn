import SFTDimension.RestrictedDrain
import SFTDimension.LoopOutsplit

/-! Local extraction at fixed rank after a supplied single loop outsplit.
The independent precision n is used before the gateway is expanded.
-/
namespace SFTDimension.IsolateLoop
open Rectangle IsolateShort RestrictedDrain
variable {d : Nat} {A P : Counts d} {o u w : Fin d}
  {old : Fin d → Prop} {l n : Nat}

def Ordinary (o w : Fin d) (old : Fin d → Prop) (v : Fin d) : Prop :=
  v≠o ∧ v≠w ∧ ¬old v

/-- All short nonloop internal interactions at previously extracted
vertices vanish. The hub connectors and self-loops are not included. -/
def Sparse (o : Fin d) (old : Fin d → Prop) (n : Nat) (A : Counts d) : Prop :=
  ∀ j : Edge d, j.extra<n → j.src≠o → j.dst≠o → j.src≠j.dst →
    (old j.src ∨ old j.dst) → A j=0

def loopEdge (w : Fin d) (l : Nat) : Edge d := ⟨w,w,l⟩
def gateEdge (u w : Fin d) (l : Nat) : Edge d := ⟨w,u,l⟩

/-- All protected outgoing hub connectors of u are inherited by w
with duration increased by l+1, including tagged multiplicities. -/
def exitReserve (P : Counts d) (o u w : Fin d) (l : Nat) : Counts d := fun j =>
  P j + if j.src=w ∧ j.dst=o ∧ l<j.extra
    then P ⟨u,o,j.extra-l-1⟩ else 0

structure Input (A P : Counts d) (o u w : Fin d) (old : Fin d → Prop) (l n : Nat) : Prop where
  good : Good P
  lower : ∀ j, P j≤A j
  finite : FiniteTable A
  uOrd : Ordinary o w old u
  whub : w≠o
  wnew : ¬old w
  row : ∀ j : Edge d, j.src=w →
    A j = if j=loopEdge w l ∨ j=gateEdge u w l then 1 else 0
  short_in : ∀ j : Edge d, Ordinary o w old j.src → j.dst=w → j.extra<l → A j=0
  sparse : Sparse o old n A
  reserve_in : ∀ j : Edge d, Ordinary o w old j.src → j.dst=w → P j=0
  reserve_out : ∀ j : Edge d, j.src=w → Ordinary o w old j.dst → P j=0

def InSelect (o w : Fin d) (old : Fin d → Prop) (l n : Nat) (e : Edge d) : Prop :=
  Ordinary o w old e.src ∧ e.dst=w ∧ l≤e.extra ∧ e.extra<n

/-- First clear all ordinary inbound arrows through the independent
precision n. Row w and all low ordinary edges remain unchanged. -/
theorem clear_in (h : Input A P o u w old l n) :
    ∃ B, Route (InSelect o w old l n) A B ∧ (∀ j, P j≤B j) ∧
      (∀ j : Edge d, j.src=w → B j=A j) ∧
      (∀ j : Edge d, Ordinary o w old j.src → Ordinary o w old j.dst →
        j.extra≤l → B j=A j) ∧
      Sparse o old n B ∧
      (∀ j : Edge d, old j.src → B j=A j) ∧
      (∀ j : Edge d, j.src≠o → j.src≠w → j.dst=w → j.extra<n → B j=0) := by
  let sel := InSelect o w old l n
  have hs : ∀ i, sel i → i.src≠w := fun i a => a.1.2.1
  have ht : ∀ i, sel i → i.dst=w := fun i a => a.2.1
  obtain ⟨B,r,lo,eq⟩ := prepare_upto (ok:=sel) h.good h.lower n
    (fun i a ne => hs i a (ne.trans (ht i a)))
  have rows (j : Edge d) (z : j.src=w) : B j=A j :=
    r.stays_row j (fun i a e => hs i a (e.trans z))
  have oldRows (j : Edge d) (z : old j.src) : B j=A j :=
    r.stays_row j (fun i a e => a.1.2.2 (e.symm ▸ z))
  have sp : Sparse o old n B := by
    intro j lt ho hd ne hm
    rw [← h.sparse j lt ho hd ne hm]
    rcases hm with hm|hm
    · exact oldRows j hm
    · apply r.inbound_fixed w hs ht j (fun a => h.wnew (a.2.1 ▸ hm))
      intro k _
      rw [h.row _ rfl]
      have a : (⟨w,j.dst,k⟩ : Edge d) ≠ loopEdge w l := by
        intro e
        have z : j.dst=w := congrArg Edge.dst e
        exact h.wnew (z ▸ hm)
      have b : (⟨w,j.dst,k⟩ : Edge d) ≠ gateEdge u w l := by
        intro e
        have z : j.dst=u := congrArg Edge.dst e
        exact h.uOrd.2.2 (z ▸ hm)
      simp [a,b]
  refine ⟨B,r,lo,rows,?_,sp,oldRows,?_⟩
  · intro j _ jd lt
    apply r.unchanged j
    intro X i _ a _ _
    exact fixed X i j (fun e => jd.2.1 ((congrArg Edge.dst e).symm.trans (a.2.1))) (by have := a.2.2.1; omega)
  · intro j hsO hsW htW lt
    by_cases hm : old j.src
    · exact sp j lt hsO (htW ▸ h.whub) (fun ne => hsW (ne.trans htW)) (.inl hm)
    have ord : Ordinary o w old j.src := ⟨hsO,hsW,hm⟩
    by_cases small : j.extra<l
    · exact (r.stays_below j (fun i a => by have := a.2.2.1; omega)).trans (h.short_in j ord htW small)
    · exact (eq j lt ⟨ord,htW,by omega,lt⟩).trans (h.reserve_in j ord htW)

theorem reserve_good (hp : Good P) : Good (exitReserve P o u w l) := by
  intro j
  unfold exitReserve
  split
  · exact Int.add_nonneg (hp _) (hp _)
  · simpa using hp j

theorem reserve_lower (hp : Good P) : ∀ j, P j≤exitReserve P o u w l j := by
  intro j
  unfold exitReserve
  split
  · have := hp ⟨u,o,j.extra-l-1⟩; omega
  · omega

/-- After the incoming drain, expand the single temporary gateway.
No new self-loop of extra<n appears, because each short ordinary
arrow into w has already been drained. -/
theorem clear_gateway (h : Input A P o u w old l n) :
    ∃ B, Retiming.Passage o A B ∧ FiniteTable B ∧
      (∀ j, exitReserve P o u w l j≤B j) ∧ Sparse o old n B ∧
      (∀ j : Edge d, Ordinary o w old j.src → Ordinary o w old j.dst →
        j.extra≤l → B j=A j) ∧
      (∀ j : Edge d, old j.src → B j=A j) ∧
      (∀ j : Edge d, j.src≠o → j.src≠w → j.dst=w → j.extra<n → B j=0) ∧
      (∀ j : Edge d, j.src=w → j.dst=w → j.extra<n →
        B j=if j.extra=l then 1 else 0) := by
  obtain ⟨C,p,lo,row,ord,sparse,oldRows,inZero⟩ := clear_in h
  let g := gateEdge u w l
  let B := next C g
  let P' := exitReserve P o u w l
  have gne : g.src≠g.dst := Ne.symm h.uOrd.2.1
  have gpos : C g=1 := by rw [row _ rfl,h.row _ rfl]; simp [g]
  have res : P g<C g := by rw [h.reserve_out _ rfl h.uOrd,gpos]; omega
  have low : ∀ j, P j≤B j := lower lo p.good g res
  have low' (j : Edge d) : P' j≤B j := by
    unfold P' exitReserve
    split
    next ht =>
      have ne : g≠j := fun e => h.uOrd.1 ((congrArg Edge.dst e).trans ht.2.1)
      have hr : produce C g j=C ⟨u,o,j.extra-l-1⟩ := by
        unfold produce g gateEdge; simp [ht.1,ht.2.1,ht.2.2]
      change P j+P ⟨u,o,j.extra-l-1⟩≤C j+change C g j
      rw [change,if_neg ne,Int.sub_zero,hr]
      exact Int.add_le_add (lo _) (lo _)
    next ht => simpa using low j
  have rb : Route (fun i => i=g) C B :=
    .step g p.good rfl gne (by omega) (.done (fun j => Int.le_trans (h.good j) (low j)))
  have fp := p.finite h.finite
  have ppass := p.passage h.finite o (fun i a => a.2.1 ▸ h.whub)
  have bpass := rb.passage fp o (fun i a => a ▸ h.uOrd.1)
  have fix (j : Edge d) (hj : j.src≠w) : B j=C j := by
    change C j+change C g j=C j
    rw [untouched _ _ _ (Ne.symm hj),Int.add_zero]
  have sp : Sparse o old n B := by
    intro j lt hs ht ne hm
    by_cases hw : j.src=w
    · have olddst : old j.dst := hm.resolve_left (fun hm => h.wnew (hw ▸ hm))
      have neq : g≠j := by
        intro e
        have z : u=j.dst := congrArg Edge.dst e
        exact h.uOrd.2.2 (z.symm ▸ olddst)
      change C j+change C g j=0
      rw [sparse j lt hs ht ne hm,change,if_neg neq,Int.sub_zero,Int.zero_add]
      unfold produce
      split
      next z =>
        change C ⟨u,j.dst,j.extra-l-1⟩=0
        exact sparse ⟨u,j.dst,j.extra-l-1⟩ (by simp; omega) h.uOrd.1 ht
          (fun e => h.uOrd.2.2 ((show u=j.dst from e).symm ▸ olddst)) (.inr olddst)
      next => rfl
    · exact (fix j hw).trans (sparse j lt hs ht ne hm)
  refine ⟨B,ppass.trans bpass,rb.finite fp,low',sp,?_,?_,?_,?_⟩
  · intro j hs hd lt; exact (fix j hs.2.1).trans (ord j hs hd lt)
  · intro j hs; exact (fix j (fun e => h.wnew (e ▸ hs))).trans (oldRows j hs)
  · intro j hs hw hd lt; exact (fix j hw).trans (inZero j hs hw hd lt)
  · intro j hs hd lt
    have ne : g≠j := fun e => h.uOrd.2.1 ((congrArg Edge.dst e).trans hd)
    change C j+change C g j=_
    rw [change,if_neg ne,Int.sub_zero,row j hs,h.row j hs]
    have jl : j=loopEdge w l ↔ j.extra=l := by
      exact ⟨fun e => congrArg Edge.extra e,fun z => Edge.ext hs hd z⟩
    have nj : j≠gateEdge u w l := Ne.symm ne
    simp only [nj,or_false,jl]
    have zero : produce C g j=0 := by
      unfold produce
      split
      next t =>
        change C ⟨u,j.dst,j.extra-l-1⟩=0
        exact inZero ⟨u,j.dst,j.extra-l-1⟩ h.uOrd.1 h.uOrd.2.1 hd (by simp; omega)
      next => rfl
    rw [zero,Int.add_zero]

/-- Finish by draining the reflected ordinary arrows from w through n.
The incoming sweep makes this safe at *every* low ordinary edge,
not merely those whose two-step generation has a simple path. -/
theorem extract (h : Input A P o u w old l n) (hn : l<n) :
    ∃ B, Retiming.Passage o A B ∧ FiniteTable B ∧
      (∀ j, exitReserve P o u w l j≤B j) ∧ Sparse o old n B ∧
      (∀ j : Edge d, Ordinary o w old j.src → Ordinary o w old j.dst →
        j.extra≤l → B j=A j) ∧
      (∀ j : Edge d, old j.src → j.src=j.dst → B j=A j) ∧
      (∀ j : Edge d, j.src≠o → j.dst≠o → (j.src=w ∨ j.dst=w) →
        j.extra<n → B j=if j=loopEdge w l then 1 else 0) := by
  obtain ⟨C,p,fc,lo,sp,ord,oldRows,inZero,loops⟩ := clear_gateway h
  let R := exitReserve P o u w l
  let sel := fun i : Edge d => Ordinary o w old i.src ∧ i.dst=w
  have hs : ∀ i, sel i → i.src≠w := fun i a => a.1.2.1
  have ht : ∀ i, sel i → i.dst=w := fun i a => a.2
  have gp : Good (transpose R) := fun j => reserve_good h.good j.rev
  have low : ∀ j, transpose R j≤transpose C j := fun j => lo j.rev
  obtain ⟨D,r,loD,eq⟩ := prepare_upto (ok:=sel) gp low n
      (fun i a ne => hs i a (ne.trans (ht i a)))
  let B := transpose D
  have q := r.passage (finite_transpose fc) o (fun i a => a.2 ▸ h.whub)
  have fB : FiniteTable B := finite_transpose (r.finite (finite_transpose fc))
  have keepCol (j : Edge d) (z : ¬Ordinary o w old j.dst) : B j=C j :=
    r.stays_row j.rev (fun i a e => z ((show i.src=j.dst from e) ▸ a.1))
  have keepUnder (j : Edge d) (z : j.src≠o) (v : j.src≠w)
      (lt : j.extra<n) : B j=C j :=
    r.inbound_fixed w hs ht j.rev (fun a => v a.2)
      (fun k hk => inZero ⟨j.src,w,k⟩ z v rfl (by change k<j.extra at hk; change k<n; omega))
  refine ⟨B,p.trans (q.backwards (B:=B) (finite_bounded fc)),fB,
    fun j => loD j.rev,?_,?_,?_,?_⟩
  · intro j lt ho hd ne hm
    rw [←sp j lt ho hd ne hm]
    rcases hm with hm|hm
    · exact keepUnder j ho (fun z => h.wnew (z ▸ hm)) lt
    · exact keepCol j (fun z => z.2.2 hm)
  · intro j a b lt
    exact (keepUnder j a.1 a.2.1 (by omega)).trans (ord j a b lt)
  · intro j hsrc eqjd
    exact (keepCol j (fun z => z.2.2 (eqjd ▸ hsrc))).trans (oldRows j hsrc)
  · intro j ho hd hw lt
    by_cases hz : j.src=w
    · by_cases hzd : j.dst=w
      · rw [keepCol j (fun a => a.2.1 hzd),loops j hz hzd lt]
        have e : j=loopEdge w l ↔ j.extra=l :=
          ⟨fun z => congrArg Edge.extra z,fun z => Edge.ext hz hzd z⟩
        simp [e]
      · have ne : j≠loopEdge w l := fun e => hzd (congrArg Edge.dst e)
        simp only [if_neg ne]
        by_cases mark : old j.dst
        · exact (keepCol j (fun a => a.2.2 mark)).trans
            (sp j lt ho hd (fun t => hzd (t.symm.trans hz)) (.inr mark))
        · have ordinary : Ordinary o w old j.dst := ⟨hd,hzd,mark⟩
          change D j.rev=0
          rw [eq j.rev lt ⟨ordinary,hz⟩]
          change R j=0
          simp [R,exitReserve,hd,h.reserve_out j hz ordinary]
    · have hzd := hw.resolve_left hz
      have ne : j≠loopEdge w l := fun e => hz (congrArg Edge.src e)
      simp only [if_neg ne]
      exact (keepCol j (fun a => a.2.1 hzd)).trans (inZero j ho hz hzd lt)


/-- The selected split transfers protected hub entrances to w and
reserves precisely its unit loop. Other old reserves are unchanged. -/
def splitReserve (P : Counts d) (o u w : Fin d) (l : Nat) : Counts d := fun j =>
  P j + if j.src=o ∧ j.dst=w then P ⟨o,u,j.extra⟩
    else if j=loopEdge w l then 1 else 0

/-- Sufficient local hypotheses on the actual pre-outsplit table.
No short ordinary edges is needed only for arrows into u. -/
theorem input_from_split (s : LoopOutsplit.Spec A)
    (good : Good P) (lower : ∀ j, P j≤A j) (finite : FiniteTable A)
    (hu : Ordinary o s.w old s.u) (hw : s.w≠o) (fresh : ¬old s.w)
    (res : P s.chosen < A s.chosen)
    (short : ∀ j : Edge d, Ordinary o s.w old j.src → j.dst=s.u → j.extra<s.k → A j=0)
    (sparse : Sparse o old n A) :
    Input s.table (splitReserve P o s.u s.w s.k) o s.u s.w old s.k n := by
  have pFresh (j : Edge d) (hj : j.src=s.w ∨ j.dst=s.w) : P j=0 := by
    have := lower j
    rw [s.fresh j hj] at this
    have := good j
    omega
  have loop : ∀ j : Edge d, j.src=s.w →
      s.table j=if j=loopEdge s.w s.k ∨ j=gateEdge s.u s.w s.k then 1 else 0 := by
    intro j js
    rw [s.table_out js]
    have a : j=loopEdge s.w s.k ↔ j.extra=s.k ∧ j.dst=s.w :=
      ⟨fun z => ⟨congrArg Edge.extra z,congrArg Edge.dst z⟩,fun z => Edge.ext js z.2 z.1⟩
    have b : j=gateEdge s.u s.w s.k ↔ j.extra=s.k ∧ j.dst=s.u :=
      ⟨fun z => ⟨congrArg Edge.extra z,congrArg Edge.dst z⟩,fun z => Edge.ext js z.2 z.1⟩
    simp only [a,b]
    by_cases h : j.extra=s.k <;> simp [h,or_comm]
  refine ⟨?_,?_,s.finite finite,hu,hw,fresh,loop,?_,?_,?_,?_⟩
  · intro j
    unfold splitReserve
    split
    · exact Int.add_nonneg (good _) (good _)
    · split <;> have := good j <;> omega
  · intro j
    unfold splitReserve
    by_cases js : j.src=s.w
    · rw [pFresh j (.inl js),loop j js,if_neg (fun h => hw (js.symm.trans h.1))]
      by_cases h : j=loopEdge s.w s.k <;> simp [h] <;> split <;> omega
    · by_cases jd : j.dst=s.w
      · rw [s.table_in js jd,pFresh j (.inr jd)]
        by_cases jo : j.src=o
        · have ne : (⟨j.src,s.u,j.extra⟩ : Edge d) ≠ s.chosen :=
            fun e => hu.1 ((congrArg Edge.src e).symm.trans jo)
          have ne' : (⟨o,s.u,j.extra⟩ : Edge d)≠s.chosen := by simpa [jo] using ne
          simp [jo,jd,ne']
          exact lower ⟨o,s.u,j.extra⟩
        · have jl : j≠loopEdge s.w s.k := fun e => js (congrArg Edge.src e)
          simp [jo,jl]
          by_cases h : (⟨j.src,s.u,j.extra⟩ : Edge d)=s.chosen
          · rw [h,if_pos rfl]
            have := s.pos
            change 0<A s.chosen at this
            omega
          · simpa [h] using Int.le_trans (good ⟨j.src,s.u,j.extra⟩) (lower ⟨j.src,s.u,j.extra⟩)
      · rw [s.table_old js jd]
        have jl : j≠loopEdge s.w s.k := fun e => js (congrArg Edge.src e)
        simp [jd,jl]
        split
        next h => subst j; omega
        next => simpa using lower j
  · intro j ho jd lt
    rw [s.table_in ho.2.1 jd]
    have ne : (⟨j.src,s.u,j.extra⟩ : Edge d)≠s.chosen :=
      fun z => Nat.ne_of_lt lt (congrArg Edge.extra z)
    rw [if_neg ne,Int.sub_zero]
    exact short _ ho rfl lt
  · intro j lt hs ht ne hm
    by_cases js : j.src=s.w
    · have mark : old j.dst := hm.resolve_left (fun hm => fresh (js ▸ hm))
      have a : j≠loopEdge s.w s.k := fun e => fresh ((show j.dst=s.w from congrArg Edge.dst e) ▸ mark)
      have b : j≠gateEdge s.u s.w s.k := fun e => hu.2.2 ((show j.dst=s.u from congrArg Edge.dst e) ▸ mark)
      simp [loop j js,a,b]
    · by_cases jd : j.dst=s.w
      · have mark : old j.src := hm.resolve_right (fun hm => fresh (jd ▸ hm))
        have a : j.src≠s.u := fun z => hu.2.2 (z ▸ mark)
        have b : (⟨j.src,s.u,j.extra⟩ : Edge d)≠s.chosen := fun z => a (congrArg Edge.src z)
        rw [s.table_in js jd,if_neg b,Int.sub_zero]
        exact sparse _ lt hs hu.1 a (.inl mark)
      · have h : j≠s.chosen := fun z => ne ((congrArg Edge.src z).trans (congrArg Edge.dst z).symm)
        rw [s.table_old js jd,if_neg h,Int.sub_zero]
        exact sparse j lt hs ht ne hm
  · intro j hj jd
    have h : j≠loopEdge s.w s.k := fun z => hj.2.1 (congrArg Edge.src z)
    simp [splitReserve,pFresh j (.inr jd),hj.1,h]
  · intro j js ho
    have h : j≠loopEdge s.w s.k := fun z => ho.2.1 (congrArg Edge.dst z)
    simp [splitReserve,pFresh j (.inl js),hw,js,h]


/-- The complete split-and-extract operation, at time one, retaining an
actual vertex-cut-preserving code. Old ordinary coefficients through k
change only by removal of one selected loop. -/
theorem extract_from_split (s : LoopOutsplit.Spec A)
    (good : Good P) (lower : ∀ j, P j≤A j) (finite : FiniteTable A)
    (hu : Ordinary o s.w old s.u) (hw : s.w≠o) (fresh : ¬old s.w)
    (res : P s.chosen < A s.chosen)
    (short : ∀ j : Edge d, Ordinary o s.w old j.src → j.dst=s.u → j.extra<s.k → A j=0)
    (sparse : Sparse o old n A) (hn : s.k<n) :
    ∃ B, Move (lab A) (lab B) ∧ FiniteTable B ∧ Good B ∧
      (∃ f : Conj A B, HubVisits.Keeps o f) ∧
      (∀ j, exitReserve (splitReserve P o s.u s.w s.k) o s.u s.w s.k j≤B j) ∧
      Sparse o (fun v => old v ∨ v=s.w) n B ∧
      (∀ j : Edge d, Ordinary o s.w old j.src → Ordinary o s.w old j.dst →
        j.extra≤s.k → B j=A j-(if j=s.chosen then 1 else 0)) ∧
      (∀ j : Edge d, old j.src → j.src=j.dst → B j=A j) ∧
      (∀ j : Edge d, j.src≠o → j.dst≠o → (j.src=s.w ∨ j.dst=s.w) →
        j.extra<n → B j=if j=loopEdge s.w s.k then 1 else 0) := by
  obtain ⟨B,p,fb,lo,sp,ord,oldRows,w⟩ :=
    extract (input_from_split s good lower finite hu hw fresh res short sparse) hn
  obtain ⟨m,hm⟩ := finite_bounded finite
  obtain ⟨f,hf⟩ := p.action
  refine ⟨B,(Move.split (s.split m hm)).trans p.move,fb,p.good,
    ⟨_,(s.preserves_hub m hm o hu.1 hw).comp (fun _ x i => hf.visit x i)⟩,lo,?_,?_,?_,w⟩
  · intro j lt hs ht ne hj
    rcases hj with hj|hj
    · rcases hj with hj|hj
      · exact sp j lt hs ht ne (.inl hj)
      · rw [w j hs ht (.inl hj) lt]
        simp [show j≠loopEdge s.w s.k from fun z => ne ((congrArg Edge.src z).trans (congrArg Edge.dst z).symm)]
    · rcases hj with hj|hj
      · exact sp j lt hs ht ne (.inr hj)
      · rw [w j hs ht (.inr hj) lt]
        simp [show j≠loopEdge s.w s.k from fun z => ne ((congrArg Edge.src z).trans (congrArg Edge.dst z).symm)]
  · intro j a b lt
    exact (ord j a b lt).trans (s.table_old a.2.1 b.2.1)
  · intro j a b
    rw [oldRows j a b,s.table_old (fun e => fresh (e ▸ a))
        (fun e => fresh ((b.trans e) ▸ a))]
    have h : j≠s.chosen := fun z => hu.2.2 ((show j.src=s.u from congrArg Edge.src z) ▸ a)
    simp [h]


theorem splitReserve_lower (g : Good P) :
    ∀ j, P j≤splitReserve P o u w l j := by
  intro j
  unfold splitReserve
  split
  · have := g ⟨o,u,j.extra⟩; omega
  · split <;> omega

theorem splitReserve_good (g : Good P) :
    Good (splitReserve P o u w l) :=
  fun j => Int.le_trans (g j) (splitReserve_lower g j)

theorem reserve_entry (g : Good P) (k : Nat) :
    P ⟨o,u,k⟩ ≤ exitReserve (splitReserve P o u w l) o u w l ⟨o,w,k⟩ := by
  have b := reserve_lower (o:=o) (u:=u) (w:=w) (l:=l)
    (splitReserve_good (o:=o) (u:=u) (w:=w) (l:=l) g) ⟨o,w,k⟩
  have eq : splitReserve P o u w l ⟨o,w,k⟩=P ⟨o,w,k⟩+P ⟨o,u,k⟩ := by
    simp [splitReserve]
  rw [eq] at b
  have := g ⟨o,w,k⟩
  omega

theorem reserve_exit (g : Good P) (k : Nat) :
    P ⟨u,o,k⟩ ≤ exitReserve (splitReserve P o u w l) o u w l ⟨w,o,l+k+1⟩ := by
  have b := splitReserve_lower (o:=o) (u:=u) (w:=w) (l:=l) g ⟨u,o,k⟩
  have c := splitReserve_good (o:=o) (u:=u) (w:=w) (l:=l) g ⟨w,o,l+k+1⟩
  have e : exitReserve (splitReserve P o u w l) o u w l ⟨w,o,l+k+1⟩ =
      splitReserve P o u w l ⟨w,o,l+k+1⟩+splitReserve P o u w l ⟨u,o,k⟩ := by
    simp [exitReserve,show l<l+k+1 by omega,show l+k+1-l-1=k by omega]
  rw [e]
  omega

theorem reserve_all (g : Good P) (j : Edge d) :
    P j≤exitReserve (splitReserve P o u w l) o u w l j :=
  Int.le_trans (splitReserve_lower g j) (reserve_lower (splitReserve_good g) j)


/-- The selected original loop maps to the new loop with the same
integer-time phase. This is a named-orbit statement, stronger than
preservation of the number of short cycles. -/
theorem split_pick_orbit (s : LoopOutsplit.Spec A)
    (m : Nat) (bound : Bounded (lab A) m) (t : Int) :
    ∃ b : Letter s.table, b.edge=loopEdge s.w s.k ∧ b.idx=0 ∧
      (s.split m bound).iso.act (Retiming.orbit s.pick t)=Retiming.orbit b t := by
  let b := s.liftLetter s.pick s.w (by exact s.parent_w)
  have he : b.edge=loopEdge s.w s.k := by
    change (s.liftLetter s.pick s.w _).edge=_
    rw [s.lift_edge]
    simp [LoopOutsplit.Spec.newEdge,LoopOutsplit.Spec.copy,loopEdge,LoopOutsplit.Spec.pick,LoopOutsplit.Spec.chosen]
  have hi : b.idx=0 := s.lift_idx_pick _ _
  have proj : s.project b=s.pick := s.project_lift _ _ _
  have copy : s.copy s.pick=s.w := by simp [LoopOutsplit.Spec.copy]
  have len : b.edge.len=s.pick.edge.len := s.project_len b |>.symm.trans (congrArg (fun x : Letter A => x.edge.len) proj)
  refine ⟨b,he,hi,?_⟩
  funext i z
  apply propext
  change (Retiming.orbit s.pick t i (s.project z) ∧
    ∃ a', Retiming.orbit s.pick t (i+z.edge.len) a' ∧ z.edge.dst=s.copy a')
    ↔ Retiming.orbit b t i z
  constructor
  · rintro ⟨⟨p,hp⟩,a',⟨p',hp'⟩,dst⟩
    have dest : z.edge.dst=b.edge.dst := by
      rw [he]
      exact dst.trans ((congrArg s.copy p').trans copy)
    have eq : z=b := s.project_unique (p.trans proj.symm) dest
    exact ⟨eq,by simpa [len] using hp⟩
  · rintro ⟨rfl,hp⟩
    refine ⟨⟨proj,by simpa [len] using hp⟩,s.pick,⟨rfl,?_⟩,?_⟩
    · change (i+b.edge.len+t) % s.pick.edge.len=0
      rw [len,show i+s.pick.edge.len+t=(i+t)+s.pick.edge.len by omega]
      simpa [len] using hp
    · rw [copy,he]; rfl


/-- The selected original pure-loop orbit is transported to the
isolated named loop with no hidden time shift. This retains the local
phase information independently of comparisons across endpoints. -/
theorem extract_pick_orbit (s : LoopOutsplit.Spec A)
    (good : Good P) (lower : ∀ j, P j≤A j) (finite : FiniteTable A)
    (hu : Ordinary o s.w old s.u) (hw : s.w≠o) (fresh : ¬old s.w)
    (res : P s.chosen < A s.chosen)
    (short : ∀ j : Edge d, Ordinary o s.w old j.src → j.dst=s.u → j.extra<s.k → A j=0)
    (sparse : Sparse o old n A) (hn : s.k<n) :
    ∃ B, Move (lab A) (lab B) ∧ FiniteTable B ∧ Good B ∧
      (∀ j : Edge d, j.src≠o → j.dst≠o → (j.src=s.w ∨ j.dst=s.w) →
        j.extra<n → B j=if j=loopEdge s.w s.k then 1 else 0) ∧
      ∃ (f : Conj A B) (x : Letter B), HubVisits.Keeps o f ∧
        x.edge=loopEdge s.w s.k ∧ x.idx=0 ∧
        ∀ t : Int, f.act (Retiming.orbit s.pick t)=Retiming.orbit x t := by
  obtain ⟨B,p,fb,lo,sp,ord,oldRows,w⟩ :=
    extract (input_from_split s good lower finite hu hw fresh res short sparse) hn
  obtain ⟨m,hm⟩ := finite_bounded finite
  obtain ⟨b,he,hi,hb⟩ := split_pick_orbit s m hm 0
  obtain ⟨f,hf⟩ := p.action
  have hb' : b.edge.src=b.edge.dst := by rw [he]; rfl
  have diag := hf.diag (Retiming.orbit_tiled hb' 0) (Retiming.orbit_diag hb' 0)
  obtain ⟨x,xe,xi,eq⟩ := diag.orbit_eq
  let g := (s.split m hm).iso.thenIso f
  refine ⟨B,(Move.split (s.split m hm)).trans p.move,fb,p.good,w,g,x,
    (s.preserves_hub m hm o hu.1 hw).comp (fun _ x i => hf.visit x i),
    xe.trans he,xi.trans hi,?_⟩
  have base : g.act (Retiming.orbit s.pick 0)=Retiming.orbit x 0 := by
    change f.act ((s.split m hm).iso.act (Retiming.orbit s.pick 0))=_
    rw [hb,eq]
  intro t
  rw [Retiming.orbit_shift s.pick t,Retiming.orbit_shift x t,Retiming.shift_code g.forward,base]


/-- An unrelated old pure-loop orbit is preserved by the outsplit,
including the parallel-edge index and integer phase. -/
theorem split_other_orbit (s : LoopOutsplit.Spec A)
    (m : Nat) (bound : Bounded (lab A) m) (x : Letter A)
    (diag : x.edge.src=x.edge.dst) (ne : x.edge≠s.chosen) (t : Int) :
    ∃ b : Letter s.table, b.edge=x.edge ∧ b.idx=x.idx ∧
      (s.split m bound).iso.act (Retiming.orbit x t)=Retiming.orbit b t := by
  let p : s.parent x.edge.dst=x.edge.dst := s.parent_other (s.old_dst x)
  let b := s.liftLetter x x.edge.dst p
  have neq : x≠s.pick := fun e => ne (congrArg Letter.edge e)
  have copy : s.copy x=x.edge.src := by simp [LoopOutsplit.Spec.copy,neq]
  have he : b.edge=x.edge := by
    change (s.liftLetter x x.edge.dst _).edge=_
    rw [s.lift_edge]
    exact Edge.ext copy rfl rfl
  have hi : b.idx=x.idx := by
    change (s.liftLetter x x.edge.dst _).idx=_
    rw [s.lift_idx_other _ _ _ neq,if_neg ne,Nat.sub_zero]
  have proj : s.project b=x := s.project_lift _ _ _
  have len : b.edge.len=x.edge.len := congrArg Edge.len he
  refine ⟨b,he,hi,?_⟩
  funext i z
  apply propext
  change (Retiming.orbit x t i (s.project z) ∧
    ∃ a', Retiming.orbit x t (i+z.edge.len) a' ∧ z.edge.dst=s.copy a')
    ↔ Retiming.orbit b t i z
  constructor
  · rintro ⟨⟨p,hp⟩,a',⟨p',hp'⟩,dst⟩
    have dest : z.edge.dst=b.edge.dst := by
      rw [he]
      exact dst.trans ((congrArg s.copy p').trans (copy.trans diag))
    have eq : z=b := s.project_unique (p.trans proj.symm) dest
    exact ⟨eq,by simpa [len] using hp⟩
  · rintro ⟨rfl,hp⟩
    refine ⟨⟨proj,by simpa [len] using hp⟩,x,⟨rfl,?_⟩,?_⟩
    · change (i+b.edge.len+t) % x.edge.len=0
      rw [len,show i+x.edge.len+t=(i+t)+x.edge.len by omega]
      simpa [len] using hp
    · rw [copy,he,diag]

end SFTDimension.IsolateLoop
