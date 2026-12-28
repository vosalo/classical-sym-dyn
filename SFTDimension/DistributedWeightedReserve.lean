import SFTDimension.HubPaddingSupply

/-! Distributed positive port payment. Each old nonhub vertex pays its
own weighted auxiliary ports; no common hub abundance at a fixed
degree independent of the number of ports is assumed. -/
namespace SFTDimension.HubPaddingSupply
open Rectangle IsolateShort
variable {d : Nat} {A : Counts d} {o : Fin d}
namespace DistributedReserve
open RankTiling
variable {e : Nat} (h : d≤e) (payer : Edge e → Fin d) (K : List (Edge e))

def payList : List (Edge d) := K.map fun i => ⟨o,payer i,i.extra⟩

theorem pay_into (ne : ∀ i∈K, payer i≠o) (i : Edge d) (hi : i∈payList (o:=o) payer K) : i.src=o ∧ i.dst≠o := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact ⟨rfl,ne j hj⟩

variable {h payer K}

theorem products_le (R : Counts e) (hf : ∀ i∈K, i.src=Rectangle.inc h o)
    (exitCap : ∀ i∈K, ∀ k, R ⟨i.dst,Rectangle.inc h o,k⟩≤A ⟨payer i,o,k⟩) (l : Nat) :
    products R K ⟨Rectangle.inc h o,Rectangle.inc h o,l⟩ ≤
      products A (payList (o:=o) payer K) ⟨o,o,l⟩ := by
  induction K with
  | nil => exact Int.le_refl _
  | cons i K ih =>
    have w := ih (fun i hi => hf i (by simp [hi])) (fun i hi => exitCap i (by simp [hi]))
    rw [products,payList,List.map_cons,products]
    change produce R i ⟨Rectangle.inc h o,Rectangle.inc h o,l⟩ + _ ≤
      produce A ⟨o,payer i,i.extra⟩ ⟨o,o,l⟩ + products A (payList (o:=o) payer K) ⟨o,o,l⟩
    unfold produce
    simp only [hf i (by simp),true_and]
    split
    · have := exitCap i (by simp) (l-i.extra-1)
      omega
    · omega

/-- Rank padding with arbitrary fresh entrance multiplicities and
bounded exit requirements. Payment uses only the requested surplus
entrances at the chosen old payers. Every old nonhub row is retained;
reserved entrances can be kept by charging their count in `entranceCap`.
Fresh entrances/exits are exact, not merely lower bounds. -/
theorem realizes {R : Counts e} {oldReserve : Counts d}
    (a : Good A) (f : IsolateShort.FiniteTable A) (ne : ∀ i∈K, payer i≠o)
    (into : ∀ i∈K, i.src=Rectangle.inc h o ∧ d≤i.dst.val)
    (rg : Good R) (rf : IsolateShort.FiniteTable R)
    (rs : ∀ j : Edge e, ¬(d≤j.src.val ∧ j.dst=Rectangle.inc h o) → R j=0)
    (exitCap : ∀ i∈K, ∀ k, R ⟨i.dst,Rectangle.inc h o,k⟩≤A ⟨payer i,o,k⟩)
    (reserveGood : Good oldReserve)
    (entranceCap : ∀ j, oldReserve j+multiplicity (payList (o:=o) payer K) j ≤ A j) :
    ∃ (B : Counts e) (g : RankTiling.Iso (lab A) (lab B)),
      Good B ∧ IsolateShort.FiniteTable B ∧ RankTiling.Keeps o (Rectangle.inc h o) g ∧
      (∀ j : Edge d, j.src≠o → B (incEdge h j)=A j) ∧
      (∀ j : Edge d, j.dst≠o → oldReserve j≤B (incEdge h j)) ∧
      (∀ j : Edge e, d≤j.src.val → B j=R j) ∧
      (∀ j : Edge e, d≤j.dst.val → B j=multiplicity K j) := by
  let P := payList (o:=o) payer K
  have cap (j : Edge d) : multiplicity P j≤A j := by
    change multiplicity (payList (o:=o) payer K) j ≤ A j
    have := entranceCap j
    have := reserveGood j
    omega
  let C := Spend.table A P
  have buy := pay_into (o:=o) payer K ne
  obtain ⟨p,_,pk,cf⟩ := Spend.passage a f buy cap
  let D := pad C e
  let v := Rectangle.inc h o
  have pv : ¬d≤v.val := by simp [v,Rectangle.inc]
  have prodSupport (j : Edge e) (n : ¬(j.src=v ∧ j.dst=v)) : products R K j=0 := by
    generalize hg : K=L
    have each (i : Edge e) (hi : i∈L) : i.src=v := (into i (hg ▸ hi)).1
    clear hg
    induction L with
    | nil => rfl
    | cons i l ih =>
      rw [products,ih (fun i hi => each i (by simp [hi]))]
      unfold produce
      split
      next he =>
        have nw : j.dst≠v := fun eq => n ⟨he.1.symm.trans (each i (by simp)),eq⟩
        rw [rs ⟨i.dst,j.dst,j.extra-i.extra-1⟩ (fun b => nw b.2),Int.add_zero]
      next => rfl
  have budget (j : Edge e) : products R K j≤D j := by
    by_cases hj : j.src=v ∧ j.dst=v
    · have eq : j=incEdge h ⟨o,o,j.extra⟩ := Edge.ext hj.1 hj.2 rfl
      rw [eq]
      have r : D (incEdge h ⟨o,o,j.extra⟩)=C ⟨o,o,j.extra⟩ := pad_old C h _
      rw [r]
      exact Int.le_trans (products_le (h:=h) (payer:=payer) (o:=o) (A:=A) R (fun i hi => (into i hi).1) exitCap j.extra)
        (Spend.loop_gain a buy _ rfl rfl)
    · rw [prodSupport j hj]
      exact pad_good (Spend.good a cap) j
  let G : Grid D v := ⟨fun w => d≤w.val,pv,
    fun j z => by rcases z with s|t; exact pad_fresh C j.src s j (.inl rfl); exact pad_fresh C j.dst t j (.inr rfl),
    K,into,R,rg,rf,rs,budget⟩
  obtain ⟨q,_,qk⟩ := G.realizes (pad_good (Spend.good a cap)) (pad_finite cf)
  let p' : RankTiling.Iso (lab A) (lab C) := .ofSame p
  let q' : RankTiling.Iso (lab D) (lab G.table) := .ofSame q.flip
  have kp : RankTiling.Keeps o o p' := pk
  have kq : RankTiling.Keeps v v q' := HubVisits.Keeps.flip qk
  refine ⟨G.table,(p'.comp (padding h)).comp q',G.table_good,G.table_finite (pad_finite cf),
    (kp.comp (padding_keeps h o)).comp kq,?_,?_,G.table_at_fresh_source,G.table_incoming⟩
  · intro j ne
    have sj : (incEdge h j).src≠v := fun eq => ne (inc_inj h eq)
    have fj : ¬ G.fresh (incEdge h j).src := by
      change ¬d≤j.src.val; omega
    rw [G.old_deleted _ sj fj]
    rw [show D (incEdge h j)=C j from pad_old C h j]
    exact Spend.fixed buy j ne
  · intro j ne
    have fe : ¬ G.fresh (incEdge h j).dst := by
      change ¬d≤j.dst.val; omega
    have nj : (incEdge h j).dst≠v := fun eq => ne (inc_inj h eq)
    by_cases hs : j.src=o
    · have ss : (incEdge h j).src=v := congrArg (Rectangle.inc h) hs
      rw [G.old_outgoing _ ss nj fe,show D (incEdge h j)=C j from pad_old C h j]
      exact Spend.reserved a j (oldReserve j) (entranceCap j)
    · have ss : (incEdge h j).src≠v := fun eq => hs (inc_inj h eq)
      have fs : ¬G.fresh (incEdge h j).src := by change ¬d≤j.src.val; omega
      rw [G.old_deleted _ ss fs,show D (incEdge h j)=C j from pad_old C h j]
      exact Spend.reserved a j (oldReserve j) (entranceCap j)

end DistributedReserve

#print axioms DistributedReserve.realizes
end SFTDimension.HubPaddingSupply

namespace SFTDimension.HubPaddingSupply.DistributedReserve
open Rectangle IsolateShort RankTiling
variable {d e : Nat} {A : Counts d} {o : Fin d}

theorem multiplicity_le_one {L : List (Edge d)} (n : L.Nodup) (j : Edge d) :
    multiplicity L j≤1 := by
  induction L with
  | nil => simp [multiplicity]
  | cons i l ih =>
    have nd := List.nodup_cons.mp n
    rw [multiplicity]
    split
    · next eq => subst i; rw [multiplicity_zero nd.1]; omega
    · have h := ih nd.2; omega

/-- The extra entrance is spent at E+1, leaving the protected
entrance at E. The paid loops have distinct names even when many
vertices have the same weight. Each fresh exit may use the old
exit at E+D, with D varying by payer. -/
theorem weighted_ports {h : d≤e} {payer : Edge e→Fin d} {K : List (Edge e)}
    {R : Counts e} {D : Fin d→Nat} (E : Nat)
    (a : Good A) (f : IsolateShort.FiniteTable A)
    (into : ∀ i∈K, i.src=Rectangle.inc h o ∧ d≤i.dst.val ∧ i.extra=E+1)
    (ne : ∀ i∈K, payer i≠o)
    (nd : (payList (o:=o) payer K).Nodup)
    (ent : ∀ v, v≠o → 0<A ⟨o,v,E⟩ ∧ 0<A ⟨o,v,E+1⟩)
    (ex : ∀ v, v≠o → 0<A ⟨v,o,E+D v⟩)
    (rg : Good R) (rf : IsolateShort.FiniteTable R)
    (rs : ∀ j : Edge e, ¬(d≤j.src.val ∧ j.dst=Rectangle.inc h o) → R j=0)
    (rx : ∀ i∈K, ∀ k, R ⟨i.dst,Rectangle.inc h o,k⟩ ≤ if k=E+D (payer i) then 1 else 0) :
    ∃ (B : Counts e) (g : RankTiling.Iso (lab A) (lab B)),
      Good B ∧ IsolateShort.FiniteTable B ∧ RankTiling.Keeps o (Rectangle.inc h o) g ∧
      (∀ j : Edge d, j.src≠o → B (incEdge h j)=A j) ∧
      (∀ v, v≠o → 0<B (incEdge h ⟨o,v,E⟩)) ∧
      (∀ v, v≠o → 0<B (incEdge h ⟨v,o,E+D v⟩)) ∧
      (∀ j : Edge e, d≤j.src.val → B j=R j) ∧
      (∀ j : Edge e, d≤j.dst.val → B j=multiplicity K j) := by
  let S : Counts d := fun j=>if j.src=o ∧ j.dst≠o ∧ j.extra=E then 1 else 0
  have sg : Good S := by intro j; unfold S; split <;> omega
  have smem (j : Edge d) (hj : j∈payList (o:=o) payer K) : j.src=o ∧ j.dst≠o ∧ j.extra=E+1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact ⟨rfl,ne i hi,(into i hi).2.2⟩
  have cap (j : Edge d) : S j+multiplicity (payList (o:=o) payer K) j ≤ A j := by
    by_cases q : j∈payList (o:=o) payer K
    · obtain ⟨hs,hd,he⟩ := smem j q
      have eq : j=⟨o,j.dst,E+1⟩ := Edge.ext hs rfl he
      have p := (ent j.dst hd).2
      rw [←eq] at p
      have m := multiplicity_le_one nd j
      unfold S; rw [if_neg (by omega)]; omega
    · rw [multiplicity_zero q,Int.add_zero]
      unfold S; split
      · next z =>
        have eq : j=⟨o,j.dst,E⟩ := Edge.ext z.1 rfl z.2.2
        have p := (ent j.dst z.2.1).1
        rw [←eq] at p; omega
      · exact a j
  have xc (i : Edge e) (hi : i∈K) (k : Nat) : R ⟨i.dst,Rectangle.inc h o,k⟩≤A ⟨payer i,o,k⟩ := by
    have t:=rx i hi k
    split at t
    · next z => subst k; have := ex _ (ne i hi); omega
    · exact Int.le_trans t (a _)
  obtain ⟨B,g,b,bf,bk,bfix,br,bs,bd⟩ := realizes (h:=h) (payer:=payer) (K:=K) a f ne
    (fun i hi=>⟨(into i hi).1,(into i hi).2.1⟩) rg rf rs xc sg cap
  refine ⟨B,g,b,bf,bk,bfix,?_,?_,bs,bd⟩
  · intro v hv
    have t := br ⟨o,v,E⟩ hv
    change (if o=o ∧ v≠o ∧ E=E then (1:Int) else 0)≤_ at t
    simp [hv] at t
    omega
  · intro v hv
    rw [bfix _ hv]; exact ex v hv

#print axioms weighted_ports
end SFTDimension.HubPaddingSupply.DistributedReserve
