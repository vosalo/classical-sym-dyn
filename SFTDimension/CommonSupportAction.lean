import SFTDimension.SupplierCoverAction

namespace SFTDimension.MergeRouteAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
open Bipartite PlaqueTransport PlaqueCounts PlaqueAction MergeAction Dim PeriodicAction
open Lean.Grind AddCommMonoid AddCommGroup
open Rectangle.Positive Supply
noncomputable section
open Classical

variable {d w : Nat} {s : Fin d} {A B C : Counts d} {F : Family} {e : Fin d → Nat}

theorem ExpansionCode.positive_of_avoids_type {L : List (Edge d)} {f : Conj A B}
    (code : Rectangle.ExpansionCode L f) (j : Edge d)
    (h : j ∉ L) (hp : 0 < A j) : 0 < B j := by
  induction code with
  | done => exact hp
  | @step A Z edge good ne has l f code ih =>
    let c : Letter _ := ⟨edge,0,has⟩
    have H : c.edge ≠ j := by
      intro he; exact h (by simp [←he,c])
    have hj : 0 < changed c j := by
      rw [changed_other _ _ H]
      have hprod : 0 ≤ produce A c.edge j := by
        unfold produce
        split
        · exact good _
        · exact Int.le_refl _
      omega
    exact ih (fun hk => h (by simp [hk])) hj

/-- If two expansion lists use disjoint types then their common target
retains every type shared by the two starting count tables, irrespective
of actual scheduling. -/
theorem ExpansionCode.common_support {Z : Counts d} {a : Conj A Z} {b : Conj B Z}
    {U V : List (Edge d)} (ca : Rectangle.ExpansionCode U a)
    (cb : Rectangle.ExpansionCode V b) (disj : ∀ i ∈ U, i ∉ V)
    (j : Edge d) (hA : 0 < A j) (hB : 0 < B j) : 0 < Z j := by
  by_cases hu : j ∈ U
  · exact ExpansionCode.positive_of_avoids_type cb j (disj j hu) hB
  · exact ExpansionCode.positive_of_avoids_type ca j hu hA

/-- The actual common graph of a cancelled row code can be recovered
together with positivity of the intersection of its endpoint supports. -/
theorem cancelledRow_common_support {P N : List (Edge d)} {f : Conj A B}
    (code : CancelledRowCode P N f) :
    ∃ (Z : Counts d) (a : Conj A Z) (b : Conj B Z) (U V : List (Edge d)),
      (∀ i ∈ U, i ∈ P) ∧ (∀ i ∈ V, i ∈ N) ∧
      Rectangle.ExpansionCode U a ∧ Rectangle.ExpansionCode V b ∧
      f = a.thenIso b.flip ∧
      ∀ j : Edge d, 0<A j → 0<B j → 0<Z j := by
  obtain ⟨U0,V0,su,sv,disj,eq,Z,a,b,U,V,pu,pv,ca,cb,rfl⟩ := code
  refine ⟨Z,a,b,U,V,fun i hi => su.subset (pu.mem_iff.mp hi),
    fun i hi => sv.subset (pv.mem_iff.mp hi),ca,cb,rfl,?_⟩
  have du (i) (hi : i ∈ U) : i ∉ V :=
    fun hv => disj i (pu.mem_iff.mp hi) (pv.mem_iff.mp hv)
  exact ExpansionCode.common_support ca cb du

/-- Abundant shared incoming arrows to the supplier exist even without
any direct exits from it. Both degree and cutoff may be arbitrarily
large above the uniform threshold. -/
theorem Buffered.eventual_incoming (b : Buffered F s e A) (a : Poly A)
    (r : Fin d) (hr : r ≠ s) :
    ∃ n : Nat, ∀ t ≥ n, ∀ q > t, 0 < F.prepared s e q A ⟨r,s,t⟩ := by
  obtain ⟨K,ready,fin,eq,_⟩ := b
  obtain ⟨na,ha⟩ := a
  obtain ⟨nk,hk⟩ := poly_of_good ready.good fin
  refine ⟨na+nk+F.limitAt (e r) ((F.s+1)*(1+1)),fun t ht q hq => ?_⟩
  have R := F.reserve_growth (e r) 1 t (by omega)
  have hp : 0 < F.saved (e r) t := by
    have H := Nat.pow_pos (n:=t) F.up
    apply Classical.byContradiction; intro he
    rw [show F.saved (e r) t=0 from by omega,Nat.mul_zero] at R
    omega
  have hK := F.reserved s e q ready r hr t hq
  have eq' := F.cancel s e q (fun j hj => (eq j hj).symm) ⟨r,s,t⟩
  rw [ha _ (show na≤t by omega),hk _ (show nk≤t by omega),Int.sub_zero] at eq'
  omega

/-- No type can be lost by a supplier expansion unless it is among
the selected types. This holds even on signed buffered nodes. -/
theorem Buffered.prepared_positive_of_avoids (b : Buffered F s e A) (j : Edge d)
    (h : j.src=s ∨ j.dst≠s) (a : 0<A j) (q : Nat) :
    0 < F.prepared s e q A j := by
  have H (L : List (Edge d)) (hL : ∀ c ∈ L, c.src≠s ∧ c.dst=s) :
      0 ≤ sum A L j := by
    induction L with
    | nil => exact Int.le_refl _
    | cons c l ih =>
      have hc := hL c (by simp)
      have hn : c≠j := by
        intro he; subst c; exact h.elim hc.1 (fun z => z hc.2)
      rw [sum]
      apply Int.add_nonneg _ (ih (fun c hc => hL c (by simp [hc])))
      unfold change produce
      rw [if_neg hn,Int.sub_zero]
      split
      · exact Buffered.row_nonneg b _ hc.2
      · exact Int.le_refl _
  have g := H (F.program s e q (List.finRange d)) (fun c hc =>
    ⟨(F.member s e q hc).1,(F.member s e q hc).2.1⟩)
  change 0 < A j + sum A _ _
  omega

theorem Data.raw_column_cover_backwards {c : Letter A} (D : Data (op (lab A)))
    (K : Data (op (bLab c))) (ne : c.edge.src ≠ c.edge.dst) (h : K.CutCover) :
    D.CutCover := by
  let b := colF c ne D.bound K.bound D.extra K.extra D.V D.N K.V K.N
  intro k i
  obtain ⟨y,z,hs,hi⟩ := h k i
  let x := b.inv y
  have E := col_starts c ne D.bound K.bound D.extra K.extra D.V D.N K.V K.N x
  rw [show b.act x=y from b.right y] at E
  rw [E] at hs
  cases z with
  | single a na =>
    have t := (col_single (c:=c) _ _ a na).mp hs
    exact ⟨x,a,t.1,hi⟩
  | pair a link =>
    have t := (col_pair (c:=c) _ _ a link).mp hs
    exact ⟨x,a,t.2,hi⟩

/-- All output start cuts of a reflected expansion pull back to starts
at the same original vertex and physical time. -/
theorem Data.elementary_column_cover_backwards {c : Letter A} (D : Data (op (lab A)))
    (J : Data (op (lab (changed c)))) (good : Good A) (ne : c.edge.src ≠ c.edge.dst)
    (h : J.CutCover) : D.CutCover := by
  let K := ((J.unreverse).bundle good).reverse
  have hc : K.CutCover := J.rename_cover K (Rectangle.decode c) (Rectangle.encode good)
    (Rectangle.encode_decode good c) (Rectangle.decode_encode good)
    (fun z => congrArg Edge.rev (Rectangle.decode_edge c z)) h
  exact D.raw_column_cover_backwards K ne hc

theorem ExpansionCode.reflected_cover_action {L : List (Edge d)} {f : Conj A B}
    (code : Rectangle.ExpansionCode L f) (rect : Rect L)
    (D : Data (op (lab A))) (J : Data (op (lab B))) (h : J.CutCover)
    {u v : Nat} (hu : Bounded (lab A) u) (hv : Bounded (lab B) v) :
    D.CutCover ∧ ∀ k i, D.act J (f.reverse hu hv) (D.gen k i) =
      J.gen k i + columnSum J k i L := by
  induction code generalizing u v with
  | @done A =>
    have e : (TilingIso.ident (op (lab A))).act = ((TilingIso.ident (lab A)).reverse hu hv).act := by
      funext X
      exact (rev_rev (op (lab A)) X).symm
    have H := J.rename_cover D id id (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) h
    refine ⟨H,fun k i => ?_⟩
    rw [D.act_eq J _ (TilingIso.ident _) (fun X _ => congrFun e.symm X)]
    rw [D.act_eq J (TilingIso.ident _) (TilingIso.rename id id
      (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)) (fun _ _=>rfl)]
    rw [D.act_rename_cover J id id (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) H]
    simp [columnSum,add_zero]
  | @step A Z e good ne has l f code ih =>
    let c : Letter _ := ⟨e,0,has⟩
    let K := (D.unreverse.afterMerge c good).reverse
    let hb : Bounded (lab (changed c)) (K.bound+1) := durationBound _ _ K.extra
    let m := (Merge.elementary good c ne).reverse hu hb
    let n := f.reverse hb hv
    have rt : Rect _ := fun x hx y hy => rect x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    obtain ⟨hk,H⟩ := ih rt K J h hb hv
    have hd := D.elementary_column_cover_backwards K good ne hk
    have future : Future D.graph (D.V.name (.orig c.edge.src)) := by
      obtain ⟨x,a,g,hsrc⟩ := hd 0 c.edge.src
      rw [←hsrc,←starts_vertex D.V D.N x g]
      exact point_future x 0
    refine ⟨hd,fun k i => ?_⟩
    rw [D.act_eq J _ (m.thenIso n) (fun X _ => reflected_comp _ _ hu hb hv X)]
    rw [D.act_comp K J m n,Function.comp_apply,D.elementary_column_cover K good ne hk future _ _ hu hb]
    change K.act J n (K.gen k i + columnTerm K k i e)=_
    rw [(K.act_morphism J n).add,H]
    unfold columnTerm
    by_cases hi : i=e.dst
    · rw [if_pos hi,H]
      have absent : columnSum J (k+(e.extra+1)) e.src l=0 :=
        columnSum_absent J _ _ l (fun x hx => rect e (by simp) x (by simp [hx]))
      rw [absent,add_zero]
      unfold columnSum
      rw [List.map_cons,List.sum_cons,columnTerm,if_pos hi]
      rw [add_assoc,add_comm ((List.map (columnTerm J k i) _).sum)]
    · rw [if_neg hi,(K.act_morphism J n).zero,add_zero]
      conv => rhs; unfold columnSum; rw [List.map_cons,List.sum_cons,columnTerm,if_neg hi,zero_add]
      rfl

end
end SFTDimension.MergeRouteAction

#print axioms SFTDimension.MergeRouteAction.ExpansionCode.common_support
#print axioms SFTDimension.MergeRouteAction.cancelledRow_common_support
#print axioms SFTDimension.MergeRouteAction.Buffered.eventual_incoming
#print axioms SFTDimension.MergeRouteAction.Buffered.prepared_positive_of_avoids

#print axioms SFTDimension.MergeRouteAction.ExpansionCode.reflected_cover_action
