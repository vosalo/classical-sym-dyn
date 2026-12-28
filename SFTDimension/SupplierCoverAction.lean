import SFTDimension.MergeRouteAction

namespace SFTDimension.MergeRouteAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
open Bipartite PlaqueTransport PlaqueAction MergeAction Dim PeriodicAction
open Lean.Grind AddCommMonoid AddCommGroup
open Rectangle.Positive Supply
noncomputable section
open Classical

variable {d w : Nat} {s : Fin d} {A B C : Counts d} {F : Family} {e : Fin d → Nat}

/-- A common supplier exits to each other original vertex. -/
def ExitSupply (s : Fin d) (A : Counts d) :=
  ∀ r : Fin d, r ≠ s → ∃ t : Nat, 0 < A ⟨s,r,t⟩

theorem ExitSupply.same (h : ExitSupply s A)
    (eq : ∀ j : Edge d, j.src=s → A j=B j) : ExitSupply s B := by
  intro r hr
  obtain ⟨t,ht⟩ := h r hr
  exact ⟨t, (eq ⟨s,r,t⟩ rfl) ▸ ht⟩

/-- Eventual self supply needs no positivity at all of the signed table,
only its supplier row, a finite reference Ready table, and full exits. -/
theorem ExitSupply.eventual (h : ExitSupply s A) (a : Poly A)
    (b : Buffered F s e A) :
    ∃ n, ∀ q ≥ n, SelfSupply (F.prepared s e q A) := by
  obtain ⟨K,ready,fin,eq,_⟩ := b
  obtain ⟨na,ha⟩ := a
  obtain ⟨nk,hk⟩ := poly_of_good ready.good fin
  apply uniform_fin
  intro r
  by_cases hr : r=s
  · subst r
    obtain ⟨hp,hq,hc,_⟩ := F.pair
    refine ⟨0,fun q _ => ?_⟩
    let j : Edge d := ⟨s,s,F.consec-1⟩
    have H := ready.loops F.consec hp (by omega)
    have hpos : 0 < F.prepared s e q A j := by
      rw [F.supplier_fixed s e q A j rfl,←eq j rfl]
      change _ < K ⟨s,s,F.consec-1⟩
      omega
    exact ⟨⟨j,0,hpos⟩,rfl,rfl⟩
  · obtain ⟨t,ht⟩ := h r hr
    let n := na+nk+(t+1)+F.warm (e r)
    refine ⟨n+1,fun q hq => ?_⟩
    have he : 0 < K ⟨s,r,(t+1)-1⟩ := by
      rw [Nat.add_sub_cancel,eq _ rfl]; exact ht
    have hp := F.supplied s e q ready r r hr hr (t+1) n
      (by omega) he (by omega) (by omega)
    have hx := F.eventually_pos (e r) (n-(t+1)) (by omega)
    have H := F.cancel s e q (fun j hj => (eq j hj).symm) ⟨r,r,n⟩
    rw [ha _ (show na ≤ n by omega),hk _ (show nk ≤ n by omega),Int.sub_zero] at H
    have hpos : 0 < F.prepared s e q A ⟨r,r,n⟩ := by omega
    exact ⟨⟨⟨r,r,n⟩,0,hpos⟩,rfl,rfl⟩

theorem Data.cover_of_self (D : Data (lab A)) (h : SelfSupply A) : D.CutCover := by
  intro k i
  obtain ⟨a,hs,hd⟩ := h i
  exact ⟨weightedLoopPoint D.V D.N a (hs.trans hd.symm) k,a,weightedLoop_start D.V D.N a _ k,hs⟩

theorem Data.elementary_row_cover_backwards {c : Letter A} (D : Data (lab A))
    (J : Data (lab (changed c))) (good : Good A) (ne : c.edge.src ≠ c.edge.dst)
    (h : J.CutCover) : D.CutCover := by
  let f := Merge.elementary good c ne
  let b := D.block J f
  intro k i
  obtain ⟨y,z,hs,hi⟩ := h k i
  let x := b.inv y
  have E := privateIso_starts D.V D.N J.V J.N f D.bound J.bound D.extra J.extra x
  change starts (toSeq J.V J.N (b.act x))=f.act (starts (toSeq D.V D.N x)) at E
  rw [show b.act x=y from b.right y] at E
  rw [E] at hs
  change Merge.pack c (starts (toSeq D.V D.N x)) k (Rectangle.decode c z) at hs
  have he := Rectangle.decode_edge c z
  obtain ⟨a,ha,hs⟩ := Merge.head hs
  exact ⟨x,a,ha,hs.trans ((congrArg Edge.src he).trans hi)⟩

theorem ExpansionCode.cover_action {L : List (Edge d)} {f : Conj A B}
    (code : Rectangle.ExpansionCode L f) (D : Data (lab A)) (J : Data (lab B))
    (h : J.CutCover) : D.CutCover ∧ ∀ k i, D.act J f (D.gen k i) = J.gen k i := by
  induction code with
  | done =>
    have H := J.rename_cover D id id (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) h
    refine ⟨H,fun k i => ?_⟩
    rw [D.act_eq J (TilingIso.ident _) (TilingIso.rename id id
      (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)) (fun _ _=>rfl)]
    exact D.act_rename_cover J id id (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) H k i
  | step edge good ne has code ih =>
    let c : Letter _ := ⟨edge,0,has⟩
    let K := D.afterMerge c good
    have H := ih K J h
    refine ⟨D.elementary_row_cover_backwards K good ne H.1,fun k i => ?_⟩
    rw [D.act_comp K J,Function.comp_apply,D.elementary_row_cover K good ne H.1]
    exact H.2 k i


/-- The actual code of every route at all sufficiently late preparation
cutoffs has the prescribed generator action and physical self supply at
both prepared endpoints. No selfloops in the unprepared graph needed. -/
theorem LongRoute.eventual_code_action_exits (r : LongRoute F w s e A C)
    (a : Poly A) (exits : ExitSupply s A) :
    ∃ n : Nat, ∀ q ≥ n, SelfSupply (F.prepared s e q A) ∧ SelfSupply (F.prepared s e q C) ∧
      ∀ (f : Conj (F.prepared s e q A) (F.prepared s e q C)), r.Code q f →
      ∀ (D : Data (lab (F.prepared s e q A))) (J : Data (lab (F.prepared s e q C))) k i,
        D.act J f (D.gen k i) = routeEval r J.gen k i := by
  induction r with
  | done hx =>
    obtain ⟨n,h⟩ := exits.eventual a hx
    refine ⟨n,fun q hq => ⟨h q hq,h q hq,?_⟩⟩
    intro f code D J k i
    change f = TilingIso.ident _ at code
    subst f
    exact D.act_ident J (h q hq) k i
  | @step A B C hx p l ih =>
    obtain ⟨n,h⟩ := exits.eventual a hx
    have pb := p.forget.poly a
    obtain ⟨m,h'⟩ := ih pb (exits.same p.forget.same)
    refine ⟨n+m,fun q hq => ?_⟩
    have hd := h q (by omega)
    obtain ⟨hk,hj,H⟩ := h' q (by omega)
    refine ⟨hd,hj,?_⟩
    intro f code D J k i
    obtain ⟨f1,f2,c1,c2,rfl⟩ := code
    let K := Data.ofPoly (prepared_poly pb F s e q)
    rw [D.act_comp K J,Function.comp_apply,LongStep.code_action_supply p q c1 D K hd hk]
    unfold routeEval
    exact K.act_stepEval J f2 K.gen (routeEval l J.gen) (H f2 c2 K J) p k i

/-- At every sufficiently late cutoff the actual closed-route
realization retains its prescribed generator action and period fixation.
No hypothesis of initial selfloop supply at ordinary vertices. -/
theorem LongRoute.loop_action_exits (r : LongRoute F w s e A A)
    (finite : Rectangle.Retiming.FiniteTable A) (ready : F.Ready s e A)
    (exits : ExitSupply s A) (D : Data (lab A)) :
    ∃ n : Nat, ∀ q ≥ n, ∃ (prep : Conj A (F.prepared s e q A)) (U : List (Edge d))
      (g : Conj (F.prepared s e q A) (F.prepared s e q A)) (final : Conj A A),
      U.Perm (F.program s e q (List.finRange d)) ∧ Rectangle.ExpansionCode U prep ∧
      r.Code q g ∧ Protects w g ∧ final=(prep.thenIso g).thenIso prep.flip ∧
      (∀ k i, D.act D final (D.gen k i)=routeEval r D.gen k i) ∧
      (∀ p V, Tiled (lab A) V → PeriodicStarts p V → 0<p → p≤w → final.act V=V) ∧
      (∀ V, Tiled (lab A) V → ShortOnly w V →
        UsesOnly (fun i => i.src=s ∨ i.dst≠s) V → final.act V=V) := by
  have a := poly_of_good ready.good finite
  obtain ⟨n,u⟩ := r.transport a
  obtain ⟨m,v⟩ := LongRoute.eventual_code_action_exits r a exits
  refine ⟨n+m, fun q hq => ?_⟩
  obtain ⟨good,g,cg,hg⟩ := u q (by omega)
  obtain ⟨supply,_,H⟩ := v q (by omega)
  obtain ⟨prep,U,perm,cp,_⟩ := schedule_protected (w := 0) (A := A)
    ready.good good (F.program s e q (List.finRange d))
    (by intro i hi j hj; rw [(F.member _ _ _ hj).2.1]; exact (F.member _ _ _ hi).1)
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => Nat.zero_le _)
  let K := Classical.choice (ExpansionCode.nonempty_data cp D)
  have row := (ExpansionCode.cover_action cp D K (K.cover_of_self supply)).2
  have inv (k : Nat) (i : Fin d) : K.act D prep.flip (K.gen k i)=D.gen k i := by
    rw [←row k i]
    exact D.act_left K prep _
  refine ⟨prep,U,g,_,perm,cp,cg,hg,rfl,?_,fun _ _ t r pos le => hg.fixes_after_preparation prep t r pos le, ?_⟩
  · intro k i
    rw [D.act_comp K D,Function.comp_apply,D.act_comp K K,Function.comp_apply,row,H g cg K K]
    exact K.act_routeEval D prep.flip K.gen D.gen inv r k i
  · intro V t short avoids
    have disjoint (i) (hi : i ∈ U) : ¬ (i.src = s ∨ i.dst ≠ s) := by
      have mem := F.member s e q ((perm.mem_iff).mp hi)
      exact fun h => h.elim mem.1 (fun n => n mem.2.1)
    exact hg.fixes_after_preparation_of_short prep t ((cp.avoids disjoint avoids).short short)

theorem LongRoute.short_eq (r : LongRoute F w s e A C) {j : Edge d} (hj : j.extra<w) : A j=C j := by
  induction r with
  | done => rfl
  | step _ p _ ih => exact (LongStep.short_eq p j hj).trans ih

/-- Names of a short tiling may be copied exactly into another table
with the same short coefficients. -/
theorem copy_short {X : Words A} (t : Tiled (lab A) X) (sh : ShortOnly w X)
    (eq : ∀ j : Edge d, j.extra<w → A j=B j) :
    ∃ Y : Words B, Tiled (lab B) Y ∧ SameNames X Y := by
  let Y : Words B := fun i y => Names X i y.edge y.idx
  have he : SameNames X Y := by
    intro i j k
    constructor
    · rintro ⟨x,he,hk,hx⟩
      have ok := x.ok
      rw [he,hk,eq _ (he ▸ sh i x hx)] at ok
      exact ⟨⟨j,k,ok⟩,rfl,rfl,x,he,hk,hx⟩
    · rintro ⟨y,he,hk,hy⟩
      rw [←he,←hk]
      exact hy
  refine ⟨Y,?_,he⟩
  constructor
  · intro i
    obtain ⟨j,x,hx,lo,hi⟩ := t.cover i
    obtain ⟨y,ey,_,hy⟩ := (he j x.edge x.idx).mp ⟨x,rfl,rfl,hx⟩
    exact ⟨j,y,hy,lo,by simpa only [lab,ey] using hi⟩
  · intro i x j y hx hy
    obtain ⟨a,ha,ia,aa⟩ := hx
    obtain ⟨b,hb,ib,bb⟩ := hy
    rcases t.sep aa bb with ⟨rfl,rfl⟩|u|u
    · exact .inl ⟨rfl,Letter.ext (ha.symm.trans hb) (ia.symm.trans ib)⟩
    · exact .inr (.inl (by simpa only [lab,ha] using u))
    · exact .inr (.inr (by simpa only [lab,hb] using u))
  · intro i x j y hx hy hh
    obtain ⟨a,ha,_,aa⟩ := hx
    obtain ⟨b,hb,_,bb⟩ := hy
    have H := t.join aa bb (by simpa only [lab,ha] using hh)
    simpa only [lab,ha,hb] using H

/-- Two possibly different endpoint presentations: the common supplier
cutoff and actual named programs at both ends can be chosen to realize
the prescribed open-route action at physical time one. -/
theorem LongRoute.open_action_exits (r : LongRoute F w s e A C)
    (fa : Rectangle.Retiming.FiniteTable A) (ha : F.Ready s e A)
    (hc : F.Ready s e C)
    (exits : ExitSupply s A) (D : Data (lab A)) (J : Data (lab C)) :
    ∃ n : Nat, ∀ q ≥ n,
      ∃ (prep : Conj A (F.prepared s e q A)) (tail : Conj C (F.prepared s e q C))
        (U V : List (Edge d))
        (g : Conj (F.prepared s e q A) (F.prepared s e q C)) (final : Conj A C),
      U.Perm (F.program s e q (List.finRange d)) ∧ Rectangle.ExpansionCode U prep ∧
      V.Perm (F.program s e q (List.finRange d)) ∧ Rectangle.ExpansionCode V tail ∧
      r.Code q g ∧ Protects w g ∧ final=(prep.thenIso g).thenIso tail.flip ∧
      (∀ k i, D.act J final (D.gen k i) = routeEval r J.gen k i) ∧
      (∀ X, Tiled (lab A) X → ShortOnly w X →
        UsesOnly (fun i => i.src=s ∨ i.dst≠s) X → SameNames X (final.act X)) ∧
      (∀ Y, Tiled (lab C) Y → ShortOnly w Y →
        UsesOnly (fun i => i.src=s ∨ i.dst≠s) Y → SameNames Y (final.inv Y)) := by
  have a := poly_of_good ha.good fa
  obtain ⟨n,u⟩ := r.transport a
  obtain ⟨m,v⟩ := LongRoute.eventual_code_action_exits r a exits
  refine ⟨n+m,fun q hq => ?_⟩
  obtain ⟨good,g,cg,hg⟩ := u q (by omega)
  obtain ⟨supply,supplyC,H⟩ := v q (by omega)
  obtain ⟨prep,U,perm,cp,_⟩ := schedule_protected (w := 0) (A := A)
    ha.good good (F.program s e q (List.finRange d))
    (by intro i hi j hj; rw [(F.member _ _ _ hj).2.1]; exact (F.member _ _ _ hi).1)
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => Nat.zero_le _)
  obtain ⟨tail,V,permC,ct,_⟩ := schedule_protected (w := 0) (A := C)
    hc.good (F.admissible s e q hc) (F.program s e q (List.finRange d))
    (by intro i hi j hj; rw [(F.member _ _ _ hj).2.1]; exact (F.member _ _ _ hi).1)
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => Nat.zero_le _)
  let K := Classical.choice (ExpansionCode.nonempty_data cp D)
  let L := Classical.choice (ExpansionCode.nonempty_data ct J)
  have row := (ExpansionCode.cover_action cp D K (K.cover_of_self supply)).2
  have rowC := (ExpansionCode.cover_action ct J L (L.cover_of_self supplyC)).2
  have inv (k : Nat) (i : Fin d) : L.act J tail.flip (L.gen k i)=J.gen k i := by
    rw [←rowC k i]
    exact J.act_left L tail _
  refine ⟨prep,tail,U,V,g,_,perm,cp,permC,ct,cg,hg,rfl,?_,?_,?_⟩
  · intro k i
    rw [D.act_comp L J,Function.comp_apply,D.act_comp K L,Function.comp_apply,row,H g cg K L]
    exact L.act_routeEval J tail.flip L.gen J.gen inv r k i
  · intro X h short avoids
    have du (i) (hi : i ∈ U) : ¬ (i.src = s ∨ i.dst ≠ s) := by
      have mem := F.member s e q ((perm.mem_iff).mp hi)
      exact fun h => h.elim mem.1 (fun n => n mem.2.1)
    have dv (i) (hi : i ∈ V) : ¬ (i.src = s ∨ i.dst ≠ s) := by
      have mem := F.member s e q ((permC.mem_iff).mp hi)
      exact fun h => h.elim mem.1 (fun n => n mem.2.1)
    have h1 := cp.avoids du avoids
    have h2 := hg.1 _ (prep.good h) (h1.short short)
    obtain ⟨Y,tY,nY⟩ := copy_short h short (fun _ hj => LongRoute.short_eq r hj)
    have h3 := ct.avoids dv (nY.uses avoids)
    have eq := ((h1.trans h2).symm.trans (nY.trans h3)).eq
    change SameNames X (tail.inv (g.act (prep.act X)))
    rw [eq,tail.left tY]
    exact nY
  · intro Y h short avoids
    have du (i) (hi : i ∈ U) : ¬ (i.src = s ∨ i.dst ≠ s) := by
      have mem := F.member s e q ((perm.mem_iff).mp hi)
      exact fun h => h.elim mem.1 (fun n => n mem.2.1)
    have dv (i) (hi : i ∈ V) : ¬ (i.src = s ∨ i.dst ≠ s) := by
      have mem := F.member s e q ((permC.mem_iff).mp hi)
      exact fun h => h.elim mem.1 (fun n => n mem.2.1)
    have h1 := ct.avoids dv avoids
    have h2 := hg.2 _ (tail.good h) (h1.short short)
    obtain ⟨X,tX,nX⟩ := copy_short h short (fun _ hj => (LongRoute.short_eq r hj).symm)
    have h3 := cp.avoids du (nX.uses avoids)
    have eq := ((h1.trans h2).symm.trans (nX.trans h3)).eq
    change SameNames Y (prep.inv (g.inv (tail.act Y)))
    rw [eq,prep.left tX]
    exact nX

/-- If row s has no exit to r, the preparatory program does not change
any loop at r. This is an exact limitation on this supplier, not an
obstruction to conjugacy or to other preparations. -/
theorem prepared_loop_noexit (r : Fin d) (hr : r ≠ s)
    (hn : ∀ t : Nat, A ⟨s,r,t⟩ = 0) (q t : Nat) :
    F.prepared s e q A ⟨r,r,t⟩ = A ⟨r,r,t⟩ := by
  have H (L : List (Edge d)) (h : ∀ c ∈ L, c.src≠s ∧ c.dst=s) :
      sum A L ⟨r,r,t⟩ = 0 := by
    induction L with
    | nil => rfl
    | cons c l ih =>
      have hc := h c (by simp)
      have ne : c ≠ (⟨r,r,t⟩ : Edge d) := by
        intro he; apply hr
        simpa [he] using hc.2
      rw [sum,ih (fun c hc => h c (by simp [hc])),Int.add_zero]
      unfold change produce
      rw [if_neg ne,Int.sub_zero]
      split
      · change A ⟨c.dst,r,t-c.extra-1⟩ = 0
        rw [hc.2,hn]
      · rfl
  unfold Family.prepared
  rw [H _ (fun c hc => ⟨(F.member s e q hc).1,(F.member s e q hc).2.1⟩),Int.add_zero]

end
end SFTDimension.MergeRouteAction

#print axioms SFTDimension.MergeRouteAction.ExitSupply.eventual
#print axioms SFTDimension.MergeRouteAction.ExpansionCode.cover_action
#print axioms SFTDimension.MergeRouteAction.LongRoute.eventual_code_action_exits
#print axioms SFTDimension.MergeRouteAction.LongRoute.loop_action_exits

#print axioms SFTDimension.MergeRouteAction.LongRoute.open_action_exits
#print axioms SFTDimension.MergeRouteAction.prepared_loop_noexit
