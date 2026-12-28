import SFTDimension.SupplierCoverAction

namespace SFTDimension.MergeRouteAction
open Rectangle MergeBoundary UnitPhase PrivateUnit
open Bipartite PlaqueTransport PlaqueCounts PlaqueAction MergeAction Dim PeriodicAction
open Lean.Grind AddCommMonoid AddCommGroup
open Rectangle.Positive Supply
noncomputable section
open Classical

variable {d w : Nat} {s : Fin d} {A B C : Counts d} {F : Family} {e : Fin d → Nat}
variable {α β : Type} {E : α → Edge d}

/-- At every old original vertex, there is a bi-infinite tiling using
only short letter types, with a start at that vertex and chosen time.
The total period of these witnesses may be arbitrarily large. -/
def ShortCover (w : Nat) (A : Counts d) :=
  ∀ (k : Int) (i : Fin d), ∃ (X : Words A) (a : Letter A), Tiled (lab A) X ∧
    ShortOnly w X ∧ X k a ∧ a.edge.src=i

def AvoidingShortCover (w : Nat) (s : Fin d) (A : Counts d) :=
  ∀ (k : Int) (i : Fin d), ∃ (X : Words A) (a : Letter A), Tiled (lab A) X ∧
    ShortOnly w X ∧ UsesOnly (fun j => j.src=s ∨ j.dst≠s) X ∧ X k a ∧ a.edge.src=i

theorem ShortCover.same (h : ShortCover w A) (eq : ∀ j : Edge d, j.extra<w → A j=B j) :
    ShortCover w B := by
  intro k i
  obtain ⟨X,a,t,sh,hx,hs⟩ := h k i
  obtain ⟨Y,u,n⟩ := copy_short t sh eq
  obtain ⟨b,hb,_,hy⟩ := (n k a.edge a.idx).mp ⟨a,rfl,rfl,hx⟩
  exact ⟨Y,b,u,n.short sh,hy,(congrArg Edge.src hb).trans hs⟩

theorem ShortCover.protects {f : Conj A B} (h : ShortCover w A) (hf : Protects w f) :
    ShortCover w B := by
  intro k i
  obtain ⟨X,a,t,sh,hx,hs⟩ := h k i
  have n := hf.1 X t sh
  obtain ⟨b,hb,_,hy⟩ := (n k a.edge a.idx).mp ⟨a,rfl,rfl,hx⟩
  exact ⟨_,b,f.good t,n.short sh,hy,(congrArg Edge.src hb).trans hs⟩

theorem AvoidingShortCover.prepared {L : List (Edge d)} {f : Conj A B}
    (h : AvoidingShortCover w s A) (cp : Rectangle.ExpansionCode L f)
    (disjoint : ∀ i ∈ L, ¬ (i.src=s ∨ i.dst≠s)) : ShortCover w B := by
  intro k i
  obtain ⟨X,a,t,sh,av,hx,hs⟩ := h k i
  have n := cp.avoids disjoint av
  obtain ⟨b,hb,_,hy⟩ := (n k a.edge a.idx).mp ⟨a,rfl,rfl,hx⟩
  exact ⟨_,b,f.good t,n.short sh,hy,(congrArg Edge.src hb).trans hs⟩

theorem Data.cover_of_start (D : Data E) (k : Int) (a : α) {X : Starts α}
    (t : Tiled E X) (h : X k a) :
    ∃ x : Point D.graph, starts (toSeq D.V D.N x) k a := by
  refine ⟨toPoint D.V D.N (fromStarts t),?_⟩
  rw [seq_point,starts_from]
  exact h

theorem Data.cover_of_short (D : Data (lab A)) (h : ShortCover w A) : D.CutCover := by
  intro k i
  obtain ⟨X,a,t,_,hx,hs⟩ := h k i
  obtain ⟨x,g⟩ := D.cover_of_start k a t hx
  exact ⟨x,a,g,hs⟩

theorem Tiled.previous_start {X : Starts α} (t : Tiled E X) {a : α} {k : Int}
    (h : X k a) : ∃ j b, X j b ∧ j+(E b).len=k ∧ (E b).dst=(E a).src := by
  obtain ⟨j,b,hb,lo,hi⟩ := t.cover (k-1)
  have hp := (E a).pos
  rcases t.sep hb h with ⟨hj,hb⟩|u|u
  · omega
  · have eq : j+(E b).len=k := by omega
    exact ⟨j,b,hb,eq,t.join hb h eq⟩
  · omega

theorem Data.reverse_cover_of_short (D : Data (op (lab A))) (h : ShortCover w A) : D.CutCover := by
  intro k i
  obtain ⟨X,a,t,_,hx,hs⟩ := h (-k) i
  obtain ⟨j,b,hb,hj,he⟩ := Tiled.previous_start t hx
  change j+b.edge.len=-k at hj
  have r : rev (lab A) X k b := by
    change X (-k-b.edge.len) b
    rw [show -k-b.edge.len=j by omega]
    exact hb
  obtain ⟨x,g⟩ := D.cover_of_start k b t.reverse r
  exact ⟨x,b,g,he.trans hs⟩

theorem ShortCover.transpose (h : ShortCover w A) : ShortCover w (transpose A) := by
  intro k i
  obtain ⟨X,a,t,sh,hx,hs⟩ := h (-k) i
  obtain ⟨j,b,hb,hj,he⟩ := Tiled.previous_start t hx
  change j+b.edge.len=-k at hj
  have tiled : Tiled (lab (Rectangle.transpose A)) (reflectWords X) := by
    exact ((undoTranspose A).back t).reverse
  have r : reflectWords X k (reverseLetter b) := by
    change X (-k-b.edge.len) b
    rw [show -k-b.edge.len=j by omega]
    exact hb
  exact ⟨_,_,tiled,reflectWords_short sh,r,he.trans hs⟩

theorem Data.future_of_cover (D : Data E) (h : D.CutCover) (i : Fin d) :
    Future D.graph (D.V.name (.orig i)) := by
  obtain ⟨x,a,g,hsrc⟩ := h 0 i
  rw [←hsrc,←starts_vertex D.V D.N x g]
  exact point_future x 0

theorem ExpansionCode.shortCover {L : List (Edge d)} {f : Conj A B}
    (code : Rectangle.ExpansionCode L f) (h : ShortCover w A)
    (late : ∀ i ∈ L, w≤i.extra) : ShortCover w B := by
  induction code with
  | done => exact h
  | step edge good ne has code ih =>
    exact ih (h.protects (Merge.elementary_protects good ⟨edge,0,has⟩ ne (late _ (by simp))))
      (fun i hi => late i (by simp [hi]))

theorem ExpansionCode.row_action_shortCover {L : List (Edge d)} {f : Conj A B}
    (code : Rectangle.ExpansionCode L f) (D : Data (lab A)) (J : Data (lab B))
    (h : ShortCover w A) (late : ∀ i ∈ L, w≤i.extra) (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i) = J.gen k i :=
  (ExpansionCode.cover_action code D J (J.cover_of_short (ExpansionCode.shortCover code h late))).2 k i

theorem Data.act_ident_shortCover (D J : Data (lab A)) (h : ShortCover w A) (k : Nat) (i : Fin d) :
    D.act J (TilingIso.ident _) (D.gen k i) = J.gen k i :=
  (ExpansionCode.cover_action (.done : Rectangle.ExpansionCode [] (TilingIso.ident _))
    D J (J.cover_of_short h)).2 k i

theorem ExpansionCode.column_action_shortCover {L : List (Edge d)} {f : Conj A B}
    (code : Rectangle.ExpansionCode L f) (rect : Rect L)
    (D : Data (op (lab A))) (J : Data (op (lab B))) (h : ShortCover w A)
    (late : ∀ i ∈ L, w≤i.extra)
    {u v : Nat} (hu : Bounded (lab A) u) (hv : Bounded (lab B) v)
    (k : Nat) (i : Fin d) :
    D.act J (f.reverse hu hv) (D.gen k i)=J.gen k i + columnSum J k i L := by
  induction code generalizing u v k i with
  | @done A =>
    have e : (TilingIso.ident (op (lab A))).act = ((TilingIso.ident (lab A)).reverse hu hv).act := by
      funext X
      exact (rev_rev (op (lab A)) X).symm
    rw [D.act_eq J _ (TilingIso.ident _) (fun X _ => congrFun e.symm X)]
    rw [D.act_eq J (TilingIso.ident _) (TilingIso.rename id id
      (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)) (fun _ _=>rfl),
      D.act_rename_cover J id id (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (D.reverse_cover_of_short h)]
    simp [columnSum,add_zero]
  | @step A Z e good ne has l f code ih =>
    let c : Letter _ := ⟨e,0,has⟩
    let K := (D.unreverse.afterMerge c good).reverse
    let hb : Bounded (lab (changed c)) (K.bound+1) := durationBound _ _ K.extra
    let m := (Merge.elementary good c ne).reverse hu hb
    let n := f.reverse hb hv
    have H := h.protects (Merge.elementary_protects good c ne (show w≤c.edge.extra from late e (by simp)))
    have rt : Rect _ := fun x hx y hy => rect x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have lt : ∀ i ∈ l, w≤i.extra := fun i hi => late i (by simp [hi])
    rw [D.act_eq J _ (m.thenIso n) (fun X _ => reflected_comp _ _ hu hb hv X)]
    rw [D.act_comp K J m n,Function.comp_apply,D.elementary_column_cover K good ne
      (K.reverse_cover_of_short H) (D.future_of_cover (D.reverse_cover_of_short h) _) _ _ hu hb]
    change K.act J n (K.gen k i + columnTerm K k i e)=_
    rw [(K.act_morphism J n).add,ih rt K J H lt hb hv]
    unfold columnTerm
    by_cases hi : i=e.dst
    · rw [if_pos hi,ih rt K J H lt hb hv]
      have absent : columnSum J (k+(e.extra+1)) e.src l=0 :=
        columnSum_absent J _ _ l (fun x hx => rect e (by simp) x (by simp [hx]))
      rw [absent,add_zero]
      unfold columnSum
      rw [List.map_cons,List.sum_cons,columnTerm,if_pos hi]
      rw [add_assoc,add_comm ((List.map (columnTerm J k i) _).sum)]
    · rw [if_neg hi,(K.act_morphism J n).zero,add_zero]
      conv => rhs; unfold columnSum; rw [List.map_cons,List.sum_cons,columnTerm,if_neg hi,zero_add]
      rfl

theorem ExpansionCode.signed_reflected_action_shortCover {P N : List (Edge d)} {f : Conj A B}
    (code : RowCode P N f) (rect : Rect (P++N))
    (D : Data (op (lab A))) (J : Data (op (lab B)))
    (h : ShortCover w A) (g : ShortCover w B) (late : ∀ i ∈ P++N, w≤i.extra)
    {u v : Nat} (hu : Bounded (lab A) u) (hv : Bounded (lab B) v)
    (k : Nat) (i : Fin d) :
    D.act J (f.reverse hu hv) (D.gen k i) =
      J.gen k i + columnSum J k i P + -(columnSum J k i N) := by
  obtain ⟨Z,a,b,U,V,pu,pv,ca,cb,rfl⟩ := code
  let K := (Classical.choice (ExpansionCode.nonempty_data ca D.unreverse)).reverse
  let hz : Bounded (lab Z) (K.bound+1) := durationBound _ _ K.extra
  let a' := a.reverse hu hz
  let b' := b.reverse hv hz
  have rmem (c : Edge d) (hc : c ∈ U++V) : c ∈ P++N := by
    rcases List.mem_append.mp hc with p|q
    · exact List.mem_append_left _ (pu.mem_iff.mp p)
    · exact List.mem_append_right _ (pv.mem_iff.mp q)
  have rt : Rect (U++V) := fun c hc d hd => rect c (rmem c hc) d (rmem d hd)
  have ru : Rect U := fun c hc d hd => rt c (List.mem_append_left _ hc) d (List.mem_append_left _ hd)
  have rv : Rect V := fun c hc d hd => rt c (List.mem_append_right _ hc) d (List.mem_append_right _ hd)
  have lu : ∀ i ∈ U, w≤i.extra := fun i hi => late i (rmem i (List.mem_append_left _ hi))
  have lv : ∀ i ∈ V, w≤i.extra := fun i hi => late i (rmem i (List.mem_append_right _ hi))
  have invSrc (c : Edge d) (hc : c ∈ U++V) (k : Nat) :
      K.act J b'.flip (K.gen k c.src)=J.gen k c.src := by
    have H := ExpansionCode.column_action_shortCover cb rv J K g lv hv hz k c.src
    rw [columnSum_absent K k c.src V (fun y hy => rt c hc y (List.mem_append_right _ hy)),add_zero] at H
    change J.act K b' _ = _ at H
    rw [←H]
    exact J.act_left K b' _
  have inverse (k : Nat) (i : Fin d) :
      K.act J b'.flip (K.gen k i)=J.gen k i + -(columnSum J k i V) := by
    have H := ExpansionCode.column_action_shortCover cb rv J K g lv hv hz k i
    change J.act K b' _ = _ at H
    have eq := congrArg (K.act J b'.flip) H
    rw [J.act_left K b',(K.act_morphism J b'.flip).add,
      K.act_columnSum J b'.flip V k i (fun x hx t => invSrc x (List.mem_append_right _ hx) t)] at eq
    rw [eq,add_assoc,add_neg_cancel,add_zero]
  have hp := ExpansionCode.column_action_shortCover ca ru D K h lu hu hz k i
  change D.act K a' _ = _ at hp
  rw [D.act_eq J _ (a'.thenIso b'.flip) (fun X _ => reflected_comp a b.flip hu hz hv X)]
  rw [D.act_comp K J,Function.comp_apply,hp,(K.act_morphism J b'.flip).add,inverse,
    K.act_columnSum J b'.flip U k i (fun x hx t => invSrc x (List.mem_append_left _ hx) t)]
  rw [columnSum_perm _ _ _ pu,columnSum_perm _ _ _ pv,
    add_assoc,add_comm (-(columnSum J k i N)),←add_assoc]

theorem undoTranspose_start_action_shortCover (D : Data (op (lab (transpose A)))) (J : Data (lab A))
    (h : ShortCover w A) (k : Nat) (i : Fin d) :
    D.act J (undoTranspose A) (D.gen k i)=J.gen k i := by
  exact D.act_rename_cover J (reverseLetter (A:=transpose A)) (reverseLetter (A:=A))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (D.reverse_cover_of_short h.transpose) k i

theorem undoTranspose_inv_action_shortCover (D : Data (op (lab (transpose A)))) (J : Data (lab A))
    (h : ShortCover w A) (k : Nat) (i : Fin d) :
    J.act D (undoTranspose A).flip (J.gen k i)=D.gen k i := by
  rw [←undoTranspose_start_action_shortCover D J h k i]
  exact D.act_left J (undoTranspose A) _

theorem columnMap_action_shortCover {P N : List (Edge d)} {f : Conj (transpose A) (transpose B)}
    (code : RowCode P N f) (rect : Rect (P++N))
    (D : Data (lab A)) (J : Data (lab B))
    (h : ShortCover w A) (g : ShortCover w B) (late : ∀ i ∈ P++N, w≤i.extra)
    {u v : Nat} (hu : Bounded (lab A) u) (hv : Bounded (lab B) v)
    (k : Nat) (i : Fin d) :
    D.act J (columnMap f hu hv) (D.gen k i)=
      J.gen k i + columnSum J k i P + -(columnSum J k i N) := by
  let D' : Data (op (lab (transpose A))) :=
    D.transport (reverseLetter (A:=A)) (fun a => ⟨reverseLetter a,rfl⟩) (fun _ => rfl)
  let J' : Data (op (lab (transpose B))) :=
    J.transport (reverseLetter (A:=B)) (fun a => ⟨reverseLetter a,rfl⟩) (fun _ => rfl)
  let ha : Bounded (lab (transpose A)) u := fun x => hu (reverseLetter x)
  let hb : Bounded (lab (transpose B)) v := fun x => hv (reverseLetter x)
  change D.act J (((undoTranspose A).flip.thenIso (f.reverse ha hb)).thenIso (undoTranspose B)) _ = _
  rw [D.act_comp J' J,Function.comp_apply,D.act_comp D' J',Function.comp_apply,
    undoTranspose_inv_action_shortCover D' D h,
    ExpansionCode.signed_reflected_action_shortCover code rect D' J' h.transpose g.transpose late ha hb,
    (J'.act_morphism J _).add,(J'.act_morphism J _).add,(J'.act_morphism J _).neg,
    undoTranspose_start_action_shortCover J' J g, J'.act_columnSum J _ P k i
      (fun x _ t => undoTranspose_start_action_shortCover J' J g t x.src),
    J'.act_columnSum J _ N k i (fun x _ t => undoTranspose_start_action_shortCover J' J g t x.src)]

theorem ExpansionCode.row_code_action_shortCover {P N : List (Edge d)} {f : Conj A B}
    (code : RowCode P N f) (D : Data (lab A)) (J : Data (lab B))
    (h : ShortCover w A) (g : ShortCover w B) (late : ∀ i ∈ P++N, w≤i.extra)
    (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i) = J.gen k i := by
  obtain ⟨Z,a,b,U,V,pu,pv,ca,cb,rfl⟩ := code
  let K := Classical.choice (ExpansionCode.nonempty_data ca D)
  have lu : ∀ i ∈ U, w≤i.extra := fun i hi => late i (List.mem_append_left _ (pu.mem_iff.mp hi))
  have lv : ∀ i ∈ V, w≤i.extra := fun i hi => late i (List.mem_append_right _ (pv.mem_iff.mp hi))
  rw [D.act_comp K J,Function.comp_apply,ExpansionCode.row_action_shortCover ca D K h lu k i,
    ←ExpansionCode.row_action_shortCover cb J K g lv k i]
  exact J.act_left K b _

theorem cancelledRow_action_shortCover {P N : List (Edge d)} {f : Conj A B}
    (code : CancelledRowCode P N f) (D : Data (lab A)) (J : Data (lab B))
    (h : ShortCover w A) (g : ShortCover w B) (late : ∀ i ∈ P++N, w≤i.extra)
    (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i)=J.gen k i := by
  obtain ⟨U,V,su,sv,_,_,c⟩ := code
  refine ExpansionCode.row_code_action_shortCover c D J h g ?_ k i
  intro i hi
  rcases List.mem_append.mp hi with a|b
  · exact late i (List.mem_append_left _ (su.subset a))
  · exact late i (List.mem_append_right _ (sv.subset b))

theorem cancelledColumn_action_shortCover {P N : List (Edge d)} {f : Conj A B}
    (code : CancelledColumnCode P N f) (rect : Rect (P++N))
    (D : Data (lab A)) (J : Data (lab B))
    (h : ShortCover w A) (g : ShortCover w B) (late : ∀ i ∈ P++N, w≤i.extra)
    (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i) =
      J.gen k i + columnSum J k i P + -(columnSum J k i N) := by
  obtain ⟨b,u,v,hu,hv,⟨U,V,subU,subV,_,eq,c⟩,rfl⟩ := code
  have sub : U++V ⊆ P++N := by
    intro x hx
    rcases List.mem_append.mp hx with l|r
    · exact List.mem_append_left _ (subU.subset l)
    · exact List.mem_append_right _ (subV.subset r)
  have rt : Rect (U++V) := fun x hx y hy => rect x (sub hx) y (sub hy)
  rw [columnMap_action_shortCover c rt D J h g (fun i hi => late i (sub hi)) hu hv,add_assoc,add_assoc]
  exact congrArg (fun x => J.gen k i+x) (signed_cancellation_group eq (columnTerm J k i))

theorem LongStep.prepared_short_eq (p : LongStep w s A B) (F : Family) (e : Fin d → Nat) (q : Nat)
    (j : Edge d) (hj : j.extra<w) : F.prepared s e q A j = F.prepared s e q B j := by
  have H := F.cancel s e q p.forget.same j
  rw [LongStep.short_eq p j hj,Int.sub_self] at H
  omega

theorem LongStep.code_action_shortCover (p : LongStep w s A B) (q : Nat)
    {f : Conj (F.prepared s e q A) (F.prepared s e q B)} (code : p.Code F e q f)
    (D : Data (lab (F.prepared s e q A))) (J : Data (lab (F.prepared s e q B)))
    (h : ShortCover w (F.prepared s e q A)) (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i)=stepEval p J.gen k i := by
  have g := h.same (fun j hj => LongStep.prepared_short_eq p F e q j hj)
  cases p with
  | left P N rect hs alg late =>
    refine cancelledRow_action_shortCover code D J h g ?_ k i
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with (h1|h1)|(h1|h1)
    · exact late i (List.mem_append_left _ h1)
    · obtain ⟨x,hx,z,_,_,rfl⟩ := memTimes h1
      have := late x (List.mem_append_right _ hx)
      unfold cat; dsimp; omega
    · exact late i (List.mem_append_right _ h1)
    · obtain ⟨x,hx,z,_,_,rfl⟩ := memTimes h1
      have := late x (List.mem_append_left _ hx)
      unfold cat; dsimp; omega
  | right P N rect hs alg late =>
    exact cancelledColumn_action_shortCover code rect D J h g late k i

/-- All actual prepared long-step codes have their claimed action as soon
as one start table has short-tiling cover. CutCover persists through
both row and reflected column branches without any loops or full exits. -/
theorem LongRoute.code_action_shortCover (r : LongRoute F w s e A C) (q : Nat)
    {f : Conj (F.prepared s e q A) (F.prepared s e q C)} (code : r.Code q f)
    (D : Data (lab (F.prepared s e q A))) (J : Data (lab (F.prepared s e q C)))
    (h : ShortCover w (F.prepared s e q A)) (a : Poly A) (k : Nat) (i : Fin d) :
    D.act J f (D.gen k i)=routeEval r J.gen k i := by
  induction r generalizing k i with
  | done hx =>
    change f = TilingIso.ident _ at code
    subst f
    exact D.act_ident_shortCover J h k i
  | @step A B C hx p l ih =>
    obtain ⟨f1,f2,c1,c2,rfl⟩ := code
    have pb := p.forget.poly a
    let K := Data.ofPoly (prepared_poly pb F s e q)
    rw [D.act_comp K J,Function.comp_apply,LongStep.code_action_shortCover p q c1 D K h]
    unfold routeEval
    exact K.act_stepEval J f2 K.gen (routeEval l J.gen)
      (ih c2 K J (h.same (fun j hj => LongStep.prepared_short_eq p F e q j hj)) pb) p k i

theorem LongRoute.loop_action_avoidingCover (r : LongRoute F w s e A A)
    (finite : Rectangle.Retiming.FiniteTable A) (ready : F.Ready s e A)
    (h : AvoidingShortCover w s A) (D : Data (lab A)) :
    ∃ (q : Nat) (prep : Conj A (F.prepared s e q A)) (U : List (Edge d))
      (g : Conj (F.prepared s e q A) (F.prepared s e q A)) (final : Conj A A),
      U.Perm (F.program s e q (List.finRange d)) ∧ Rectangle.ExpansionCode U prep ∧
      r.Code q g ∧ Protects w g ∧ final=(prep.thenIso g).thenIso prep.flip ∧
      (∀ k i, D.act D final (D.gen k i)=routeEval r D.gen k i) ∧
      (∀ p V, Tiled (lab A) V → PeriodicStarts p V → 0<p → p≤w → final.act V=V) ∧
      (∀ V, Tiled (lab A) V → ShortOnly w V →
        UsesOnly (fun i => i.src=s ∨ i.dst≠s) V → final.act V=V) := by
  obtain ⟨q,prep,U,g,final,perm,cp,code,hg,eqfinal,fix,relative⟩ := r.periodic_loop_code finite ready
  refine ⟨q,prep,U,g,final,perm,cp,code,hg,eqfinal,?_,fix,relative⟩
  let K := Classical.choice (ExpansionCode.nonempty_data cp D)
  have disjoint (i) (hi : i ∈ U) : ¬ (i.src=s ∨ i.dst≠s) := by
    have mem := F.member s e q ((perm.mem_iff).mp hi)
    exact fun h => h.elim mem.1 (fun n => n mem.2.1)
  have hc := h.prepared cp disjoint
  have row := (ExpansionCode.cover_action cp D K (K.cover_of_short hc)).2
  have inv (k : Nat) (i : Fin d) : K.act D prep.flip (K.gen k i)=D.gen k i := by
    rw [←row k i]
    exact D.act_left K prep _
  intro k i
  rw [eqfinal,D.act_comp K D,Function.comp_apply,D.act_comp K K,Function.comp_apply,row,
    LongRoute.code_action_shortCover r q code K K hc (poly_of_good ready.good finite)]
  exact K.act_routeEval D prep.flip K.gen D.gen inv r k i

/-- Two possibly different endpoint presentations: the common supplier
cutoff and actual named programs at both ends can be chosen to realize
the prescribed open-route action at physical time one. -/
theorem LongRoute.open_action_avoidingCover (r : LongRoute F w s e A C)
    (fa : Rectangle.Retiming.FiniteTable A) (ha : F.Ready s e A)
    (hc : F.Ready s e C)
    (h : AvoidingShortCover w s A) (D : Data (lab A)) (J : Data (lab C)) :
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
  refine ⟨n,fun q hq => ?_⟩
  obtain ⟨good,g,cg,hg⟩ := u q hq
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
  have disjoint (i) (hi : i ∈ U) : ¬ (i.src=s ∨ i.dst≠s) := by
    have mem := F.member s e q ((perm.mem_iff).mp hi)
    exact fun h => h.elim mem.1 (fun n => n mem.2.1)
  have hcK := h.prepared cp disjoint
  have hcL := hcK.protects hg
  have row := (ExpansionCode.cover_action cp D K (K.cover_of_short hcK)).2
  have rowC := (ExpansionCode.cover_action ct J L (L.cover_of_short hcL)).2
  have inv (k : Nat) (i : Fin d) : L.act J tail.flip (L.gen k i)=J.gen k i := by
    rw [←rowC k i]
    exact J.act_left L tail _
  refine ⟨prep,tail,U,V,g,_,perm,cp,permC,ct,cg,hg,rfl,?_,?_,?_⟩
  · intro k i
    rw [D.act_comp L J,Function.comp_apply,D.act_comp K L,Function.comp_apply,row,LongRoute.code_action_shortCover r q cg K L hcK a]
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


end
end SFTDimension.MergeRouteAction

#print axioms SFTDimension.MergeRouteAction.LongRoute.code_action_shortCover
#print axioms SFTDimension.MergeRouteAction.LongRoute.loop_action_avoidingCover

#print axioms SFTDimension.MergeRouteAction.LongRoute.open_action_avoidingCover
