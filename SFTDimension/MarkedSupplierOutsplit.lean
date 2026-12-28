import SFTDimension.WeightedPresentation
import SFTDimension.PositiveHub

/-! Same-cut plaque action of the *actual* positive
supplier outsplit. Uses only named start maps, not an arbitrary SSE. -/
namespace SFTDimension.MarkedSupplierOutsplit
open Rectangle MergeBoundary UnitPhase PrivateUnit MergeAction MergeRouteAction
open Bipartite PlaqueTransport PlaqueCounts PlaqueAction Dim PeriodicAction
open Classical
noncomputable section

variable {d : Nat} {α β : Type} {E : α → Edge d} {F : β → Edge d}
variable (h : Outsplit E F)

/-- Projection forgets no past information in the old presentation. -/
theorem inv_before {X Y : Starts β} {k : Int}
    (b : AgreeBefore X Y k) : AgreeBefore (h.inv X) (h.inv Y) k := by
  intro t ht a
  unfold Outsplit.inv
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,(b t ht z).mp hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,(b t ht z).mpr hz,rfl⟩

/-- Only the outgoing copy at the cut can influence a strictly earlier
lifted start. All earlier successor choices already belong to the past.
No assumption about unit lengths is made. -/
theorem act_before {X Y : Starts α} {k : Int} {a b : α}
    (tx : Tiled E X) (ty : Tiled E Y) (ax : X k a) (by' : Y k b)
    (past : AgreeBefore X Y k) (copy : h.copy a=h.copy b) :
    AgreeBefore (h.act X) (h.act Y) k := by
  have one {U V : Starts α} {x y : α}
      (tu : Tiled E U) (tv : Tiled E V) (xu : U k x) (yv : V k y)
      (pv : AgreeBefore U V k) (cv : h.copy x=h.copy y)
      (t : Int) (ht : t<k) (z : β) :
      h.act U t z → h.act V t z := by
    rintro ⟨hz,c,hc,dc⟩
    refine ⟨(pv t ht _).mp hz,?_⟩
    have le : t+(F z).len≤k := by
      rw [h.len]
      rcases tu.sep hz xu with e|e|e
      · omega
      · exact e
      · have := (E x).pos
        omega
    by_cases q : t+(F z).len=k
    · have eq : h.copy c=h.copy x := by
        have j := h.target tu (show h.act U t z from ⟨hz,c,hc,dc⟩) xu q
        exact dc.symm.trans j
      exact ⟨y,q.symm ▸ yv,dc.trans (eq.trans cv)⟩
    · exact ⟨c,(pv _ (by omega) _).mp hc,dc⟩
  intro t ht z
  exact ⟨one tx ty ax by' past copy t ht z,
    one ty tx by' ax (fun u hu v => (past u hu v).symm) copy.symm t ht z⟩

variable (D : Data E) (J : Data F)
abbrev blk := D.block J h.iso

theorem starts_act (x : Point D.graph) :
    starts (toSeq J.V J.N ((blk h D J).act x)) =
      h.act (starts (toSeq D.V D.N x)) := by
  exact privateIso_starts D.V D.N J.V J.N h.iso D.bound J.bound D.extra J.extra x

theorem starts_inv (y : Point J.graph) :
    starts (toSeq D.V D.N ((blk h D J).inv y)) =
      h.inv (starts (toSeq J.V J.N y)) := by
  exact privateIso_starts J.V J.N D.V D.N h.iso.flip J.bound D.bound J.extra D.extra y

theorem lift_start (x : Point D.graph) {k : Int} {a : α}
    (ha : starts (toSeq D.V D.N x) k a) :
    ∃ b, starts (toSeq J.V J.N ((blk h D J).act x)) k b ∧ h.proj b=a := by
  rw [starts_act]
  exact h.lift_start (starts_tiled _) ha

theorem old_start (y : Point J.graph) {k : Int} {b : β}
    (hb : starts (toSeq J.V J.N y) k b) :
    starts (toSeq D.V D.N ((blk h D J).inv y)) k (h.proj b) := by
  rw [starts_inv]
  exact ⟨b,hb,rfl⟩

theorem cut_src (x : Point D.graph) {k : Int} {a : α}
    (ha : starts (toSeq D.V D.N x) k a) :
    (((blk h D J).act x).word k).src=J.V.name (.orig (h.copy a)) := by
  obtain ⟨b,hb,p⟩ := lift_start h D J x ha
  rw [starts_vertex J.V J.N _ hb,h.src,p]

/-- At the same physical time k the branch is indexed by the copy,
not by the entire successor alphabet or by a shifted time coordinate. -/
theorem cut_before_iff (x y : Point D.graph) {k : Int} {a b : α}
    (ha : starts (toSeq D.V D.N x) k a)
    (hb : starts (toSeq D.V D.N y) k b) :
    Past ((blk h D J).act x) k ((blk h D J).act y) ↔
      Past x k y ∧ h.copy a=h.copy b := by
  constructor
  · intro hp
    have copy : h.copy a=h.copy b := by
      have e := past_src hp
      rw [cut_src h D J x ha,cut_src h D J y hb,J.V.name_eq_iff] at e
      exact Vertex.orig.inj e
    have q := (private_before_iff J.V J.N _ _ k).mpr hp
    rw [starts_act,starts_act] at q
    have old := inv_before h q
    rw [h.left (starts_tiled _),h.left (starts_tiled _)] at old
    exact ⟨(private_before_iff D.V D.N _ _ k).mp old,copy⟩
  · rintro ⟨p,c⟩
    apply (private_before_iff J.V J.N _ _ k).mp
    rw [starts_act,starts_act]
    exact act_before h (starts_tiled _) (starts_tiled _) ha hb
      ((private_before_iff D.V D.N _ _ k).mpr p) c

/-- Splice whole unit points at precisely the old original vertex. -/
def splice {n : Nat} {A : Mat n n} (x z : Point A) (k : Int)
    (q : (x.word k).src=(z.word k).src) : Point A where
  word t := if t<k then x.word t else z.word t
  next t := by
    by_cases ht : t<k
    · rw [if_pos ht]
      by_cases hu : t+1<k
      · rw [if_pos hu]
        exact x.next _
      · rw [if_neg hu,show t+1=k by omega,←q,←show t+1=k by omega]
        exact x.next _
    · rw [if_neg ht,if_neg (by omega)]
      exact z.next _

theorem splice_past {n : Nat} {A : Mat n n} (x z : Point A) (k : Int) (q) :
    Past x k (splice x z k q) := fun t ht => by simp [splice,ht]

theorem splice_at {n : Nat} {A : Mat n n} (x z : Point A) (k : Int) (q) :
    (splice x z k q).word k=z.word k := by simp [splice]

variable (p : Fin d → Fin d)
variable (proj_src : ∀ b : β, (E (h.proj b)).src=p ((F b).src))
variable (copy_parent : ∀ a : α, p (h.copy a)=(E a).src)

include proj_src in
/-- Build a branch by using an actual fine cut witness, projecting it,
and retaining the prescribed old past. The existence of a departure
letter with that copy alone would not ensure an infinite continuation. -/
theorem branch_exists (cover : J.CutCover) (x : Point D.graph)
    {k : Nat} {a : α} (ha : starts (toSeq D.V D.N x) k a)
    (j : Fin d) (hj : p j=(E a).src) :
    ∃ (y : Point D.graph) (b : α),
      Past x k y ∧ starts (toSeq D.V D.N y) k b ∧ h.copy b=j := by
  obtain ⟨z,c,hc,sc⟩ := cover k j
  let w := (blk h D J).inv z
  have hstart : starts (toSeq D.V D.N w) k (h.proj c) := old_start h D J z hc
  have he : (x.word k).src=(w.word k).src := by
    rw [starts_vertex D.V D.N x ha,starts_vertex D.V D.N w hstart,proj_src,sc,hj]
  let y := splice x w k he
  refine ⟨y,h.proj c,splice_past _ _ _ _,?_,(h.src c).symm.trans sc⟩
  change phase D.V D.N (y.word k)=first E (h.proj c)
  rw [splice_at]
  exact hstart

def fibre (i : Fin d) := (List.finRange d).filter (fun j => decide (p j=i))

theorem fibre_mem (i j : Fin d) : j∈fibre p i ↔ p j=i := by
  simp [fibre]

def FibrePoint (cover : J.CutCover) (x : Point D.graph)
    {k : Nat} {a : α} (ha : starts (toSeq D.V D.N x) k a)
    (j : {j // j∈fibre p (E a).src}) :
    Point D.graph := Classical.choose
      (branch_exists h D J p proj_src cover x ha j.val ((fibre_mem p _ _).mp j.property))

theorem fibrePoint_spec (cover : J.CutCover) (x : Point D.graph)
    {k : Nat} {a : α} (ha : starts (toSeq D.V D.N x) k a)
    (j : {j // j∈fibre p (E a).src}) :
    ∃ b, Past x k (FibrePoint h D J p proj_src cover x ha j) ∧
      starts (toSeq D.V D.N (FibrePoint h D J p proj_src cover x ha j)) k b ∧
      h.copy b=j.val := Classical.choose_spec (branch_exists h D J p proj_src cover x ha j.val ((fibre_mem p _ _).mp j.property))

def FibreBranch (cover : J.CutCover) (x : Point D.graph)
    {k : Nat} {a : α} (ha : starts (toSeq D.V D.N x) k a)
    (j : {j // j∈fibre p (E a).src}) : Plaque J.graph k :=
  cut ((blk h D J).act (FibrePoint h D J p proj_src cover x ha j)) k

theorem fibreBranch_vertex (cover : J.CutCover) (x : Point D.graph)
    {k : Nat} {a : α} (ha : starts (toSeq D.V D.N x) k a)
    (j : {j // j∈fibre p (E a).src}) :
    vertex (FibreBranch h D J p proj_src cover x ha j)=J.V.name (.orig j.val) := by
  obtain ⟨b,_,hb,he⟩ := fibrePoint_spec h D J p proj_src cover x ha j
  unfold FibreBranch
  rw [vertex_cut,cut_src h D J _ hb,he]

def fibreBranches (cover : J.CutCover) (x : Point D.graph)
    {k : Nat} {a : α} (ha : starts (toSeq D.V D.N x) k a) :=
  (fibre p (E a).src).attach.map (FibreBranch h D J p proj_src cover x ha)

theorem finRange_nodup (d : Nat) : (List.finRange d).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro x y _ _ h e
  have q := congrArg Fin.val e
  simp only [List.getElem_finRange, Fin.val_cast] at q
  omega

theorem fibreBranches_nd (cover : J.CutCover) (x : Point D.graph)
    {k : Nat} {a : α} (ha : starts (toSeq D.V D.N x) k a) :
    (fibreBranches h D J p proj_src cover x ha).Nodup := by
  unfold fibreBranches
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ (attach_nd ((finRange_nodup d).filter _))
  intro j l ne eq
  apply ne
  apply Subtype.ext
  have e := congrArg vertex eq
  rw [fibreBranch_vertex,fibreBranch_vertex,J.V.name_eq_iff] at e
  exact Vertex.orig.inj e

/-- An old start at cut k survives under the split inverse/forward;
this also excludes a long fine phase straddling a purported old cut. -/
theorem start_of_past {x y : Point D.graph} {k : Int} {a : α}
    (ha : starts (toSeq D.V D.N x) k a) (past : Past x k y) :
    ∃ b, starts (toSeq D.V D.N y) k b ∧ (E b).src=(E a).src := by
  let q := phase D.V D.N (y.word k)
  have he : D.V.name (src q)=D.V.name (.orig (E a).src) := by
    rw [←unit_src,arrow_phase,←past_src past,starts_vertex D.V D.N _ ha]
  have hs := (orig_src_iff _ _).mp ((D.V.name_eq_iff _ _).mp he).symm
  exact ⟨q.letter,Phase.ext rfl hs.1,hs.2.symm⟩

include copy_parent in
theorem fibreBranches_cover (cover : J.CutCover) (x : Point D.graph)
    {k : Nat} {a : α} (ha : starts (toSeq D.V D.N x) k a)
    (z : Point J.graph) :
    Union (fibreBranches h D J p proj_src cover x ha) z ↔ Past x k ((blk h D J).inv z) := by
  let y := (blk h D J).inv z
  constructor
  · intro hm
    obtain ⟨j,_,he⟩ := List.mem_map.mp hm
    obtain ⟨b,hp,hb,hc⟩ := fibrePoint_spec h D J p proj_src cover x ha j
    let w := FibrePoint h D J p proj_src cover x ha j
    have fp : Past ((blk h D J).act w) k ((blk h D J).act y) := by
      rw [show (blk h D J).act y=z from (blk h D J).right z]
      exact cut_eq.mp he
    have o := (private_before_iff J.V J.N _ _ k).mpr fp
    rw [starts_act,starts_act] at o
    have old := inv_before h o
    rw [h.left (starts_tiled _),h.left (starts_tiled _)] at old
    exact hp.trans ((private_before_iff D.V D.N _ _ k).mp old)
  · intro hp
    obtain ⟨b,hb,hs⟩ := start_of_past D ha hp
    let j : {j // j∈fibre p (E a).src} :=
      ⟨h.copy b,(fibre_mem p _ _).mpr ((copy_parent b).trans hs)⟩
    obtain ⟨c,hq,hc,cp⟩ := fibrePoint_spec h D J p proj_src cover x ha j
    refine List.mem_map.mpr ⟨j,List.mem_attach _ _,?_⟩
    unfold FibreBranch
    apply cut_eq.mpr
    rw [←show (blk h D J).act y=z from (blk h D J).right z]
    exact (cut_before_iff h D J _ _ hc hb).mpr ⟨hq.symm.trans hp,cp⟩

theorem weight_map_sum {n : Nat} {A : Mat n n} {γ : Type} {k : Nat}
    (f : γ → Plaque A k) (L : List γ) :
    weight (L.map f)=(L.map (fun x => stage A k (unitVec (vertex (f x))))).sum := by
  induction L with
  | nil => rw [List.map_nil,weight_nil]; rfl
  | cons a l ih => rw [List.map_cons,List.map_cons,List.sum_cons,weight_cons,ih]

include proj_src copy_parent in
/-- Exact row of the dimension action on any coarse vertex with an
actual old cut. The sum has one summand per *fine vertex*, not per
departure name. -/
theorem split_action_at (cover : J.CutCover) (x : Point D.graph)
    {k : Nat} {a : α} (ha : starts (toSeq D.V D.N x) k a) :
    D.act J h.iso (D.gen k (E a).src)=( (fibre p (E a).src).map (J.gen k)).sum := by
  have e := count_image (blk h D J) k x
    (fibreBranches_nd h D J p proj_src cover x ha)
    (fibreBranches_cover h D J p proj_src copy_parent cover x ha)
  rw [starts_vertex D.V D.N _ ha] at e
  change D.act J h.iso (D.gen k (E a).src)=_ at e
  rw [e]
  unfold fibreBranches
  rw [weight_map_sum]
  have eq : (fun j => stage J.graph k (unitVec
      (vertex (FibreBranch h D J p proj_src cover x ha j)))) =
      (fun j => J.gen k j.val) := funext (fun j => by rw [fibreBranch_vertex]; rfl)
  rw [eq]
  change ((fibre p (E a).src).attach.map ((J.gen k) ∘ Subtype.val)).sum = _
  rw [←List.map_map,List.attach_map_subtype_val]

/-- A coarse vertex with no outgoing name has zero generator. This is
stronger than just absence of a two-sided point through it. -/
theorem no_departure_zero (i : Fin d)
    (none : ∀ a : α, (E a).src≠i) (k : Nat) : D.gen k i=0 := by
  unfold Data.gen Data.graph
  rw [PrivateUnit.original_stage]
  have z (j : Fin D.N.size) :
      ¬((D.N.read j).offset=0 ∧ i=(E (D.N.read j).letter).src) :=
    fun h => none _ h.2.symm
  simp only [z,if_false]
  induction List.finRange D.N.size with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    have he := stage_add (A:=D.graph) 0 (fun _ => 0) (fun _ => 0)
    simp only [Int.add_zero,stage_zero] at he
    exact he.symm

include proj_src copy_parent in
theorem split_action (cover : J.CutCover) (k : Nat) (i : Fin d) :
    D.act J h.iso (D.gen k i)=((fibre p i).map (J.gen k)).sum := by
  by_cases q : ∃ j, p j=i
  · obtain ⟨j,hj⟩ := q
    obtain ⟨z,c,hc,sc⟩ := cover k j
    let x := (blk h D J).inv z
    have old := old_start h D J z hc
    have src : (E (h.proj c)).src=i := (proj_src c).trans (by rw [sc,hj])
    simpa only [src] using split_action_at h D J p proj_src copy_parent cover x old
  · have no : ∀ a : α, (E a).src≠i := fun a eq => q ⟨h.copy a,(copy_parent a).trans eq⟩
    rw [no_departure_zero D i no k,(D.act_morphism J h.iso).zero]
    have empty : fibre p i=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      exact q ⟨j,(fibre_mem p _ _).mp hj⟩
    rw [empty,List.map_nil,List.sum_nil]

open Rectangle.Positive in
/-- Specialize to the exact named split produced by Split.split. -/
theorem actual_split_action (R : Counts d) {n : Nat}
    (bnd : Bounded (lab (Rectangle.Positive.Split.coarse p R)) n)
    (X : Data (lab (Rectangle.Positive.Split.coarse p R)))
    (Y : Data (lab (Rectangle.Positive.Split.fine p R))) (c : Y.CutCover)
    (k : Nat) (i : Fin d) :
    X.act Y (Rectangle.Positive.Split.split p R bnd).iso (X.gen k i)=
      ((fibre p i).map (Y.gen k)).sum := by
  let f := Rectangle.Positive.Split.split p R bnd
  have pr : ∀ b, (lab (Rectangle.Positive.Split.coarse p R) (f.proj b)).src=
      p ((lab (Rectangle.Positive.Split.fine p R) b).src) :=
    fun b => congrArg Edge.src (Rectangle.Positive.Split.projection p R b).choose_spec.1
  have cp : ∀ a, p (f.copy a)=(lab (Rectangle.Positive.Split.coarse p R) a).src :=
    fun a => (Rectangle.Positive.Split.tag_ok p R a).1
  exact split_action f X Y p pr cp c k i

#print axioms actual_split_action
end
end SFTDimension.MarkedSupplierOutsplit
