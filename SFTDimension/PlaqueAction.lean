import SFTDimension.PlaqueCounts

/-! A tracked traversal transports finite disjoint plaque unions and its
actual effect on their classes is the algebraic ordered dimension action.
In particular the dimension action is independent of the traversal. -/
namespace SFTDimension.PlaqueAction
open Bipartite PlaqueTransport PlaqueCounts Dim PeriodicAction
noncomputable section
open Classical
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

variable (rs : R.thenM S=A) (sr : S.thenM R=B)

/-- The S-half of the actual boundary letter ends at the original cut. -/
theorem forward_boundary (x : Point A) (k : Int) :
    (unpack rs (x.word (k-1))).right.dst=(x.word k).src := by
  rw [(fields rs _).2,x.next,show k-1+1=k by omega]

/-- The R-half of the old edge at k ends at the cut of the new point. -/
theorem backward_boundary (y : Point B) (k : Int) :
    (unpack rs (((elementary rs sr).inv y).word k)).left.dst=(y.word k).src := by
  rw [(inverse_halves rs sr y k).1,(fields sr _).2,y.next,show k-1+1=k by omega]

variable {k : Nat}

def forwardTile (p : Plaque A k) (a : {a // a ∈ liveOut R B (vertex p)}) : Tile S R :=
  ⟨(unpack rs ((sample p).word ((k:Int)-1))).right,a.val,
    (forward_boundary rs (sample p) k).trans (liveOut_mem.mp a.property).1.symm⟩

theorem forward_src (p : Plaque A k) (a : {a // a ∈ liveOut R B (vertex p)}) :
    (pack sr (forwardTile rs p a)).src = ((Bipartite.slide rs sr (sample p)).word ((k:Int)-1)).src := by
  change (unpack rs ((sample p).word ((k:Int)-1))).right.src = _
  rw [←(fields sr _).1,(slide_halves rs sr _ _).1]

def forwardPoint (p : Plaque A k) (a : {a // a ∈ liveOut R B (vertex p)}) : Point B :=
  appendArrow (Bipartite.slide rs sr (sample p)) ((k:Int)-1) (pack sr (forwardTile rs p a))
    (forward_src rs sr p a) (liveOut_mem.mp a.property).2

def forwardBranch (p : Plaque A k) (a : {a // a ∈ liveOut R B (vertex p)}) : Plaque B k :=
  cut (forwardPoint rs sr p a) k

theorem forward_at (p : Plaque A k) (a : {a // a ∈ liveOut R B (vertex p)}) :
    (unpack sr ((forwardPoint rs sr p a).word ((k:Int)-1))).right=a.val := by
  rw [forwardPoint,append_at,unpack_pack]; rfl

theorem forward_vertex (p : Plaque A k) (a : {a // a ∈ liveOut R B (vertex p)}) :
    vertex (forwardBranch rs sr p a)=a.val.dst := by
  rw [forwardBranch,vertex_cut,←forward_boundary sr (forwardPoint rs sr p a) k,forward_at]

theorem forward_past (p : Plaque A k) (a : {a // a ∈ liveOut R B (vertex p)}) :
    Past (sample p) k ((elementary rs sr).inv (forwardPoint rs sr p a)) := by
  apply (elementary_plaque rs sr _ _ _).mpr
  refine ⟨append_past _ _ _ _ _,?_⟩
  rw [forwardPoint,append_at,unpack_pack]; rfl

def forwardBranches (p : Plaque A k) : List (Plaque B k) :=
  (liveOut R B (vertex p)).attach.map (forwardBranch rs sr p)

theorem forward_nd (p : Plaque A k) : (forwardBranches rs sr p).Nodup := by
  unfold forwardBranches
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ (attach_nd (liveOut_nodup R B (vertex p)))
  intro a b neq h
  apply neq
  apply Subtype.ext
  have p := cut_eq.mp h
  have eq := congrArg (fun w => (unpack sr w).right) (p ((k:Int)-1) (by omega))
  dsimp only at eq
  rw [forward_at,forward_at] at eq
  exact eq.symm

theorem inverse_past_exact {y z : Point B} {t : Int} (h : Past y t z) :
    Past ((elementary rs sr).inv y) t ((elementary rs sr).inv z) := by
  intro i hi
  have a := inverse_halves rs sr z i
  have b := inverse_halves rs sr y i
  have eq := tile_ext _ _ (a.1.trans ((congrArg (fun w => (unpack sr w).right) (h (i-1) (by omega))).trans b.1.symm))
    (a.2.trans ((congrArg (fun w => (unpack sr w).left) (h i hi)).trans b.2.symm))
  exact (pack_unpack rs _).symm.trans ((congrArg (pack rs) eq).trans (pack_unpack rs _))

theorem forward_cover (p : Plaque A k) (y : Point B) :
    Union (forwardBranches rs sr p) y ↔ cut ((elementary rs sr).inv y) k = p := by
  constructor
  · intro hm
    obtain ⟨a,_,eq⟩ := List.mem_map.mp hm
    have g : Past (sample p) k ((elementary rs sr).inv y) :=
      (forward_past rs sr p a).trans (inverse_past_exact rs sr (cut_eq.mp eq))
    exact (cut_eq.mpr g).symm.trans (sample_spec p)
  · intro eq
    have h : Past (sample p) k ((elementary rs sr).inv y) := cut_eq.mp ((sample_spec p).trans eq.symm)
    have hb := (elementary_plaque rs sr (sample p) k y).mp h
    let a : {a // a ∈ liveOut R B (vertex p)} := ⟨(unpack sr (y.word ((k:Int)-1))).right,
      liveOut_mem.mpr ⟨plaque_boundary_source rs sr _ _ _ h,by rw [(fields sr _).2]; exact point_target_future y _⟩⟩
    refine List.mem_map.mpr ⟨a,List.mem_attach _ _,?_⟩
    apply cut_eq.mpr
    change Past (forwardPoint rs sr p a) (↑k) y
    rw [show (↑k:Int) = ↑k-1+1 by omega]
    apply extend_past_unique
    · exact (append_past _ _ _ _ _).symm.trans hb.1
    · rw [forwardPoint,append_at,←pack_unpack sr (y.word ((k:Int)-1))]
      apply congrArg (pack sr)
      apply tile_ext
      · exact hb.2.symm
      · rfl

theorem forward_weight (p : Plaque A k) (h : SE A B R S 1) :
    weight (forwardBranches rs sr p)=map R h.forward (weight [p]) := by
  have e : (forwardBranches rs sr p).map vertex = (liveOut R B (vertex p)).map Arrow.dst := by
    unfold forwardBranches
    rw [List.map_map]
    have he : vertex ∘ forwardBranch rs sr p = Arrow.dst ∘ Subtype.val := funext (forward_vertex rs sr p)
    rw [he,←List.map_map,List.attach_map_subtype_val]
  rw [weight,e,liveOut_weight,weight_single,map_stage]

/-- The inverse slide fixes the old past and the remaining R-half at the
next cut; the S-half can vary. The forward and backward image cuts differ
by exactly one time unit. -/
theorem backward_plaque (y : Point B) (t : Int) (x : Point A) :
    Past y t ((elementary rs sr).act x) ↔
      Past ((elementary rs sr).inv y) t x ∧
      (unpack rs (x.word t)).left = (unpack rs (((elementary rs sr).inv y).word t)).left := by
  constructor
  · intro h
    have g := inverse_past_exact rs sr h
    rw [(elementary rs sr).left] at g
    refine ⟨g,?_⟩
    have he := (slide_halves rs sr x (t-1)).2
    change (unpack sr (((elementary rs sr).act x).word (t-1))).right = _ at he
    rw [h _ (by omega),show t-1+1=t by omega] at he
    exact he.symm.trans (inverse_halves rs sr y t).1.symm
  · rintro ⟨p,h⟩
    have yy := (elementary rs sr).right y
    intro i hi
    have a := slide_halves rs sr x i
    have b := slide_halves rs sr ((elementary rs sr).inv y) i
    change _ = _ ∧ _ = _ at b
    have eq : Bipartite.slide rs sr ((elementary rs sr).inv y) = y := yy
    rw [eq] at b
    have he₂ : (unpack rs (x.word (i+1))).left = (unpack rs (((elementary rs sr).inv y).word (i+1))).left := by
      by_cases last : i+1=t
      · rw [last]; exact h
      · rw [p _ (by omega)]
    have he := tile_ext _ _ (a.1.trans ((congrArg (fun w => (unpack rs w).right) (p i hi)).trans b.1.symm))
      (a.2.trans (he₂.trans b.2.symm))
    exact (pack_unpack sr _).symm.trans ((congrArg (pack sr) he).trans (pack_unpack sr _))

def backwardTile (p : Plaque B k) (a : {a // a ∈ liveOut S A (vertex p)}) : Tile R S :=
  ⟨(unpack rs (((elementary rs sr).inv (sample p)).word k)).left,a.val,
    (backward_boundary rs sr (sample p) k).trans (liveOut_mem.mp a.property).1.symm⟩

theorem backward_src (p : Plaque B k) (a : {a // a ∈ liveOut S A (vertex p)}) :
    (pack rs (backwardTile rs sr p a)).src = (((elementary rs sr).inv (sample p)).word k).src := by
  exact (fields rs _).1

def backwardPoint (p : Plaque B k) (a : {a // a ∈ liveOut S A (vertex p)}) : Point A :=
  appendArrow ((elementary rs sr).inv (sample p)) k (pack rs (backwardTile rs sr p a))
    (backward_src rs sr p a) (liveOut_mem.mp a.property).2

def backwardBranch (p : Plaque B k) (a : {a // a ∈ liveOut S A (vertex p)}) : Plaque A (k+1) :=
  cut (backwardPoint rs sr p a) (k+1)

theorem backward_at (p : Plaque B k) (a : {a // a ∈ liveOut S A (vertex p)}) :
    (unpack rs ((backwardPoint rs sr p a).word k)).right=a.val := by
  rw [backwardPoint,append_at,unpack_pack]; rfl

theorem backward_vertex (p : Plaque B k) (a : {a // a ∈ liveOut S A (vertex p)}) :
    vertex (backwardBranch rs sr p a)=a.val.dst := by
  rw [backwardBranch,vertex_cut]
  change ((backwardPoint rs sr p a).word ((k:Int)+1)).src = _
  rw [←(backwardPoint rs sr p a).next k,←(fields rs _).2,backward_at]

theorem backward_past (p : Plaque B k) (a : {a // a ∈ liveOut S A (vertex p)}) :
    Past (sample p) k ((elementary rs sr).act (backwardPoint rs sr p a)) := by
  apply (backward_plaque rs sr _ _ _).mpr
  refine ⟨append_past _ _ _ _ _,?_⟩
  rw [backwardPoint,append_at,unpack_pack]; rfl

def backwardBranches (p : Plaque B k) : List (Plaque A (k+1)) :=
  (liveOut S A (vertex p)).attach.map (backwardBranch rs sr p)

theorem backward_nd (p : Plaque B k) : (backwardBranches rs sr p).Nodup := by
  unfold backwardBranches
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ (attach_nd (liveOut_nodup S A (vertex p)))
  intro a b neq h
  apply neq
  apply Subtype.ext
  have p := cut_eq.mp h
  have eq := congrArg (fun w => (unpack rs w).right) (p k (by omega))
  dsimp only at eq
  rw [backward_at,backward_at] at eq
  exact eq.symm

theorem output_past_exact {x z : Point A} {t : Int} (h : Past x (t+1) z) :
    Past ((elementary rs sr).act x) t ((elementary rs sr).act z) := by
  intro i hi
  change (Bipartite.slide rs sr z).word i = (Bipartite.slide rs sr x).word i
  simp only [Bipartite.slide,h i (by omega),h (i+1) (by omega)]

theorem backward_cover (p : Plaque B k) (x : Point A) :
    Union (backwardBranches rs sr p) x ↔ cut ((elementary rs sr).act x) k = p := by
  constructor
  · intro hm
    obtain ⟨a,_,eq⟩ := List.mem_map.mp hm
    have h : Past (backwardPoint rs sr p a) (↑k+1) x := cut_eq.mp eq
    have g := (backward_past rs sr p a).trans (output_past_exact rs sr h)
    exact (cut_eq.mpr g).symm.trans (sample_spec p)
  · intro eq
    have h : Past (sample p) k ((elementary rs sr).act x) := cut_eq.mp ((sample_spec p).trans eq.symm)
    have hb := (backward_plaque rs sr (sample p) k x).mp h
    let a : {a // a ∈ liveOut S A (vertex p)} := ⟨(unpack rs (x.word k)).right,
      liveOut_mem.mpr ⟨by rw [←(unpack rs _).ok,hb.2,backward_boundary]; rfl,
        by rw [(fields rs _).2]; exact point_target_future x _⟩⟩
    refine List.mem_map.mpr ⟨a,List.mem_attach _ _,?_⟩
    apply cut_eq.mpr
    change Past (backwardPoint rs sr p a) (↑k+1) x
    apply extend_past_unique
    · exact (append_past _ _ _ _ _).symm.trans hb.1
    · rw [backwardPoint,append_at,←pack_unpack rs (x.word k)]
      apply congrArg (pack rs)
      apply tile_ext
      · exact hb.2.symm
      · rfl

theorem backward_weight (p : Plaque B k) (h : SE A B R S 1) :
    weight (backwardBranches rs sr p)=(delay ∘ map S h.backward) (weight [p]) := by
  have e : (backwardBranches rs sr p).map vertex = (liveOut S A (vertex p)).map Arrow.dst := by
    unfold backwardBranches
    rw [List.map_map]
    have he : vertex ∘ backwardBranch rs sr p = Arrow.dst ∘ Subtype.val := funext (backward_vertex rs sr p)
    rw [he,←List.map_map,List.attach_map_subtype_val]
  rw [weight,e,liveOut_weight,weight_single,Function.comp_apply,map_stage,delay_stage]


/-- Combining the disjoint branches for each input plaque. -/
theorem image_nd {l t : Nat} {xs : List (Plaque A l)} (nd : xs.Nodup)
    (branches : Plaque A l → List (Plaque B t)) (f : Point B → Point A)
    (branch_nd : ∀ p, (branches p).Nodup)
    (branch_cover : ∀ p y, Union (branches p) y ↔ cut (f y) l = p) :
    (xs.flatMap branches).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro p _; exact branch_nd p
  · refine List.Pairwise.imp ?_ nd
    intro p q ne x hx y hy eq
    subst y
    apply ne
    let z := sample x
    have hp : Union (branches p) z := by simpa only [PlaqueCounts.Union,z,sample_spec] using hx
    have hq : Union (branches q) z := by simpa only [PlaqueCounts.Union,z,sample_spec] using hy
    exact ((branch_cover p z).mp hp).symm.trans ((branch_cover q z).mp hq)

theorem image_cover {l t : Nat} (xs : List (Plaque A l))
    (branches : Plaque A l → List (Plaque B t)) (f : Point B → Point A)
    (branch_cover : ∀ p y, Union (branches p) y ↔ cut (f y) l = p) (y : Point B) :
    Union (xs.flatMap branches) y ↔ Union xs (f y) := by
  unfold PlaqueCounts.Union
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,e⟩
    exact ((branch_cover p y).mp e).symm ▸ hp
  · intro h
    exact ⟨_,h,(branch_cover _ y).mpr rfl⟩

theorem image_weight {l t : Nat} (xs : List (Plaque A l))
    (branches : Plaque A l → List (Plaque B t)) {u : Dim A → Dim B} (hu : Morphism u)
    (branch_weight : ∀ p, weight (branches p) = u (weight [p])) :
    weight (xs.flatMap branches)=u (weight xs) := by
  induction xs with
  | nil => rw [List.flatMap_nil,weight_nil,weight_nil,hu.zero]
  | cons p xs ih =>
    rw [List.flatMap_cons,weight_append,branch_weight,ih,weight_single,weight_cons,hu.add]

/-- The actual map carries every finite disjoint named union to such a
union with exactly the proposed dimension count. -/
def Transports (u : Dim A → Dim B) (F : BlockIso A B) : Prop :=
  ∀ (k : Nat) (l : List (Plaque A k)), l.Nodup →
    ∃ (t : Nat) (m : List (Plaque B t)), m.Nodup ∧
      (∀ y, Union m y ↔ Union l (F.inv y)) ∧ weight m=u (weight l)

theorem transport_id (A : Mat d d) : Transports id (BlockIso.ident A) := by
  intro k l nd
  exact ⟨k,l,nd,fun _ => Iff.rfl,rfl⟩

theorem transport_forward (h : SE A B R S 1) : Transports (map R h.forward) (PeriodicAction.slide h) := by
  let rs : R.thenM S=A := Mat.ext (funext h.rs)
  let sr : S.thenM R=B := Mat.ext (funext h.sr)
  intro k l nd
  have hw : Morphism (map R h.forward) := (SE.iso (k:=0) (l:=1) h).forward
  exact ⟨k,l.flatMap (forwardBranches rs sr),image_nd nd _ _ (forward_nd rs sr) (forward_cover rs sr),
    image_cover l _ _ (forward_cover rs sr),image_weight l _ hw (fun p => forward_weight rs sr p h)⟩

theorem transport_backward (h : SE A B R S 1) : Transports (delay ∘ map S h.backward) (PeriodicAction.slide h).flip := by
  let rs : R.thenM S=A := Mat.ext (funext h.rs)
  let sr : S.thenM R=B := Mat.ext (funext h.sr)
  intro k l nd
  have hw : Morphism (delay ∘ map S h.backward) := (SE.iso (k:=0) (l:=1) h).backward
  exact ⟨k+1,l.flatMap (backwardBranches rs sr),image_nd nd _ _ (backward_nd rs sr) (backward_cover rs sr),
    image_cover l _ _ (backward_cover rs sr),image_weight l _ hw (fun p => backward_weight rs sr p h)⟩

theorem Transports.comp {r : Nat} {C : Mat r r} {u : Dim A → Dim B} {v : Dim B → Dim C}
    {F : BlockIso A B} {G : BlockIso B C} (h : Transports u F) (g : Transports v G) :
    Transports (v ∘ u) (F.thenIso G) := by
  intro k l nd
  obtain ⟨t,m,md,e,eq⟩ := h k l nd
  obtain ⟨s,n,nn,f,w⟩ := g t m md
  refine ⟨s,n,nn,fun y => (f y).trans (e (G.inv y)),?_⟩
  rw [w,eq]; rfl

theorem traversal_transports {u : Dim A → Dim B} {F : BlockIso A B} (h : Traversal A B u F) : Transports u F := by
  induction h with
  | nil A => exact transport_id A
  | edge h => exact transport_forward h
  | back h => exact transport_backward h
  | append _ _ ih jh => exact ih.comp jh

theorem inverse_ext {F G : BlockIso A B} (e : F.act=G.act) : F.inv=G.inv := by
  funext y
  exact (congrArg F.inv (G.right y).symm).trans
    ((congrArg F.inv (congrFun e (G.inv y)).symm).trans (F.left _))

/-- The canonical action on the stationary ordered dimension group is
intrinsically determined by the actual point map of a named traversal,
for arbitrary finite nonnegative matrices (including empty shifts). -/
theorem tracks_unique {u v : Dim A → Dim B} {f : Point A → Point B}
    (a : Tracks u f) (b : Tracks v f) : u=v := by
  obtain ⟨F,p,e⟩ := a
  obtain ⟨G,q,g⟩ := b
  have he : F.inv=G.inv := inverse_ext (e.trans g.symm)
  obtain ⟨U,hu,_⟩ := p.reverse_pair
  obtain ⟨V,hv,_⟩ := q.reverse_pair
  apply generated_by_points (hu ▸ U.forward) (hv ▸ V.forward)
  intro k x
  obtain ⟨r,l,ln,lc,lw⟩ := traversal_transports p k [cut x k] (by simp)
  obtain ⟨t,m,mn,mc,mw⟩ := traversal_transports q k [cut x k] (by simp)
  have w := union_weight_unique ln mn (fun y => (lc y).trans (by rw [he]; exact (mc y).symm))
  rw [lw,mw,weight_single,vertex_cut] at w
  exact w

/-- All block conjugacies therefore have a unique ordered dimension action,
without a choice of defining local rule or decomposition influencing it. -/
theorem canonical_exists_unique (F : BlockIso A B) :
    ∃ u : Dim A → Dim B, Tracks u F.act ∧ ∀ v, Tracks v F.act → v=u := by
  obtain ⟨U,t⟩ := TrackedWindows.all_traversal F
  exact ⟨U.act,t,fun v q => tracks_unique q t⟩

def canonical (F : BlockIso A B) : Dim A → Dim B :=
  Classical.choose (canonical_exists_unique F)

theorem canonical_tracks (F : BlockIso A B) : Tracks (canonical F) F.act :=
  (Classical.choose_spec (canonical_exists_unique F)).1

theorem canonical_eq {u : Dim A → Dim B} {F : BlockIso A B} (h : Tracks u F.act) : canonical F = u :=
  tracks_unique (canonical_tracks F) h

theorem canonical_morphism (F : BlockIso A B) : Morphism (canonical F) := by
  obtain ⟨U,t⟩ := TrackedWindows.all_traversal F
  rw [canonical_eq t]
  exact U.forward

theorem canonical_comp {r : Nat} {C : Mat r r} (F : BlockIso A B) (G : BlockIso B C) :
    canonical (F.thenIso G)=canonical G ∘ canonical F :=
  canonical_eq ((canonical_tracks F).comp (canonical_tracks G))

theorem canonical_ident (A : Mat d d) : canonical (BlockIso.ident A)=id :=
  canonical_eq ⟨_,Traversal.nil A,rfl⟩

end
end SFTDimension.PlaqueAction
