import SFTDimension.SharedHubExtractMenu

/-! Match the independently extracted marks by length, fixing every
ordinary coordinate literally. This is a finite bijection, not a
claim that the two full shifts have already been conjugated. -/
namespace SFTDimension.CoreExtract
open Rectangle Retiming CoreSchedule

variable {c h n m E t F s : Nat} {o : Fin c} {Y W : State c}
  {D : Fin Y.rank→Nat} {J : Fin W.rank→Nat}

def markMatch (g : Mark Y o D h n E t) (_j : Mark W o J h m F s)
    (inv : ∀ k, Basis.count D k=Basis.count J k) (v : Fin Y.rank) : Fin W.rank :=
  if hv : v.val<c then ⟨v.val,by have := W.core; omega⟩
  else Basis.label J (D v) (Fin.cast (inv (D v))
    (Basis.rank D (D v) v rfl ((g.core_iff v).mpr (by omega))))

theorem markMatch_core (g : Mark Y o D h n E t) (j : Mark W o J h m F s)
    (inv : ∀ k, Basis.count D k=Basis.count J k) {v : Fin Y.rank} (hv : v.val<c) :
    (markMatch g j inv v).val=v.val := by simp [markMatch,hv]

theorem markMatch_duration (g : Mark Y o D h n E t) (j : Mark W o J h m F s)
    (inv : ∀ k, Basis.count D k=Basis.count J k) (v : Fin Y.rank) :
    J (markMatch g j inv v)=D v := by
  unfold markMatch
  split
  next hv =>
    rw [g.ordinary v hv,j.ordinary _ hv]
  next _ =>
    exact Basis.duration _

theorem markMatch_left (g : Mark Y o D h n E t) (j : Mark W o J h m F s)
    (inv : ∀ k, Basis.count D k=Basis.count J k) (v : Fin Y.rank) :
    markMatch j g (fun k=>(inv k).symm) (markMatch g j inv v)=v := by
  by_cases hv : v.val<c
  · have eq := markMatch_core g j inv hv
    have hu : (markMatch g j inv v).val<c := by omega
    exact Fin.ext ((markMatch_core j g (fun k=>(inv k).symm) hu).trans eq)
  · let w := markMatch g j inv v
    have pos := (g.core_iff v).mpr (by omega)
    have len : J w=D v := markMatch_duration g j inv v
    have wmark := (j.core_iff w).mp (by omega)
    have hw : ¬w.val<c := by omega
    let a := Basis.rank D (D v) v rfl pos
    let b := Fin.cast (inv (D v)) a
    have wb : w=Basis.label J (D v) b := by
      unfold w markMatch
      rw [dif_neg hv]
    change markMatch j g (fun k=>(inv k).symm) w=v
    unfold markMatch
    rw [dif_neg hw]
    have index : ((Basis.rank J (J w) w rfl (by omega)).val)=b.val := by
      change (Basis.vertices J (J w)).idxOf w=b.val
      rw [len]
      have h := congrArg Fin.val (Basis.rank_label b (Basis.duration b) (Basis.positive b))
      exact (congrArg (fun z=>(Basis.vertices J (D v)).idxOf z) wb).trans h
    let q := Fin.cast (inv (J w)).symm (Basis.rank J (J w) w rfl (by omega))
    have label : Basis.label D (J w) q=Basis.label D (D v) a := by
      have qv : q.val=a.val := index
      have eq : Fin.cast (congrArg (Basis.count D) len) q=a := Fin.ext qv
      have castLabel (k l : Nat) (e : k=l) (x : Fin (Basis.count D k)) :
          Basis.label D k x=Basis.label D l (Fin.cast (congrArg (Basis.count D) e) x) := by
        subst l; rfl
      rw [castLabel _ _ len q,eq]
    exact label.trans (Basis.label_rank v rfl pos)

theorem markMatch_right (g : Mark Y o D h n E t) (j : Mark W o J h m F s)
    (inv : ∀ k, Basis.count D k=Basis.count J k) (v : Fin W.rank) :
    markMatch g j inv (markMatch j g (fun k=>(inv k).symm) v)=v :=
  markMatch_left j g (fun k=>(inv k).symm) v

/-- At equal actual ranks no marked permutation requires a further
nontrivial clock shift. -/
def markPerm (g : Mark Y o D h n E t) (j : Mark W o J h m F s)
    (inv : ∀ k, Basis.count D k=Basis.count J k) (rank : Y.rank=W.rank) : Periodic.Perm (Fin Y.rank) where
  act v := Fin.cast rank.symm (markMatch g j inv v)
  undo v := markMatch j g (fun k=>(inv k).symm) (Fin.cast rank v)
  left v := by simp only [Fin.cast_cast,Fin.cast_refl]; exact markMatch_left g j inv v
  right v := by
    have e := markMatch_right g j inv (Fin.cast rank v)
    exact Fin.ext (congrArg (fun x : Fin W.rank=>x.val) e)

theorem markPerm_core (g : Mark Y o D h n E t) (j : Mark W o J h m F s)
    (inv : ∀ k, Basis.count D k=Basis.count J k) (rank : Y.rank=W.rank)
    (v : Fin Y.rank) (hv : v.val<c) : (markPerm g j inv rank).act v=v :=
  Fin.ext (markMatch_core g j inv hv)

section AlignTable
variable (g : Mark Y o D h n E t) (j : Mark W o J h m F s)
  (inv : ∀ k, Basis.count D k=Basis.count J k)

def aligned : Counts Y.rank := fun i =>
  W.table ⟨markMatch g j inv i.src,markMatch g j inv i.dst,i.extra⟩

def pushMarkEdge (i : Edge Y.rank) : Edge W.rank :=
  ⟨markMatch g j inv i.src,markMatch g j inv i.dst,i.extra⟩

def pullMarkEdge (i : Edge W.rank) : Edge Y.rank :=
  ⟨markMatch j g (fun k=>(inv k).symm) i.src,
    markMatch j g (fun k=>(inv k).symm) i.dst,i.extra⟩

theorem markEdge_left (i : Edge Y.rank) :
    pullMarkEdge g j inv (pushMarkEdge g j inv i)=i := by
  apply Edge.ext
  · exact markMatch_left g j inv _
  · exact markMatch_left g j inv _
  · rfl

theorem markEdge_right (i : Edge W.rank) :
    pushMarkEdge g j inv (pullMarkEdge g j inv i)=i := by
  apply Edge.ext
  · exact markMatch_right g j inv _
  · exact markMatch_right g j inv _
  · rfl

def pushMarkLetter (x : Letter (aligned g j inv)) : Letter W.table :=
  ⟨pushMarkEdge g j inv x.edge,x.idx,x.ok⟩

def pullMarkLetter (x : Letter W.table) : Letter (aligned g j inv) :=
  ⟨pullMarkEdge g j inv x.edge,x.idx,by
    change (x.idx:Int)<W.table (pushMarkEdge g j inv (pullMarkEdge g j inv x.edge))
    rw [markEdge_right]
    exact x.ok⟩

theorem push_pullMark (x : Letter W.table) :
    pushMarkLetter g j inv (pullMarkLetter g j inv x)=x :=
  Letter.ext (markEdge_right g j inv x.edge) rfl

theorem pull_pushMark (x : Letter (aligned g j inv)) :
    pullMarkLetter g j inv (pushMarkLetter g j inv x)=x :=
  Letter.ext (markEdge_left g j inv x.edge) rfl

theorem mark_hub : markMatch g j inv (Y.hub o)=W.hub o := by
  apply Fin.ext
  exact markMatch_core g j inv o.isLt

theorem aligned_good : Good (aligned g j inv) := fun i => W.good (pushMarkEdge g j inv i)

theorem aligned_finite : IsolateShort.FiniteTable (aligned g j inv) := by
  obtain ⟨z,finite⟩ := W.finite
  exact ⟨z,fun x=>finite (pushMarkEdge g j inv x)⟩

/-- Literal renaming at every time coordinate, keeping the hub.
The dimensions can differ a priori; matching inventories give a
vertex bijection, not merely a pairing of short periodic words. -/
def aligned_iso : RankTiling.Iso (lab W.table) (lab (aligned g j inv)) where
  act X i x:=X i (pushMarkLetter g j inv x)
  inv X i x:=X i (pullMarkLetter g j inv x)
  good := by
    intro X tile
    constructor
    · intro i
      obtain ⟨k,x,h,lo,hi⟩ := tile.cover i
      refine ⟨k,pullMarkLetter g j inv x,?_,lo,hi⟩
      change X k (pushMarkLetter g j inv (pullMarkLetter g j inv x))
      rwa [push_pullMark]
    · intro i x k y hx hy
      rcases tile.sep hx hy with ⟨rfl,e⟩|u|u
      · exact .inl ⟨rfl,by
          change pushMarkLetter g j inv x=pushMarkLetter g j inv y at e
          exact (pull_pushMark g j inv x).symm.trans ((congrArg (pullMarkLetter g j inv) e).trans (pull_pushMark g j inv y))⟩
      · exact .inr (.inl u)
      · exact .inr (.inr u)
    · intro i x k y hx hy e
      have z := tile.join hx hy e
      change markMatch g j inv x.edge.dst=markMatch g j inv y.edge.src at z
      exact (markMatch_left g j inv x.edge.dst).symm.trans
        ((congrArg (markMatch j g (fun k=>(inv k).symm)) z).trans (markMatch_left g j inv y.edge.src))
  back := by
    intro X tile
    constructor
    · intro i
      obtain ⟨k,x,h,lo,hi⟩ := tile.cover i
      refine ⟨k,pushMarkLetter g j inv x,?_,lo,hi⟩
      change X k (pullMarkLetter g j inv (pushMarkLetter g j inv x))
      rwa [pull_pushMark]
    · intro i x k y hx hy
      rcases tile.sep hx hy with ⟨rfl,e⟩|u|u
      · exact .inl ⟨rfl,by
          change pullMarkLetter g j inv x=pullMarkLetter g j inv y at e
          exact (push_pullMark g j inv x).symm.trans ((congrArg (pushMarkLetter g j inv) e).trans (push_pullMark g j inv y))⟩
      · exact .inr (.inl u)
      · exact .inr (.inr u)
    · intro i x k y hx hy e
      have z := tile.join hx hy e
      change markMatch j g (fun k=>(inv k).symm) x.edge.dst=markMatch j g (fun k=>(inv k).symm) y.edge.src at z
      exact (markMatch_right g j inv x.edge.dst).symm.trans
        ((congrArg (markMatch g j inv) z).trans (markMatch_right g j inv y.edge.src))
  left := by
    intro X _
    funext i x
    change X i (pushMarkLetter g j inv (pullMarkLetter g j inv x))=X i x
    rw [push_pullMark]
  right := by
    intro X _
    funext i x
    change X i (pullMarkLetter g j inv (pushMarkLetter g j inv x))=X i x
    rw [pull_pushMark]
  m := 0
  n := 0
  forward X Z i k h x := by simpa using h 0 (by omega) (by omega) (pushMarkLetter g j inv x)
  backward X Z i k h x := by simpa using h 0 (by omega) (by omega) (pullMarkLetter g j inv x)

theorem aligned_keep : RankTiling.Keeps (W.hub o) (Y.hub o) (aligned_iso g j inv) := by
  intro X tile z
  constructor
  · rintro ⟨x,hx,hs⟩
    refine ⟨pushMarkLetter g j inv x,hx,?_⟩
    change markMatch g j inv x.edge.src=W.hub o
    rw [show x.edge.src=Y.hub o from hs,mark_hub]
  · rintro ⟨x,hx,hs⟩
    refine ⟨pullMarkLetter g j inv x,?_,?_⟩
    · change X z (pushMarkLetter g j inv (pullMarkLetter g j inv x))
      rwa [push_pullMark]
    · change markMatch j g (fun k=>(inv k).symm) x.edge.src=Y.hub o
      rw [show x.edge.src=W.hub o from hs]
      exact mark_hub j g (fun k=>(inv k).symm)

def alignedState : State c :=
  ⟨Y.rank,Y.core,aligned g j inv,aligned_good g j inv,aligned_finite g j inv⟩

theorem aligned_reach : Reach o W (alignedState g j inv) :=
  ⟨aligned_iso g j inv,aligned_keep g j inv⟩

theorem aligned_mark : Mark (alignedState g j inv) o D h m F s := by
  have inj : Function.Injective (markMatch g j inv) := fun x y eq=>
    (markMatch_left g j inv x).symm.trans ((congrArg (markMatch j g (fun k=>(inv k).symm)) eq).trans (markMatch_left g j inv y))
  have mh := mark_hub g j inv
  have mark (v : Fin Y.rank) (hv : c≤v.val) :
      c≤(markMatch g j inv v).val :=
    (j.core_iff _).mp (by rw [markMatch_duration g j inv v]; exact (g.core_iff v).mpr hv)
  refine ⟨g.ordinary,g.marked,?_,?_,?_⟩
  · intro i lt hs hd ne marked
    change W.table (pushMarkEdge g j inv i)=0
    exact j.sparse _ lt (fun e=>hs (inj (e.trans mh.symm)))
      (fun e=>hd (inj (e.trans mh.symm))) (fun e=>ne (inj e))
      (marked.elim (fun h=>.inl (mark _ h)) (fun h=>.inr (mark _ h)))
  · intro i marked eq lt
    change W.table (pushMarkEdge g j inv i)=_
    have h := j.loops (pushMarkEdge g j inv i) (mark _ marked) (congrArg (markMatch g j inv) eq) lt
    change W.table (pushMarkEdge g j inv i)=if i.extra+1=J (markMatch g j inv i.src) then 1 else 0 at h
    rwa [markMatch_duration g j inv i.src] at h
  · intro v nv k hk
    have ne : markMatch g j inv v≠W.hub o := fun e=>nv (inj (e.trans mh.symm))
    obtain ⟨a,b⟩ := j.connectors _ ne k hk
    unfold alignedState
    change 0<aligned g j inv ⟨Y.hub o,v,F+k⟩ ∧ 0<aligned g j inv ⟨v,Y.hub o,F+k+D v⟩
    unfold aligned
    rw [mh]
    rw [markMatch_duration g j inv v] at b
    exact ⟨a,b⟩

theorem aligned_cleared (clear : Cleared o W h) : Cleared o (alignedState g j inv) h := by
  intro i hi small
  change W.table ⟨markMatch g j inv (Rectangle.inc Y.core i.src),
      markMatch g j inv (Rectangle.inc Y.core i.dst),i.extra⟩=0
  have eq (x : Fin c) : markMatch g j inv (Rectangle.inc Y.core x)=Rectangle.inc W.core x :=
    Fin.ext (markMatch_core g j inv x.isLt)
  rw [eq,eq]
  exact clear i hi small

theorem aligned_hub_count (k : Nat) :
    (alignedState g j inv).table (arc ((alignedState g j inv).hub o) ((alignedState g j inv).hub o) k)=
      W.table (arc (W.hub o) (W.hub o) k) := by
  change W.table ⟨markMatch g j inv (Y.hub o),markMatch g j inv (Y.hub o),k-1⟩=_
  rw [mark_hub]; rfl

end AlignTable

open ReturnRenewal
variable {N : Nat} {X Z : State c}

structure AlignedPair (c : Nat) (o : Fin c) (h n m E t F s N : Nat) (f : Nat→Nat) where
  Y : State c
  right : Counts Y.rank
  good : Good right
  finite : IsolateShort.FiniteTable right
  durations : Fin Y.rank→Nat
  left_mark : Mark Y o durations h n E t
  right_mark : Mark ⟨Y.rank,Y.core,right,good,finite⟩ o durations h m F s
  left_clear : Cleared o Y h
  right_clear : Cleared o ⟨Y.rank,Y.core,right,good,finite⟩ h
  menu : ∀ k, 0<k → k≤N →
    Y.table (arc (Y.hub o) (Y.hub o) k)=(f k:Int) ∧
    right (arc (Y.hub o) (Y.hub o) k)=(f k:Int)

def AlignedPair.rightState {f : Nat→Nat} (S : AlignedPair c o h n m E t F s N f) : State c :=
  ⟨S.Y.rank,S.Y.core,S.right,S.good,S.finite⟩

/-- Literally common ranks, vertex labels, isolated duration profiles
and physical hub-loop multiplicities. Only the within-shift
hub-preserving recodings are supplied. -/
theorem prepare_aligned_pair (avoid : AvoidCounts X Z o h) {f : Nat→Nat}
    (based : CommonBased X Z o N f) (hn : h≤n) (hm : h≤m)
    (safe : N≤E) (safe' : N≤F)
    (g : Invariant X o h n E t) (j : Invariant Z o h m F s) :
    ∃ S : AlignedPair c o h n m E t F s N f,
      Reach o X S.Y ∧ Reach o Z S.rightState := by
  obtain ⟨Y,W,D,J,r,u,cy,cw,g,j,rank,inv,menu⟩ := prepare_pair_menu avoid based hn hm safe safe' g j
  let S : AlignedPair c o h n m E t F s N f :=
    ⟨Y,aligned g j inv,aligned_good g j inv,aligned_finite g j inv,D,g,
      aligned_mark g j inv,cy,aligned_cleared g j inv cw,fun k hp hb=>
        ⟨(menu k hp hb).1,(aligned_hub_count g j inv k).trans (menu k hp hb).2⟩⟩
  exact ⟨S,r,u.trans (aligned_reach g j inv)⟩

end SFTDimension.CoreExtract
