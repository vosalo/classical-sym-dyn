import SFTDimension.Split
import SFTDimension.Window
import SFTDimension.NamedTraversal
import SFTDimension.EdgePart
import SFTDimension.AllSFT

/-! Williams' window decomposition upgraded to the exact physical code,
not an unspecified chain with the same endpoints. -/
namespace SFTDimension.TrackedWindows
open Bipartite Williams PeriodicAction
noncomputable section
open Classical

variable {d e : Nat}

def arrow (r : Fin d → Fin e → Prop) (i : Fin d) (j : Fin e) (h : r i j) :
    Arrow (inc r) := ⟨i,j,⟨0,by simp [mult_inc,h]⟩⟩

theorem simple {r : Fin d → Fin e → Prop} {a b : Arrow (inc r)}
    (hs : a.src=b.src) (ht : a.dst=b.dst) : a=b := by
  obtain ⟨i,j,k⟩ := a
  obtain ⟨u,v,l⟩ := b
  change i=u at hs
  change j=v at ht
  subst u; subst v
  have hk := Nat.lt_of_lt_of_eq k.isLt (mult_inc r i j)
  have hl := Nat.lt_of_lt_of_eq l.isLt (mult_inc r i j)
  have eq : k=l := by
    split at hk <;> split at hl <;> apply Fin.ext <;> omega
  rw [eq]

variable {X Y : Type}

def point (P : Part X) (x : X) : Point P.mat where
  word i := arrow P.rel (P.obs x i) (P.obs x (i+1)) ⟨x,i,rfl,rfl⟩
  next _ := rfl

/-- A traversal retaining the exact word observations of the common
underlying points. It does not assert that every intermediate graph
point arises in the chosen X. -/
def Link (P Q : Part X) : Prop :=
  ∃ (F : BlockIso P.mat Q.mat) (U : Iso P.mat Q.mat),
    Tracks U.act F.act ∧ ∀ x, F.act (point P x) = point Q x

theorem Link.refl (P : Part X) : Link P P :=
  ⟨BlockIso.ident _,Iso.ident _,⟨_,.nil _,rfl⟩,fun _ => rfl⟩

theorem Link.trans {P Q W : Part X} (h : Link P Q) (g : Link Q W) : Link P W := by
  obtain ⟨F,U,h,a⟩ := h
  obtain ⟨G,V,g,b⟩ := g
  exact ⟨F.thenIso G,U.thenIso V,h.comp g,fun x => by
    change G.act (F.act (point P x)) = _
    rw [a,b]⟩

theorem Link.symm {P Q : Part X} (h : Link P Q) : Link Q P := by
  obtain ⟨F,U,h,a⟩ := h
  exact ⟨F.flip,U.flip,h.reverse,fun x => by
    change F.inv (point Q x) = _
    rw [←a,F.left]⟩

/-- A product of incidence matrices at two interleaved observations
has exact simultaneous point and algebraic tracking. -/
theorem interleave (P Q : Part X)
    (r : Fin P.size → Fin Q.size → Prop)
    (s : Fin Q.size → Fin P.size → Prop)
    (hr : ∀ x i, r (P.obs x i) (Q.obs x i))
    (hs : ∀ x i, s (Q.obs x i) (P.obs x (i+1)))
    (rs : (inc r).thenM (inc s)=P.mat)
    (sr : (inc s).thenM (inc r)=Q.mat) : Link P Q := by
  let h := elementary_of_factors _ _ rs sr
  refine ⟨PeriodicAction.slide h,SE.iso (k:=0) (l:=1) h,⟨_,.edge h,rfl⟩,?_⟩
  intro x
  let tile : Int → Tile (inc r) (inc s) := fun i =>
    ⟨arrow r _ _ (hr x i),arrow s _ _ (hs x i),rfl⟩
  have step (i : Int) : unpack rs ((point P x).word i) = tile i := by
    have eq : pack rs (tile i) = (point P x).word i := simple rfl rfl
    rw [←eq,unpack_pack]
  apply Point.ext
  funext i
  have eq : ((PeriodicAction.slide h).act (point P x)).word i =
      pack sr ⟨(unpack rs ((point P x).word i)).right,
        (unpack rs ((point P x).word (i+1))).left,
        (fields rs _).2.trans (((point P x).next i).trans (fields rs _).1.symm)⟩ := rfl
  rw [eq]
  apply simple
  · change (unpack rs ((point P x).word i)).right.src = Q.obs x i
    rw [step]; rfl
  · change (unpack rs ((point P x).word (i+1))).left.dst = Q.obs x (i+1)
    rw [step]; rfl

theorem split_link {P Q : Part X} {f : X → Int → Y} {s : Int}
    (hs : s=1 ∨ s= -1) (mp : P.Markov) (kf : Known P f) (h : Split P Q f s) :
    Link P Q := by
  rcases hs with rfl | rfl
  · obtain ⟨rs,sr⟩ := split_future_factors mp kf h
    exact interleave P Q _ _ (fun x i => ⟨x,i,rfl,rfl⟩)
      (fun x i => ⟨x,i,rfl,rfl⟩) rs sr
  · obtain ⟨rs,sr⟩ := split_past_factors mp kf h
    apply Link.symm
    exact interleave Q P _ _ (fun x i => ⟨x,i,rfl,rfl⟩)
      (fun x i => ⟨x,i+1,rfl,by rw [show i+1+(-1)=i by omega]⟩) rs sr

variable {P Q : Part X}

theorem refine_window (mp : P.Markov) (kn : Known P Q.obs) (r : Nat) :
    ∃ R : Part X, R.Markov ∧ Link P R ∧ Window P Q R r := by
  induction r with
  | zero =>
    refine ⟨P,mp,.refl _,fun x y i j => ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩⟩
    intro t l u
    have : t = 0 := by omega
    subst t
    simpa using kn x y i j h
  | succ r ih =>
    obtain ⟨R,mr,sr,w⟩ := ih
    let past := fun x (i : Int) => Q.obs x (i + -(r:Int))
    let future := fun x (i : Int) => Q.obs x (i + r)
    have kp : Known R past :=
      fun x y i j h => ((w _ _ _ _).mp h).2 _ (by omega) (by omega)
    obtain ⟨L,sl⟩ := adjoin R past (-1)
    have ml := Split.markov (.inr rfl) mr kp sl
    have kl : Known L future := fun x y i j h =>
      ((w _ _ _ _).mp ((sl _ _ _ _).mp h).1).2 _ (by omega) (by omega)
    obtain ⟨D,sd⟩ := adjoin L future 1
    refine ⟨D,Split.markov (.inl rfl) ml kl sd,
      (sr.trans (split_link (.inr rfl) mr kp sl)).trans (split_link (.inl rfl) ml kl sd),?_⟩
    intro x y i j
    rw [sd,sl,w]
    unfold past future
    constructor
    · rintro ⟨⟨⟨e,inside⟩,l⟩,u⟩
      refine ⟨e,fun t lo hi => ?_⟩
      by_cases a : t < -(r:Int)
      · rwa [show i+t = i + -1 + -(r:Int) by omega,show j+t = j + -1 + -(r:Int) by omega]
      by_cases b : (r:Int) < t
      · rwa [show i+t = i + 1 + r by omega,show j+t = j + 1 + r by omega]
      exact inside t (by omega) (by omega)
    · rintro ⟨e,inside⟩
      refine ⟨⟨⟨e,fun t lo hi => inside _ (by omega) (by omega)⟩,?_⟩,?_⟩
      · rw [Int.add_assoc,Int.add_assoc]
        exact inside _ (by omega) (by omega)
      · rw [Int.add_assoc,Int.add_assoc]
        exact inside _ (by omega) (by omega)


theorem rename (P Q : Part X) (mp : P.Markov)
    (e : ∀ x y i j, Q.obs x i = Q.obs y j ↔ P.obs x i = P.obs y j) :
    Link P Q := by
  let f : X → Int → Fin 1 := fun _ _ => 0
  exact split_link (f:=f) (s:=1) (.inl rfl) mp (fun _ _ _ _ _ => rfl)
    (fun x y i j => (e x y i j).trans ⟨fun h => ⟨h,rfl⟩,fun h => h.1⟩)

/-- The P window of radius m reads the central Q name. The Q window
of radius m+n reads the entire P window. Adjoining this second window
to the first changes nothing beyond a renaming of states. -/
theorem common {m n : Nat} (mp : P.Markov) (mq : Q.Markov)
    (forward : Reads P Q m) (backward : Reads Q P n) : Link P Q := by
  obtain ⟨R,mr,sr,wr⟩ := refine_window mp (Q:=P) (fun _ _ _ _ h => h) m
  have kr : Known R Q.obs := fun x y i j h => forward x y i j ((wr x y i j).mp h).2
  obtain ⟨S,_,ss,ws⟩ := refine_window mq (Q:=Q) (fun _ _ _ _ h => h) (m+n)
  obtain ⟨D,md,sd,wd⟩ := refine_window mr kr (m+n)
  refine ((sr.trans sd).trans (rename D S md ?_)).trans ss.symm
  intro x y i j
  rw [ws,wd,wr]
  constructor
  · rintro ⟨_,u⟩
    refine ⟨⟨backward x y i j (fun t l h => u t (by omega) (by omega)),?_⟩,u⟩
    intro t l h
    apply backward
    intro k lo hi
    rw [Int.add_assoc,Int.add_assoc]
    exact u _ (by omega) (by omega)
  · rintro ⟨_,u⟩
    exact ⟨by simpa using u 0 (by omega) (by omega),u⟩


section Endpoints
open EdgeNames

variable {A : Mat d d}

/-- Every numbered edge, and every composable pair of numbered edges,
appears in an actual two-sided point. Irreducible or primitive matrices
have this property; no positivity assumption on arbitrary pairs is made. -/
structure FullyRealized (A : Mat d d) : Prop where
  edge : ∀ a : Arrow A, ∃ x : Point A, x.word 0=a
  pair : ∀ a b : Arrow A, a.dst=b.src → ∃ x : Point A, x.word 0=a ∧ x.word 1=b

theorem FullyRealized.primitive (h : Primitive A) : FullyRealized A :=
  ⟨EdgeNames.edge_realized h,EdgeNames.pair_realized h⟩

def edgePartition (h : FullyRealized A) (f : X → Point A) (hf : Function.Surjective f) :
    Part X where
  size := (OrbitCount.alphabet A).length
  obs x i := name ((f x).word i)
  onto i := by
    obtain ⟨p,hp⟩ := h.edge (read i)
    obtain ⟨x,rfl⟩ := hf p
    exact ⟨x,0,by rw [hp,name_read]⟩

theorem partition_relation (h : FullyRealized A) (f : X → Point A)
    (hf : Function.Surjective f) :
    (edgePartition h f hf).rel = consecutive (A:=A) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨x,t,hx,hy⟩
    change name ((f x).word t) = i at hx
    change name ((f x).word (t+1)) = j at hy
    change (read i).dst = (read j).src
    rw [←hx,←hy,read_name,read_name]
    exact (f x).next t
  · intro eq
    obtain ⟨p,hi,hj⟩ := h.pair (read i) (read j) eq
    obtain ⟨x,rfl⟩ := hf p
    refine ⟨x,0,?_,?_⟩
    · change name ((f x).word 0) = i
      rw [hi,name_read]
    · change name ((f x).word 1) = j
      rw [hj,name_read]

theorem partition_markov (h : FullyRealized A) (f : X → Point A)
    (hf : Function.Surjective f) :
    (edgePartition h f hf).Markov := by
  intro x y i j agree
  have eq : (f x).word i = (f y).word j := name_inj agree
  obtain ⟨z,hz⟩ := hf (splice (f x) (f y) i j eq)
  refine ⟨z,?_,?_⟩
  · intro t ht
    change name ((f z).word t) = name ((f x).word (i+t))
    rw [hz]
    simp [splice,ht]
  · intro t ht
    change name ((f z).word t) = name ((f y).word (j+t))
    rw [hz]
    by_cases he : t = 0
    · subst t; simp [splice,eq]
    · simp [splice,show ¬ t ≤ 0 by omega]

/-- Every arrow of an incidence matrix satisfies its relation. -/
theorem incident {r : Fin d → Fin e → Prop} (a : Arrow (inc r)) :
    r a.src a.dst := by
  have h := Nat.lt_of_lt_of_eq a.copy.isLt (mult_inc r _ _)
  split at h
  · assumption
  · omega

def edgeTile (a : Arrow A) : Tile (EdgeNames.src A) (EdgeNames.dst A) :=
  ⟨arrow (fun i j => i = (read j).src) a.src (name a) (by simp),
   arrow (fun i j => (read i).dst=j) (name a) a.dst (by simp),rfl⟩

def edgeFactor (A : Mat d d) : FactorNames A (EdgeNames.src A) (EdgeNames.dst A) where
  decode := edgeTile
  encode t := read t.left.dst
  left a := read_name a
  right t := by
    have hl : t.left.src=(read t.left.dst).src := incident t.left
    have hr : (read t.right.src).dst=t.right.dst := incident t.right
    have eqL : (edgeTile (read t.left.dst)).left=t.left := simple hl.symm (name_read _)
    have eqR : (edgeTile (read t.left.dst)).right=t.right := by
      apply simple
      · change name (read t.left.dst) = t.right.src
        rw [name_read,t.ok]
      · change (read t.left.dst).dst=t.right.dst
        rw [t.ok,hr]
    have ext (a b : Tile (EdgeNames.src A) (EdgeNames.dst A))
        (l : a.left=b.left) (r : a.right=b.right) : a=b := by
      cases a; cases b; simp_all
    exact ext _ _ eqL eqR
  src _ := rfl
  dst _ := rfl

theorem endpoint_link (h : FullyRealized A) (f : X → Point A)
    (hf : Function.Surjective f) :
    ∃ (F : BlockIso A (edgePartition h f hf).mat) (U : Iso A (edgePartition h f hf).mat),
      Tracks U.act F.act ∧ ∀ x, F.act (f x) = point (edgePartition h f hf) x := by
  let P := edgePartition h f hf
  have sr : (EdgeNames.dst A).thenM (EdgeNames.src A)=P.mat := by
    rw [dst_src,Part.mat,partition_relation]
  let g := elementary_of_factors _ _ (src_dst A) sr
  let b : FactorNames P.mat (EdgeNames.dst A) (EdgeNames.src A) :=
    ⟨unpack sr,pack sr,pack_unpack sr,unpack_pack sr,fun x => (fields sr x).1,fun x => (fields sr x).2⟩
  refine ⟨named g (edgeFactor A) b,SE.iso (k:=0) (l:=1) g,named_tracks _ _ _,?_⟩
  intro x
  apply Point.ext
  funext i
  have eq := named_regroups g (edgeFactor A) b (f x) i
  change unpack sr _ = _ at eq
  have hs := congrArg (fun t : Tile (EdgeNames.dst A) (EdgeNames.src A) => t.left.src) eq
  have ht := congrArg (fun t : Tile (EdgeNames.dst A) (EdgeNames.src A) => t.right.dst) eq
  dsimp only at hs ht
  rw [(fields sr _).1] at hs
  rw [(fields sr _).2] at ht
  exact simple hs ht

end Endpoints

/-- Every supplied local conjugacy, on matrices whose edges and adjacent
pairs all occur, is exactly an elementary named traversal including the
correct time offsets. Thus its dimension action can be tracked without
assuming an already supplied traversal. -/
theorem exact_traversal {A : Mat d d} {B : Mat e e}
    (ha : FullyRealized A) (hb : FullyRealized B) (F : BlockIso A B) :
    ∃ U : Iso A B, Tracks U.act F.act := by
  let P := edgePartition ha id (fun x => ⟨x,rfl⟩)
  let Q := edgePartition hb F.act (fun y => ⟨F.inv y,F.right y⟩)
  have f : Reads P Q F.m := by
    intro x y i j w
    exact congrArg EdgeNames.name (F.forward x y i j
      (fun t l h => EdgeNames.name_inj (w t l h)))
  have g : Reads Q P F.n := by
    intro x y i j w
    apply congrArg EdgeNames.name
    have eq := F.backward (F.act x) (F.act y) i j
      (fun t l h => EdgeNames.name_inj (w t l h))
    rw [F.left,F.left] at eq
    exact eq
  obtain ⟨L,U,hl,el⟩ := endpoint_link ha id (fun x => ⟨x,rfl⟩)
  obtain ⟨M,V,hm,em⟩ := endpoint_link hb F.act (fun y => ⟨F.inv y,F.right y⟩)
  obtain ⟨G,W,hg,eg⟩ := common (partition_markov ha id (fun x => ⟨x,rfl⟩))
    (partition_markov hb F.act (fun y => ⟨F.inv y,F.right y⟩)) f g
  refine ⟨(U.thenIso W).thenIso V.flip,?_⟩
  have h := (hl.comp hg).comp hm.reverse
  have eq : M.inv ∘ G.act ∘ L.act = F.act := by
    funext x
    change M.inv (G.act (L.act x))=_
    rw [show L.act x = point P x from el x,eg,←em,M.left]
  -- Association of function composition is definitionally equal.
  change Tracks (V.inv ∘ W.act ∘ U.act) F.act
  exact Eq.mp (congrArg (fun φ => Tracks (V.inv ∘ W.act ∘ U.act) φ) eq) h

theorem primitive_traversal {A : Mat d d} {B : Mat e e}
    (ha : Primitive A) (hb : Primitive B) (F : BlockIso A B) :
    ∃ U : Iso A B, Tracks U.act F.act :=
  exact_traversal (.primitive ha) (.primitive hb) F


theorem FullyRealized.live {A : Mat d d} (h : AllSFT.Live A) : FullyRealized A := by
  refine ⟨h,?_⟩
  intro a b link
  obtain ⟨x,hx⟩ := h a
  obtain ⟨y,hy⟩ := h b
  let z : Point A := {
    word := fun t => if t ≤ 0 then x.word t else y.word (t-1)
    next := by
      intro t
      by_cases ht : t < 0
      · rw [if_pos (by omega), if_pos (by omega)]
        exact x.next _
      by_cases he : t = 0
      · subst t
        simpa [hx,hy] using link
      rw [if_neg (by omega),if_neg (by omega),show t+1-1=t-1+1 by omega]
      exact y.next _ }
  exact ⟨z,hx,hy⟩

theorem strong_tracked {A : Mat d d} {B : Mat e e} (h : Strong A B) :
    ∃ (F : BlockIso A B) (U : Iso A B), Tracks U.act F.act := by
  induction h with
  | refl A => exact ⟨.ident A,.ident A,⟨_,.nil _,rfl⟩⟩
  | step R S rs sr =>
    let g := elementary_of_factors R S rs sr
    exact ⟨PeriodicAction.slide g,SE.iso (k:=0) (l:=1) g,⟨_,.edge g,rfl⟩⟩
  | trans _ _ ih jh =>
    obtain ⟨L,U,p⟩ := ih
    obtain ⟨M,V,q⟩ := jh
    exact ⟨L.thenIso M,U.thenIso V,p.comp q⟩

/-- Exact named traversal for a supplied block conjugacy on arbitrary
finite edge shifts. Dead edges, reducible shifts, and empty point spaces
are handled by transporting through any tracked trimming codes. -/
theorem all_traversal {A : Mat d d} {B : Mat e e} (F : BlockIso A B) :
    ∃ U : Iso A B, Tracks U.act F.act := by
  obtain ⟨P,_,hp,sp,_⟩ := AllSFT.trim A
  obtain ⟨Q,_,hq,sq,_⟩ := AllSFT.trim B
  obtain ⟨L,U,hl⟩ := strong_tracked sp.strong
  obtain ⟨M,V,hm⟩ := strong_tracked sq.strong
  let H := (L.flip.thenIso F).thenIso M
  obtain ⟨W,hg⟩ := exact_traversal (.live hp) (.live hq) H
  refine ⟨(U.thenIso W).thenIso V.flip,?_⟩
  have h := (hl.comp hg).comp hm.reverse
  have eq : M.inv ∘ H.act ∘ L.act = F.act := by
    funext x
    change M.inv (M.act (F.act (L.inv (L.act x)))) = F.act x
    rw [M.left,L.left]
  change Tracks (V.inv ∘ W.act ∘ U.act) F.act
  exact Eq.mp (congrArg (fun φ => Tracks (V.inv ∘ W.act ∘ U.act) φ) eq) h


end
end SFTDimension.TrackedWindows
