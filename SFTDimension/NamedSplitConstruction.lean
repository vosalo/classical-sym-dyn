import SFTDimension.WeightedSubdivision
import SFTDimension.EdgePart

/-! A physical splitting can be instantiated from an assignment of
each named old arrow to one copy of its source (out-split) or target
(in-split). Empty copy classes are allowed. The old graph is not
redefined: its actual arrow alphabet is used. -/
namespace SFTDimension.NamedSplitConstruction
open Bipartite PeriodicAction WeightedSubdivision
open Williams.EdgeNames
noncomputable section
open Classical

variable {d e : Nat} {A : Mat d d}

private theorem tile_ext {r s t : Nat} {R : Mat r s} {S : Mat s t}
    (a b : Tile R S) (hl : a.left=b.left) (hr : a.right=b.right) : a=b := by
  cases a; cases b; simp_all

def pull {r s : Nat} (rho : Fin s → Fin r) : Mat r s where
  act x j := x (rho j)
  add _ _ _ := rfl
  pos _ h _ := h _

theorem pull_copies {r s : Nat} (rho : Fin s → Fin r) :
    Copies (pull rho) rho := by
  intro i j
  change (unitVec i (rho j)).toNat = _
  unfold unitVec
  split <;> rfl

def push {r s : Nat} (rho : Fin s → Fin r) : Mat s r :=
  Mat.fromRows (fun i => unitVec (rho i))
    (by intro i j; change 0 ≤ (if rho i=j then (1:Int) else 0); split <;> omega)

theorem push_collapse {r s : Nat} (rho : Fin s → Fin r) :
    Collapse (push rho) rho := by
  intro j i
  unfold mult push
  rw [Mat.fromRows_unit]
  by_cases h : i=rho j
  · simp [unitVec,h]
  · simp [unitVec,h,Ne.symm h]

def arrowsrc (A : Mat d d) : Name A → Fin d := fun j => (read j).src
def arrowdst (A : Mat d d) : Name A → Fin d := fun j => (read j).dst

theorem source_eq (A : Mat d d) : pull (arrowsrc A)=Williams.EdgeNames.src A := by
  apply Mat.ext
  exact funext (Mat.by_rows (fun i => funext (fun j => by
    change unitVec i (arrowsrc A j) = _
    rw [Williams.EdgeNames.src,Williams.inc,Mat.fromRows_unit]
    simp only [unitVec,arrowsrc]
    by_cases h : i=(read j : Arrow A).src <;> simp [h])) )

theorem target_eq (A : Mat d d) : push (arrowdst A)=Williams.EdgeNames.dst A := by
  apply Mat.ext
  exact funext (Mat.by_rows (fun i => funext (fun j => by
    change push (arrowdst A) (unitVec i) j = _
    rw [push,Mat.fromRows_unit,Williams.EdgeNames.dst,Williams.inc,Mat.fromRows_unit]
    simp only [unitVec,arrowdst]
    by_cases h : (read i : Arrow A).dst=j <;> simp [h])) )

theorem old_factor (A : Mat d d) : (pull (arrowsrc A)).thenM (push (arrowdst A)) = A := by
  rw [source_eq,target_eq,src_dst]

section Out
variable (rho : Fin e → Fin d) (c : Arrow A → Fin e)
variable (hc : ∀ a : Arrow A, rho (c a)=a.src)

def outU : Mat e (OrbitCount.alphabet A).length := pull (fun j => c (read j))
def outS : Mat e d := (outU c).thenM (push (arrowdst A))
def outGraph : Mat e e := (outS c).thenM (pull rho)

include hc in
theorem out_factors : (pull rho).thenM (outS c)=A := by
  have H : (pull rho).thenM (outU c)=pull (arrowsrc A) := by
    apply Mat.ext
    funext x j
    change x (rho (c (read j))) = x (arrowsrc A j)
    rw [hc]
    rfl
  change ((pull rho).thenM (outU c)).thenM (push (arrowdst A)) = A
  rw [H,old_factor]

def outStep : SE A (outGraph rho c) (pull rho) (outS c) 1 :=
  elementary_of_factors _ _ (out_factors rho c hc) rfl

theorem middleOut_copies : Copies (outU c) (fun j => c (read j)) := pull_copies _

def outLabel (a : Arrow A) : Arrow (outS c) :=
  pack rfl ⟨Copies.arrow (middleOut_copies c) (name a),Collapse.arrow (push_collapse (arrowdst A)) (name a),rfl⟩

theorem outLabel_src (a : Arrow A) : (outLabel c a).src = c a := by
  change c (read (name a))=_
  rw [read_name]

theorem outLabel_dst (a : Arrow A) : (outLabel c a).dst = a.dst := by
  change (read (name a)).dst=_
  rw [read_name]

def outUnlabel (a : Arrow (outS c)) : Arrow A :=
  read (unpack rfl a).left.dst

theorem out_left (a : Arrow A) : outUnlabel c (outLabel c a)=a := by
  unfold outUnlabel outLabel
  rw [unpack_pack]
  exact read_name _

theorem out_right (a : Arrow (outS c)) : outLabel c (outUnlabel c a)=a := by
  unfold outLabel outUnlabel
  have H := congrArg (pack (rfl : (outU c).thenM (push (arrowdst A))=outS c)) <|
    (show (⟨Copies.arrow (middleOut_copies c) (name (read (unpack rfl a).left.dst)),
        Collapse.arrow (push_collapse (arrowdst A)) (name (read (unpack rfl a).left.dst)),rfl⟩ : Tile (outU c) (push (arrowdst A))) = unpack rfl a from by
          apply tile_ext
          · change Copies.arrow (middleOut_copies c) (name (read (unpack rfl a).left.dst)) = _
            rw [name_read]
            exact Copies.unique _ _
          · change Collapse.arrow (push_collapse (arrowdst A)) (name (read (unpack rfl a).left.dst)) = _
            rw [name_read,(unpack rfl a).ok]
            exact Collapse.unique _ _)
  exact H.trans (pack_unpack _ _)

def outNames : FactorNames A (pull rho) (outS c) where
  decode a := ⟨Copies.arrow (pull_copies rho) (c a),outLabel c a,(outLabel_src c a).symm⟩
  encode t := outUnlabel c t.right
  left a := out_left c a
  right t := by
    apply tile_ext
    · change Copies.arrow (pull_copies rho) (c (outUnlabel c t.right)) = _
      have h := outLabel_src c (outUnlabel c t.right)
      rw [out_right] at h
      rw [← h,←t.ok]
      exact Copies.unique _ _
    · exact out_right c t.right
  src a := hc a
  dst a := outLabel_dst c a

def outNamesNew : FactorNames (outGraph rho c) (outS c) (pull rho) :=
  ⟨unpack rfl,pack rfl,pack_unpack _,unpack_pack _,fun x => (fields rfl x).1,fun x => (fields rfl x).2⟩

def outSplit : BlockIso A (outGraph rho c) := named (outStep rho c hc) (outNames rho c hc) (outNamesNew rho c)

theorem out_split_tracks : Tracks (Dim.map (pull rho) (outStep rho c hc).forward) (outSplit rho c hc).act :=
  named_tracks _ _ _

/-- Each new arrow carries the exact old numbered arrow as its
S-half. This formula applies to the actual same-time out-splitting
code regardless of unused classes. -/
theorem out_split_letters (x : Point A) (i : Int) :
    outUnlabel c ((outNamesNew rho c).decode (((outSplit rho c hc).act x).word i)).left =
      x.word i := by
  rw [show (outNamesNew rho c).decode (((outSplit rho c hc).act x).word i) =
    ⟨((outNames rho c hc).decode (x.word i)).right,
      ((outNames rho c hc).decode (x.word (i+1))).left,
      ((outNames rho c hc).dst _).trans ((x.next i).trans ((outNames rho c hc).src _).symm)⟩ from
    named_regroups (outStep rho c hc) _ _ x i]
  exact out_left c _

theorem out_split_vertices (x : Point A) (i : Int) :
    (((outSplit rho c hc).act x).word i).src=c (x.word i) ∧
    (((outSplit rho c hc).act x).word i).dst=c (x.word (i+1)) := by
  have H := (named_regroups (outStep rho c hc) (outNames rho c hc) (outNamesNew rho c) x i)
  change (outNamesNew rho c).decode (((outSplit rho c hc).act x).word i) = _ at H
  have hs := congrArg (fun t => t.left.src) H
  have ht := congrArg (fun t => t.right.dst) H
  dsimp only at hs ht
  rw [(outNamesNew rho c).src] at hs
  rw [(outNamesNew rho c).dst] at ht
  exact ⟨hs.trans (outLabel_src c _),ht⟩



/-- Explicit enumeration of all resulting named outsplit arrows:
an old arrow and a target copy of its old target. -/
def outNewArrow (a : Arrow A) (j : Fin e) (h : rho j=a.dst) : Arrow (outGraph rho c) :=
  pack rfl ⟨outLabel c a,Copies.arrow (pull_copies rho) j,(outLabel_dst c a).trans h.symm⟩

theorem outNew_src (a : Arrow A) (j : Fin e) (h : rho j=a.dst) :
    (outNewArrow rho c a j h).src=c a := outLabel_src c a

theorem outNew_dst (a : Arrow A) (j : Fin e) (h : rho j=a.dst) :
    (outNewArrow rho c a j h).dst=j := rfl

theorem outNew_old (a : Arrow A) (j : Fin e) (h : rho j=a.dst) :
    outUnlabel c ((outNamesNew rho c).decode (outNewArrow rho c a j h)).left=a := by
  change outUnlabel c (unpack rfl (pack rfl (⟨outLabel c a,Copies.arrow (pull_copies rho) j,
    (outLabel_dst c a).trans h.symm⟩ : Tile (outS c) (pull rho)))).left = _
  rw [unpack_pack]
  exact out_left c _

theorem outNew_surj (y : Arrow (outGraph rho c)) :
    ∃ (a : Arrow A) (j : Fin e) (h : rho j=a.dst), outNewArrow rho c a j h=y := by
  let t := (outNamesNew rho c).decode y
  let a := outUnlabel c t.left
  let j := t.right.dst
  have H := outLabel_dst c a
  change (outLabel c (outUnlabel c t.left)).dst=a.dst at H
  rw [out_right] at H
  have h : rho j=a.dst := (Copies.parent (pull_copies rho) t.right).symm.trans (t.ok.symm.trans H)
  refine ⟨a,j,h,?_⟩
  have eq : (⟨outLabel c a,Copies.arrow (pull_copies rho) j,(outLabel_dst c a).trans h.symm⟩ : Tile (outS c) (pull rho))=t := by
    apply tile_ext
    · exact out_right c t.left
    · exact Copies.unique (pull_copies rho) _
  unfold outNewArrow
  rw [eq]
  exact (outNamesNew rho c).left y

theorem outNew_inj (a b : Arrow A) (j k : Fin e) (h : rho j=a.dst) (g : rho k=b.dst)
    (eq : outNewArrow rho c a j h=outNewArrow rho c b k g) : a=b ∧ j=k := by
  have H := congrArg (fun y => outUnlabel c ((outNamesNew rho c).decode y).left) eq
  have G := congrArg (fun y => y.dst) eq
  exact ⟨(outNew_old rho c a j h).symm.trans (H.trans (outNew_old rho c b k g)),G⟩

include hc in
theorem out_split_word (x : Point A) (i : Int) :
    ((outSplit rho c hc).act x).word i =
      outNewArrow rho c (x.word i) (c (x.word (i+1))) ((hc _).trans (x.next i).symm) := by
  obtain ⟨a,j,h,eq⟩ := outNew_surj rho c (((outSplit rho c hc).act x).word i)
  have he := out_split_letters rho c hc x i
  rw [←eq,outNew_old] at he
  have ht := (out_split_vertices rho c hc x i).2
  rw [←eq,outNew_dst] at ht
  subst a
  subst j
  exact eq.symm

include hc in
theorem out_generator (i : Fin d) :
    Dim.map (pull rho) (outStep rho c hc).forward (Dim.stage A 0 (unitVec i)) =
      Dim.stage (outGraph rho c) 0 (fun j => if i=rho j then 1 else 0) := by
  rw [Dim.map_stage,Copies.row (pull_copies rho)]

end Out

section In
variable (rho : Fin e → Fin d) (c : Arrow A → Fin e)
variable (hc : ∀ a : Arrow A, rho (c a)=a.dst)

def inV : Mat (OrbitCount.alphabet A).length e := push (fun j => c (read j))
def inR : Mat d e := (pull (arrowsrc A)).thenM (inV c)
def inGraph : Mat e e := (push rho).thenM (inR c)

include hc in
theorem in_factors : (inR c).thenM (push rho)=A := by
  have H : (inV c).thenM (push rho)=push (arrowdst A) := by
    apply Mat.ext
    apply funext
    apply Mat.by_rows
    intro i
    change push rho (inV c (unitVec i))=push (arrowdst A) (unitVec i)
    unfold inV push
    rw [Mat.fromRows_unit,Mat.fromRows_unit,Mat.fromRows_unit]
    rw [hc]
    rfl
  change (pull (arrowsrc A)).thenM ((inV c).thenM (push rho)) = A
  rw [H,old_factor]

def inStep : SE A (inGraph rho c) (inR c) (push rho) 1 :=
  elementary_of_factors _ _ (in_factors rho c hc) rfl

theorem middleIn_collapse : Collapse (inV c) (fun j => c (read j)) := push_collapse _

def inLabel (a : Arrow A) : Arrow (inR c) :=
  pack rfl ⟨Copies.arrow (pull_copies (arrowsrc A)) (name a),Collapse.arrow (middleIn_collapse c) (name a),rfl⟩

theorem inLabel_src (a : Arrow A) : (inLabel c a).src = a.src := by
  change (read (name a)).src=_
  rw [read_name]

theorem inLabel_dst (a : Arrow A) : (inLabel c a).dst = c a := by
  change c (read (name a))=_
  rw [read_name]

def inUnlabel (a : Arrow (inR c)) : Arrow A :=
  read (unpack rfl a).left.dst

theorem in_left (a : Arrow A) : inUnlabel c (inLabel c a)=a := by
  unfold inUnlabel inLabel
  rw [unpack_pack]
  exact read_name _

theorem in_right (a : Arrow (inR c)) : inLabel c (inUnlabel c a)=a := by
  unfold inLabel inUnlabel
  have H := congrArg (pack (rfl : (pull (arrowsrc A)).thenM (inV c)=inR c)) <|
    (show (⟨Copies.arrow (pull_copies (arrowsrc A)) (name (read (unpack rfl a).left.dst)),
        Collapse.arrow (middleIn_collapse c) (name (read (unpack rfl a).left.dst)),rfl⟩ : Tile (pull (arrowsrc A)) (inV c)) = unpack rfl a from by
          apply tile_ext
          · change Copies.arrow (pull_copies (arrowsrc A)) (name (read (unpack rfl a).left.dst)) = _
            rw [name_read]
            exact Copies.unique _ _
          · change Collapse.arrow (middleIn_collapse c) (name (read (unpack rfl a).left.dst)) = _
            rw [name_read,(unpack rfl a).ok]
            exact Collapse.unique _ _)
  exact H.trans (pack_unpack _ _)

def inNames : FactorNames A (inR c) (push rho) where
  decode a := ⟨inLabel c a,Collapse.arrow (push_collapse rho) (c a),inLabel_dst c a⟩
  encode t := inUnlabel c t.left
  left a := in_left c a
  right t := by
    apply tile_ext
    · exact in_right c t.left
    · change Collapse.arrow (push_collapse rho) (c (inUnlabel c t.left)) = _
      have h := inLabel_dst c (inUnlabel c t.left)
      rw [in_right] at h
      rw [← h,t.ok]
      exact Collapse.unique _ _
  src a := inLabel_src c a
  dst a := hc a

def inNamesNew : FactorNames (inGraph rho c) (push rho) (inR c) :=
  ⟨unpack rfl,pack rfl,pack_unpack _,unpack_pack _,fun x => (fields rfl x).1,fun x => (fields rfl x).2⟩

def inSplit : BlockIso A (inGraph rho c) :=
  (named (inStep rho c hc).flip (inNamesNew rho c) (inNames rho c hc)).flip

theorem in_split_tracks : Tracks (Dim.delay ∘ Dim.map (inR c) (inStep rho c hc).forward) (inSplit rho c hc).act :=
  in_tracks (inStep rho c hc) (inNames rho c hc) (inNamesNew rho c)

/-- Exact physical in-split code, retaining previous-arrow class and
the current old arrow name. The old label is never advanced. -/
theorem in_split_letters (x : Point A) (i : Int) :
    inUnlabel c ((inNamesNew rho c).decode (((inSplit rho c hc).act x).word i)).right =
      x.word i := by
  have H := (in_physical (inStep rho c hc) (inNames rho c hc) (inNamesNew rho c) x i).2
  change ((inNamesNew rho c).decode (((inSplit rho c hc).act x).word i)).right = _ at H
  rw [H]
  exact in_left c _

theorem in_split_vertices (x : Point A) (i : Int) :
    (((inSplit rho c hc).act x).word i).src=c (x.word (i-1)) ∧
    (((inSplit rho c hc).act x).word i).dst=c (x.word i) := by
  have H := in_physical (inStep rho c hc) (inNames rho c hc) (inNamesNew rho c) x i
  have hs := congrArg (fun t => t.src) H.1
  have ht := congrArg (fun t => t.dst) H.2
  change ((inNamesNew rho c).decode (((inSplit rho c hc).act x).word i)).left.src = _ at hs
  change ((inNamesNew rho c).decode (((inSplit rho c hc).act x).word i)).right.dst = _ at ht
  rw [(inNamesNew rho c).src] at hs
  rw [(inNamesNew rho c).dst] at ht
  exact ⟨hs,ht.trans (inLabel_dst c _)⟩

/-- Explicit enumeration of all resulting named insplit arrows:
an old arrow and a source copy of its old source. -/
def inNewArrow (a : Arrow A) (j : Fin e) (h : rho j=a.src) : Arrow (inGraph rho c) :=
  pack rfl ⟨Collapse.arrow (push_collapse rho) j,inLabel c a,h.trans (inLabel_src c a).symm⟩

theorem inNew_src (a : Arrow A) (j : Fin e) (h : rho j=a.src) :
    (inNewArrow rho c a j h).src=j := rfl

theorem inNew_dst (a : Arrow A) (j : Fin e) (h : rho j=a.src) :
    (inNewArrow rho c a j h).dst=c a := inLabel_dst c a

theorem inNew_old (a : Arrow A) (j : Fin e) (h : rho j=a.src) :
    inUnlabel c ((inNamesNew rho c).decode (inNewArrow rho c a j h)).right=a := by
  change inUnlabel c (unpack rfl (pack rfl (⟨Collapse.arrow (push_collapse rho) j,inLabel c a,
    h.trans (inLabel_src c a).symm⟩ : Tile (push rho) (inR c)))).right = _
  rw [unpack_pack]
  exact in_left c _

theorem inNew_surj (y : Arrow (inGraph rho c)) :
    ∃ (a : Arrow A) (j : Fin e) (h : rho j=a.src), inNewArrow rho c a j h=y := by
  let t := (inNamesNew rho c).decode y
  let a := inUnlabel c t.right
  let j := t.left.src
  have H := inLabel_src c a
  change (inLabel c (inUnlabel c t.right)).src=a.src at H
  rw [in_right] at H
  have h : rho j=a.src := (Collapse.parent (push_collapse rho) t.left).symm.trans (t.ok.trans H)
  refine ⟨a,j,h,?_⟩
  have eq : (⟨Collapse.arrow (push_collapse rho) j,inLabel c a,h.trans (inLabel_src c a).symm⟩ : Tile (push rho) (inR c))=t := by
    apply tile_ext
    · exact Collapse.unique (push_collapse rho) _
    · exact in_right c t.right
  unfold inNewArrow
  rw [eq]
  exact (inNamesNew rho c).left y

theorem inNew_inj (a b : Arrow A) (j k : Fin e) (h : rho j=a.src) (g : rho k=b.src)
    (eq : inNewArrow rho c a j h=inNewArrow rho c b k g) : a=b ∧ j=k := by
  have H := congrArg (fun y => inUnlabel c ((inNamesNew rho c).decode y).right) eq
  have G := congrArg (fun y => y.src) eq
  exact ⟨(inNew_old rho c a j h).symm.trans (H.trans (inNew_old rho c b k g)),G⟩

include hc in
theorem in_split_word (x : Point A) (i : Int) :
    ((inSplit rho c hc).act x).word i =
      inNewArrow rho c (x.word i) (c (x.word (i-1)))
        ((hc _).trans (by have := x.next (i-1); rwa [show i-1+1=i by omega] at this)) := by
  obtain ⟨a,j,h,eq⟩ := inNew_surj rho c (((inSplit rho c hc).act x).word i)
  have he := in_split_letters rho c hc x i
  rw [←eq,inNew_old] at he
  have hs := (in_split_vertices rho c hc x i).1
  rw [←eq,inNew_src] at hs
  subst a
  subst j
  exact eq.symm

include hc in
theorem in_generator (j : Fin e) :
    (Dim.delay ∘ Dim.map (inR c) (inStep rho c hc).forward) (Dim.stage A 0 (unitVec (rho j))) =
      Dim.stage (inGraph rho c) 0 (unitVec j) :=
  in_vertex (inStep rho c hc) (push_collapse rho) j

end In

end
end SFTDimension.NamedSplitConstruction

#print axioms SFTDimension.NamedSplitConstruction.out_factors
#print axioms SFTDimension.NamedSplitConstruction.in_factors
#print axioms SFTDimension.NamedSplitConstruction.outNew_surj
#print axioms SFTDimension.NamedSplitConstruction.inNew_surj
#print axioms SFTDimension.NamedSplitConstruction.out_split_word
#print axioms SFTDimension.NamedSplitConstruction.in_split_word
#print axioms SFTDimension.NamedSplitConstruction.out_split_tracks
#print axioms SFTDimension.NamedSplitConstruction.in_split_tracks
#print axioms SFTDimension.NamedSplitConstruction.out_generator
#print axioms SFTDimension.NamedSplitConstruction.in_generator
