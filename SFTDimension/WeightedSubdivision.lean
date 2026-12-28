import SFTDimension.NamedTraversal

/-!
Physical-time state splittings with independent edge names on both sides.
Out-splitting is the forward elementary regrouping; in-splitting is the
inverse of the reverse regrouping. We track the same symbolic map and
ordered dimension action, including the inverse-time offset.
-/
namespace SFTDimension.WeightedSubdivision
open Bipartite PeriodicAction

variable {d e : Nat} {A : Mat d d} {B : Mat e e}
variable {R : Mat d e} {S : Mat e d}

/-- Incidence for duplicating vertices. There is exactly one old
vertex for each new vertex (unused new vertices are allowed). -/
def Copies (R : Mat d e) (rho : Fin e → Fin d) : Prop :=
  ∀ i j, mult R i j = if i = rho j then 1 else 0

/-- Incidence for collapsing the duplicated vertices. -/
def Collapse (S : Mat e d) (rho : Fin e → Fin d) : Prop :=
  ∀ j i, mult S j i = if i = rho j then 1 else 0

namespace Copies

theorem parent {rho : Fin e → Fin d} (h : Copies R rho) (x : Arrow R) :
    x.src = rho x.dst := by
  by_cases eq : x.src = rho x.dst
  · exact eq
  · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq x.copy.isLt ((h x.src x.dst).trans (if_neg eq))))

def arrow {rho : Fin e → Fin d} (h : Copies R rho) (j : Fin e) : Arrow R :=
  ⟨rho j,j,⟨0,by rw [h,if_pos rfl]; omega⟩⟩

theorem unique {rho : Fin e → Fin d} (h : Copies R rho) (x : Arrow R) :
    arrow h x.dst = x := by
  rcases x with ⟨i,j,k⟩
  have eq : i = rho j := parent h (⟨i,j,k⟩ : Arrow R)
  subst i
  have hk : k.val < 1 := Nat.lt_of_lt_of_eq k.isLt ((h _ _).trans (if_pos rfl))
  change (⟨rho j,j,_⟩ : Arrow R) = ⟨rho j,j,k⟩
  congr 1
  apply Fin.ext
  change 0 = k.val
  omega

theorem row {rho : Fin e → Fin d} (h : Copies R rho) (i : Fin d) :
    R (unitVec i) = fun j => if i = rho j then 1 else 0 := by
  funext j
  rw [← mult_cast,h]
  split <;> rfl

end Copies

namespace Collapse

theorem parent {rho : Fin e → Fin d} (h : Collapse S rho) (x : Arrow S) :
    x.dst = rho x.src := by
  by_cases eq : x.dst = rho x.src
  · exact eq
  · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq x.copy.isLt ((h x.src x.dst).trans (if_neg eq))))

def arrow {rho : Fin e → Fin d} (h : Collapse S rho) (j : Fin e) : Arrow S :=
  ⟨j,rho j,⟨0,by rw [h,if_pos rfl]; omega⟩⟩

theorem unique {rho : Fin e → Fin d} (h : Collapse S rho) (x : Arrow S) :
    arrow h x.src = x := by
  rcases x with ⟨j,i,k⟩
  have eq : i = rho j := parent h (⟨j,i,k⟩ : Arrow S)
  subst i
  have hk : k.val < 1 := Nat.lt_of_lt_of_eq k.isLt ((h _ _).trans (if_pos rfl))
  change (⟨j,rho j,_⟩ : Arrow S) = ⟨j,rho j,k⟩
  congr 1
  apply Fin.ext
  change 0 = k.val
  omega

theorem row {rho : Fin e → Fin d} (h : Collapse S rho) (j : Fin e) :
    S (unitVec j) = unitVec (rho j) := by
  funext i
  rw [← mult_cast,h]
  by_cases eq : i = rho j
  · rw [if_pos eq]
    simp [unitVec,eq]
  · rw [if_neg eq]
    simp [unitVec,Ne.symm eq]

end Collapse

section Out
variable (h : SE A B R S 1) (a : FactorNames A R S) (b : FactorNames B S R)
variable {rho : Fin e → Fin d} (c : Copies R rho)

/-- Forget the source and destination copies of an outsplit edge.
Its S-half records the original edge. -/
def outTile (u : Arrow S) : Tile R S :=
  ⟨Copies.arrow c u.src,u,rfl⟩

def outForget (y : Arrow B) : Arrow A :=
  a.encode (outTile c (b.decode y).left)

theorem outForget_src (y : Arrow B) : (outForget a b c y).src = rho y.src := by
  have e := a.src (outForget a b c y)
  rw [outForget,a.right] at e
  have q := b.src y
  exact e.symm.trans (congrArg rho q)

theorem outForget_dst (y : Arrow B) : (outForget a b c y).dst = rho y.dst := by
  have e := a.dst (outForget a b c y)
  rw [outForget,a.right] at e
  exact e.symm.trans (((b.decode y).ok.trans (Copies.parent c (b.decode y).right)).trans
    (congrArg rho (b.dst y)))

/-- The outsplit's named code projects at the original time. -/
theorem outForget_act (x : Point A) (i : Int) :
    outForget a b c (((named h a b).act x).word i) = x.word i := by
  unfold outForget
  rw [named_regroups h a b x i]
  have eq (t : Tile R S) : outTile c t.right = t := by
    rcases t with ⟨p,q,k⟩
    change (⟨Copies.arrow c q.src,q,rfl⟩ : Tile R S) = ⟨p,q,k⟩
    have e : Copies.arrow c q.src = p :=
      (congrArg (Copies.arrow c) k.symm).trans (Copies.unique c p)
    congr 1
  change a.encode (outTile c (a.decode (x.word i)).right) = x.word i
  rw [eq,a.left]

/-- The inverse code is one-symbol projection. -/
theorem outForget_inv (y : Point B) (i : Int) :
    ((named h a b).inv y).word i = outForget a b c (y.word i) := by
  have eq := outForget_act h a b c ((named h a b).inv y) i
  rw [(named h a b).right y] at eq
  exact eq.symm

/-- A proposed physical lift to the outsplit need only be shown to
project to the right names at the same time. This determines the lift
uniquely, and it has the claimed dimension action. -/
theorem out_lift {f : Point A → Point B}
    (lift : ∀ x i, outForget a b c ((f x).word i) = x.word i) :
    Tracks (Dim.map R h.forward) f := by
  have eq : f = (named h a b).act := by
    funext x
    have e : (named h a b).inv (f x) = x :=
      Point.ext (funext fun i => (outForget_inv h a b c (f x) i).trans (lift x i))
    exact ((named h a b).right (f x)).symm.trans (congrArg (named h a b).act e)
  rw [eq]
  exact named_tracks h a b

include c in
theorem out_tracks :
    Tracks (Dim.map R h.forward) (named h a b).act ∧
    (∀ i, Dim.map R h.forward (Dim.stage A 0 (unitVec i)) =
      Dim.stage B 0 (fun j => if i = rho j then 1 else 0)) := by
  refine ⟨named_tracks h a b,fun i => ?_⟩
  rw [Dim.map_stage,Copies.row c]

end Out

section In
variable (h : SE A B R S 1) (a : FactorNames A R S) (b : FactorNames B S R)
variable {rho : Fin e → Fin d} (c : Collapse S rho)

/-- Complete the R-label of a split arrow using its unique collapse
arrow at the end. This is the original arrow. -/
def inTile (u : Arrow R) : Tile R S :=
  ⟨u,Collapse.arrow c u.dst,rfl⟩

def inForget (y : Arrow B) : Arrow A :=
  a.encode (inTile c (b.decode y).right)

theorem inForget_src (y : Arrow B) : (inForget a b c y).src = rho y.src := by
  have e := a.src (inForget a b c y)
  rw [inForget,a.right] at e
  exact e.symm.trans (((b.decode y).ok.symm.trans (Collapse.parent c (b.decode y).left)).trans
    (congrArg rho (b.src y)))

theorem inForget_dst (y : Arrow B) : (inForget a b c y).dst = rho y.dst := by
  have e := a.dst (inForget a b c y)
  rw [inForget,a.right] at e
  exact e.symm.trans (congrArg rho (b.dst y))

/-- The forward regrouping along the reverse elementary step is already
the physical projection, with zero anticipation. -/
theorem inForget_act (y : Point B) (i : Int) :
    ((named h.flip b a).act y).word i = inForget a b c (y.word i) := by
  have eq := named_regroups h.flip b a y i
  rw [← a.left (((named h.flip b a).act y).word i),eq]
  unfold inForget inTile
  have e : Collapse.arrow c (b.decode (y.word i)).right.dst =
    (b.decode (y.word (i+1))).left := by
    have H : (b.decode (y.word i)).right.dst = (b.decode (y.word (i+1))).left.src :=
      (b.dst _).trans ((y.next i).trans (b.src _).symm)
    exact (congrArg (Collapse.arrow c) H).trans (Collapse.unique c _)
  apply congrArg a.encode
  have ext (p q : Tile R S) (hl : p.left = q.left) (hr : p.right = q.right) : p = q := by
    rcases p with ⟨pl,pr,hp⟩
    rcases q with ⟨ql,qr,hq⟩
    simp only at hl hr
    subst ql; subst qr
    rfl
  exact ext _ _ rfl e.symm

/-- Similarly a proposed lift to the in-split is identified just by
its physical one-symbol projection. The inverse-time offset is
mandatory in the dimension map of such a lift. -/
theorem in_lift {f : Point A → Point B}
    (lift : ∀ x i, inForget a b c ((f x).word i) = x.word i) :
    Tracks (Dim.delay ∘ Dim.map R h.forward) f := by
  have eq : f = (named h.flip b a).inv := by
    funext x
    have e : (named h.flip b a).act (f x) = x :=
      Point.ext (funext fun i => (inForget_act h a b c (f x) i).trans (lift x i))
    exact ((named h.flip b a).left (f x)).symm.trans (congrArg (named h.flip b a).inv e)
  rw [eq]
  exact (named_tracks h.flip b a).reverse (U:=SE.iso (k:=0) (l:=1) h.flip)

/-- The in-split is the inverse of the above projection. Its dimension
map must be delayed by one unit of the original time. -/
theorem in_tracks :
    Tracks (Dim.delay ∘ Dim.map R h.forward) (named h.flip b a).inv :=
  (named_tracks h.flip b a).reverse (U:=SE.iso (k:=0) (l:=1) h.flip)

/-- Its output consists of the previous collapse label and the current
R-label, not of the current and next labels. -/
theorem in_physical (x : Point A) (i : Int) :
    (b.decode (((named h.flip b a).inv x).word i)).left =
      (a.decode (x.word (i-1))).right ∧
    (b.decode (((named h.flip b a).inv x).word i)).right =
      (a.decode (x.word i)).left := by
  let y := (named h.flip b a).inv x
  have H := (named h.flip b a).right x
  change (named h.flip b a).act y = x at H
  have eq₀ := named_regroups h.flip b a y i
  have eq₁ := named_regroups h.flip b a y (i-1)
  rw [H] at eq₀ eq₁
  have r : (a.decode (x.word i)).left = (b.decode (y.word i)).right :=
    congrArg Tile.left eq₀
  have s : (a.decode (x.word (i-1))).right = (b.decode (y.word (i-1+1))).left :=
    congrArg Tile.right eq₁
  rw [show i-1+1=i by omega] at s
  exact ⟨s.symm,r.symm⟩

include c in
/-- Every surviving copy has exactly the generator of its preimage
under the physical in-split map. This holds even in nonessential graphs. -/
theorem in_vertex (j : Fin e) :
    (Dim.delay ∘ Dim.map R h.forward) (Dim.stage A 0 (unitVec (rho j))) =
      Dim.stage B 0 (unitVec j) := by
  simp only [Function.comp_apply,Dim.map_stage,Dim.delay_stage]
  have e : R (unitVec (rho j)) = B (unitVec j) := by
    rw [← Collapse.row c j,h.sr]
    simp [Mat.pow_succ]
  rw [e]
  exact Dim.stage_move 0 1 _

end In
end SFTDimension.WeightedSubdivision
