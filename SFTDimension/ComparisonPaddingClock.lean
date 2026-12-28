import SFTDimension.ComparisonPaddingExpressions

/-! The two blocks of the augmented countdown are consecutive in the
original numbering, even when the clock height is chosen later. The
rank equality `(d+a)*H=d*H+a*H` changes types only. -/
namespace SFTDimension.Signed.Countdown.ComparisonPadding
open LayerSymbol.Poly RelativeRankDescent RelationTail StationarySum
open CutStrip
variable {d a H : Nat}

def castVec {x y : Nat} (h : x=y) (v : Vec x) : Vec y := fun i=>v (i.cast h.symm)

def castZ {x y z t : Nat} (h : x=y) (k : z=t) (A : ZMat x z) : ZMat y t := by
  subst y; subst t; exact A

theorem castZ_apply {x y z t : Nat} (h : x=y) (k : z=t) (A : ZMat x z) (v : Vec x) :
    castZ h k A (castVec h v)=castVec k (A v) := by subst y; subst t; rfl

theorem castVec_inv {x y : Nat} (h : x=y) (v : Vec x) : castVec h.symm (castVec h v)=v := by subst y; rfl

theorem castVec_unit {x y : Nat} (h : x=y) (i : Fin x) : castVec h (unitVec i)=unitVec (i.cast h) := by subst y; rfl

theorem castZ_entry {x y z t : Nat} (h : x=y) (k : z=t) (A : ZMat x z) (i : Fin y) (j : Fin t) :
    (castZ h k A).entry i j=A.entry (i.cast h.symm) (j.cast k.symm) := by subst y; subst t; rfl

theorem castZ_inv {x y z t : Nat} (h : x=y) (k : z=t) (A : ZMat x z) :
    castZ h.symm k.symm (castZ h k A)=A := by subst y;subst t;rfl

def castWalk {x y z t k : Nat} (h : x=y) (l : z=t) {A : ZMat x x} {B : ZMat z z} {P : ZMat x z}
    (w : Walk A B P k) : Walk (castZ h h A) (castZ l l B) (castZ h l P) k := by
  subst y;subst t;exact w

@[simp] theorem castWalk_value {x y z t k : Nat} (h : x=y) (l : z=t) {A : ZMat x x} {B : ZMat z z} {P : ZMat x z}
    (w : Walk A B P k) (n : Nat) : (castWalk h l w).value n=w.value n := by subst y;subst t;rfl

def castStage {x y : Nat} (h : x=y) (v : Staged x) : Staged y := (v.1,castVec h v.2)

theorem castSame {x y : Nat} (h : x=y) (A : ZMat x x) {u v : Staged x} (eq : same A u v) :
    same (castZ h h A) (castStage h u) (castStage h v) := by subst y; exact eq

theorem castEval {x y m : Nat} (h : x=y) (A : ZMat x x) (g : Fin m→Vec x) (X : Expr m) :
    X.eval (castZ h h A) (fun i=>castVec h (g i))=castStage h (X.eval A g) := by subst y; rfl

abbrev rankEq (d a H : Nat) : (d+a)*H=d*H+a*H := Nat.add_mul d a H

@[simp] theorem coord_flat_left (i : Fin d) (h : Fin H) :
    (coord (left (a:=a) i) h).cast (rankEq d a H)=left (coord i h) := by
  apply Fin.ext; rfl

@[simp] theorem coord_flat_right (i : Fin a) (h : Fin H) :
    (coord (right (d:=d) i) h).cast (rankEq d a H)=right (coord i h) := by
  apply Fin.ext
  change H*(d+i.val)+h.val=d*H+(H*i.val+h.val)
  rw [Nat.mul_add,Nat.mul_comm H d,Nat.add_assoc]

@[simp] theorem flat_left_cast (pos : 0<H) (u : Index d H) :
    (left (a:=a*H) u).cast (rankEq d a H).symm=coord (left (chain pos u)) (TwoTailBoundary.second pos u) := by
  apply Fin.ext
  have t := congrArg Fin.val (TwoTailBoundary.pair_split pos u)
  exact t.symm

@[simp] theorem flat_right_cast (pos : 0<H) (u : Index a H) :
    (right (d:=d*H) u).cast (rankEq d a H).symm=coord (right (chain pos u)) (TwoTailBoundary.second pos u) := by
  apply Fin.ext
  have t := congrArg Fin.val (coord_flat_right (d:=d) (chain pos u) (TwoTailBoundary.second pos u))
  simp only [TwoTailBoundary.pair_split] at t
  exact t.symm

@[simp] theorem flat_base_left (pos : 0<H) (i : Fin d) :
    castVec (rankEq d a H) (baseVec pos (left i))=embedVec (baseVec pos i) := by
  rw [baseVec,castVec_unit,base,coord_flat_left]
  funext j; cases j using Fin.addCases <;> simp [embedVec,baseVec,base,unitVec]

@[simp] theorem flat_base_right (pos : 0<H) (i : Fin a) :
    castVec (rankEq d a H) (baseVec pos (right i))=join (fun _=>0) (baseVec pos i) := by
  rw [baseVec,castVec_unit,base,coord_flat_right]
  funext j; cases j using Fin.addCases <;> simp [baseVec,base,unitVec]

theorem clock_sum (pos : 0<H) (M : Table d) (C : Table a) :
    castZ (rankEq d a H) (rankEq d a H) (clock pos (tableSum M C))=sumZ (clock pos M) (clock pos C) := by
  apply LateShear.zmat_ext
  intro i j
  rw [castZ_entry]
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rename_i i j
    change (clock pos (tableSum M C)).entry ((left i).cast _) ((left j).cast _)=join (clock pos M (first (unitVec (left i)))) (clock pos C (last (unitVec (left i)))) (left j)
    rw [first_unit_left,join_left,←ZMat.entry]
    simp [clock_entry,flat_left_cast pos,tableSum_ll]
  · rename_i i j
    change (clock pos (tableSum M C)).entry ((left i).cast _) ((right j).cast _)=join (clock pos M (first (unitVec (left i)))) (clock pos C (last (unitVec (left i)))) (right j)
    simp [clock_entry,flat_left_cast pos,flat_right_cast pos]
  · rename_i i j
    change (clock pos (tableSum M C)).entry ((right i).cast _) ((left j).cast _)=join (clock pos M (first (unitVec (right i)))) (clock pos C (last (unitVec (right i)))) (left j)
    simp [clock_entry,flat_left_cast pos,flat_right_cast pos]
  · rename_i i j
    change (clock pos (tableSum M C)).entry ((right i).cast _) ((right j).cast _)=join (clock pos M (first (unitVec (right i)))) (clock pos C (last (unitVec (right i)))) (right j)
    rw [last_unit_right,join_right,←ZMat.entry]
    simp [clock_entry,flat_right_cast pos]

#print axioms clock_sum
#print axioms flat_base_left
#print axioms flat_base_right
end SFTDimension.Signed.Countdown.ComparisonPadding
