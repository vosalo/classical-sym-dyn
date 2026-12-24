import SFTDimension.Strong
import SFTDimension.Path
import SFTDimension.Bipartite

/-! Elementary time-one SSE for a physical recut.  All matrices may
include isolated padding vertices.  Row conventions throughout. -/
namespace SFTDimension.TrackedRecut
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Dim Bipartite
variable {d e f : Nat}

def en (A : Mat d e) (i : Fin d) (j : Fin e) : Int := A (unitVec i) j

theorem en_nonneg (A : Mat d e) (i j) : 0 ≤ en A i j :=
  A.pos _ (by intro k; unfold unitVec; split <;> omega) j

theorem mat_ext {A B : Mat d e} (h : ∀ i j, en A i j = en B i j) : A = B := by
  apply Mat.ext
  exact funext (Mat.by_rows (fun i => funext (h i)))

def rows (r : Fin d → Vec e) (h : ∀ i j, 0 ≤ r i j) : Mat d e := Mat.fromRows r h

@[simp] theorem en_rows (r : Fin d → Vec e) (h) (i j) :
    en (rows r h) i j = r i j := by simp [en,rows,Mat.fromRows_unit]

def tr (A : Mat d e) : Mat e d := rows (fun i j => en A j i) (fun i j => en_nonneg A j i)

@[simp] theorem en_tr (A : Mat d e) (i j) : en (tr A) i j = en A j i := en_rows _ _ _ _

@[simp] theorem tr_tr (A : Mat d e) : tr (tr A) = A := by
  apply mat_ext; simp

theorem en_mul (A : Mat d e) (B : Mat e f) (i j) :
    en (A.thenM B) i j = ((List.finRange e).map (fun k => en A i k * en B k j)).sum := by
  rw [en,← mult_cast, mul_sum]
  induction List.finRange e with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_mul,mult_cast,ih,en]

theorem tr_mul (A : Mat d e) (B : Mat e f) :
    tr (A.thenM B) = (tr B).thenM (tr A) := by
  apply mat_ext
  intro i j
  rw [en_tr,en_mul,en_mul]
  simp only [en_tr,Int.mul_comm]

/-- A row of A is a finite integer combination of its basis rows. -/
theorem apply_entries (A : Mat d e) (x : Vec d) (j : Fin e) :
    A x j = ((List.finRange d).map (fun k => x k * en A k j)).sum := by
  have h : A = rows (en A) (en_nonneg A) := by
    apply mat_ext; intro i j; simp
  conv => lhs; rw [h]
  rfl

theorem sum_delta (l : List (Fin d)) (h : l.Nodup) (i : Fin d) (g : Fin d → Int) :
    (l.map (fun k => if k = i then g k else 0)).sum = if i ∈ l then g i else 0 := by
  induction l with
  | nil => simp
  | cons k l ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp h
    by_cases b : k=i
    · subst k; simp [ih nd,nm]
    · simp [ih nd,b,Ne.symm b]

theorem fin_nd (d : Nat) : (List.finRange d).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

theorem sum_basis (i : Fin d) (g : Fin d → Int) :
    ((List.finRange d).map (fun k => if k=i then g k else 0)).sum = g i := by
  rw [sum_delta _ (fin_nd _)]; simp

/-- All other rows unchanged, replace one row by a given nonnegative vector. -/
def replace (p : Fin d) (v : Vec d) (hp : Pos v) : Mat d d where
  act x j := (if p=j then 0 else x j) + x p * v j
  add x y j := by dsimp; rw [Int.add_mul]; split <;> omega
  pos x hx j := Int.add_nonneg (by by_cases b : p=j <;> simp [b, hx j]) (Int.mul_nonneg (hx p) (hp j))

@[simp] theorem replace_unit (p : Fin d) (v : Vec d) (hp : Pos v) (i : Fin d) :
    replace p v hp (unitVec i) = if i=p then v else unitVec i := by
  funext j
  by_cases a : i=p
  · subst i; by_cases b : p=j <;> simp [replace,unitVec,b]
  · by_cases b : p=j
    · subst j; simp [replace,unitVec,a,Ne.symm a]
    · simp [replace,unitVec,a,b]

/-- Split off a single arrival from p to j.  w is an isolated spare vertex.
The vertex z has one incoming edge, from p.  The recut replaces the
selected p→j by all j-successors at z, with z one tick after p. -/
structure Setup (A : Mat d d) (p j z w : Fin d) : Prop where
  pj : p ≠ j
  pz : p ≠ z
  pw : p ≠ w
  jz : j ≠ z
  jw : j ≠ w
  zw : z ≠ w
  has : 1 ≤ en A p j
  inZ : ∀ i, en A i z = if i=p then 1 else 0
  inW : ∀ i, en A i w = 0
  outW : ∀ i, en A w i = 0

variable {A : Mat d d} {p j z w : Fin d} (h : Setup A p j z w)

def Q : Mat d d := rows
  (fun i k => en A i k - (if i=p ∧ k=j then 1 else 0) +
             (if i=p ∧ k=w then 1 else 0))
  (by
    intro i k
    have nn := en_nonneg A i k
    change 0 ≤ en A i k - (if i=p ∧ k=j then 1 else 0) + (if i=p ∧ k=w then 1 else 0)
    by_cases t : i=p ∧ k=j
    · have hh : 1 ≤ en A i k := by rw [t.1,t.2]; exact h.has
      rw [if_pos t]; split <;> omega
    · rw [if_neg t]; split <;> omega)

def P (_h : Setup A p j z w) : Mat d d := replace w (unitVec j) (by intro k; unfold unitVec; split <;> omega)

def splitGraph : Mat d d := (P h).thenM (Q h)

theorem qp : (Q h).thenM (P h) = A := by
  apply mat_ext
  intro i k
  change (if w=k then 0 else en (Q h) i k) + en (Q h) i w * unitVec j k = _
  simp only [Q,en_rows]
  by_cases a : i=p <;> by_cases b : k=j <;> by_cases c : k=w
  all_goals
    simp_all [a,b,c,h.inW,h.jw,Ne.symm h.jw,unitVec]
    try omega

theorem split_row (i k) :
    en (splitGraph h) i k = en (Q h) (if i=w then j else i) k := by
  change Q h (P h (unitVec i)) k = _
  rw [P,replace_unit]
  split <;> simp_all [en]

theorem split_inZ (i : Fin d) : en (splitGraph h) i z = if i=p then 1 else 0 := by
  rw [split_row]
  simp only [Q,en_rows,h.inZ,h.jz.symm,h.zw,false_and,and_false,if_false,Int.sub_zero,Int.add_zero]
  by_cases a : i=w
  · subst i; simp [h.pw.symm,h.pj.symm]
  · simp [a]

theorem split_inW (i : Fin d) : en (splitGraph h) i w = if i=p then 1 else 0 := by
  rw [split_row]
  simp only [Q,en_rows,h.inW,h.jw.symm,and_false,if_false,and_true,Int.zero_sub,Int.zero_add]
  by_cases a : i=w
  · subst i; simp [h.pw.symm,h.pj.symm]
  · simp [a]

def U (z w : Fin d) : Mat d d where
  act x k := (if k=w then 0 else x k) + (if k=w then x z else 0)
  add x y k := by dsimp; split <;> simp
  pos x hx k := by dsimp; split <;> simp [hx k,hx z]

-- Unlike U, the next map adds the w-coordinate to z and clears w.
def V : Mat d d := rows (fun i k => if k=w then 0 else en (splitGraph h) i k)
  (by intro i k; dsimp; split <;> simp [en_nonneg])

theorem vu : (V h).thenM (U z w) = splitGraph h := by
  apply mat_ext
  intro i k
  change (if k=w then 0 else en (V h) i k) +
    (if k=w then en (V h) i z else 0) = _
  simp only [V,en_rows,h.zw,if_false]
  by_cases e : k=w
  · subst k; simp [split_inZ,split_inW,h.zw]
  · simp [e]

def recut : Mat d d := (U z w).thenM (V h)

theorem recut_row (i k : Fin d) :
    en (recut h) i k =
      if i=w ∨ k=w then 0 else
        en A i k - (if i=p ∧ k=j then 1 else 0) +
          (if i=z then en A j k else 0) := by
  have he : U z w (unitVec i) = fun k =>
      (if i=w then 0 else unitVec i k) + (if i=z then unitVec w k else 0) := by
    funext k
    by_cases iw : i=w <;> by_cases iz : i=z <;> by_cases kw : k=w
    all_goals simp_all [U,unitVec,h.zw,Ne.symm h.zw,eq_comm (a:=w)]
  change V h (U z w (unitVec i)) k = _
  rw [he,(V h).add]
  by_cases iw : i=w
  · subst i; simp [h.zw.symm]
  · by_cases iz : i=z
    · subst i
      simp only [h.zw,if_false,if_true,false_or]
      change en (V h) z k + en (V h) w k = _
      simp only [V,en_rows,split_row,Q]
      simp only [h.zw,if_false,if_true,en_rows,h.pz.symm,h.pj.symm,false_and,Int.sub_zero,Int.add_zero]
      by_cases kw : k=w <;> simp [kw,h.inW,h.jw,h.jw.symm]
    · simp only [iw,iz,if_false,false_or,Mat.zero,Int.add_zero]
      change en (V h) i k = _
      simp only [V,en_rows,split_row,Q,iw,if_false,en_rows]
      by_cases kw : k=w <;> simp [kw,h.inW]

def cut₁ : SE A (splitGraph h) (Q h) (P h) 1 :=
  elementary_of_factors _ _ (qp h) rfl

def cut₂ : SE (splitGraph h) (recut h) (V h) (U z w) 1 :=
  elementary_of_factors _ _ (vu h) rfl

def trCut₁ : SE (tr A) (tr (splitGraph h)) (tr (P h)) (tr (Q h)) 1 :=
  elementary_of_factors _ _ (by rw [← tr_mul,qp]) (by rw [← tr_mul]; rfl)

def trCut₂ : SE (tr (splitGraph h)) (tr (recut h)) (tr (U z w)) (tr (V h)) 1 :=
  elementary_of_factors _ _ (by rw [← tr_mul,vu]) (by rw [← tr_mul]; rfl)

/-- Row regrouping: keep every old vertex class other than the two auxiliary
vertices.  The two delay corrections give exactly physical time. -/
theorem row_recut :
    ∃ F : Iso A (recut h), Path A (recut h) F.act ∧
      ∀ i, i ≠ z → i ≠ w →
        F.act (stage A 0 (unitVec i)) = stage (recut h) 0 (unitVec i) := by
  let F := SE.iso (k:=1) (l:=0) (cut₁ h)
  let G := SE.iso (k:=1) (l:=0) (cut₂ h)
  refine ⟨F.thenIso G,?_,?_⟩
  · exact (Path.edge (cut₁ h)).append (Path.late_path _ 1) |>.append
      ((Path.edge (cut₂ h)).append (Path.late_path _ 1))
  · intro i iz iw
    have e₁ : Q h (unitVec i) = splitGraph h (unitVec i) := by
      funext k; change en (Q h) i k = en (splitGraph h) i k; rw [split_row,if_neg iw]
    have e₂ : V h (unitVec i) = recut h (unitVec i) := by
      funext k
      change en (V h) i k = en (recut h) i k
      rw [recut_row]
      simp only [V,en_rows,split_row,iw,iz,if_false,false_or,Q,Int.add_zero]
      by_cases kw : k=w <;> simp [kw,iw]
    change G.act (F.act (stage A 0 (unitVec i))) = _
    have a : F.act (stage A 0 (unitVec i)) = stage (splitGraph h) 0 (unitVec i) := by
      rw [show F.act (stage A 0 (unitVec i)) = stage (splitGraph h) 1 (Q h (unitVec i)) from
        map_rep _ (cut₁ h).forward 1 0 (unitVec i),e₁]
      exact stage_move 0 1 _
    rw [a]
    rw [show G.act (stage (splitGraph h) 0 (unitVec i)) = stage (recut h) 1 (V h (unitVec i)) from
      map_rep _ (cut₂ h).forward 1 0 (unitVec i),e₂]
    exact stage_move 0 1 _

/-- Predecessor regrouping is not merely some conjugacy.  On the
transposed presentations the two forward factors send the target j
to j plus the next chain state z, leaving all other base classes fixed. -/
theorem col_recut :
    ∃ F : Iso (tr A) (tr (recut h)), Path (tr A) (tr (recut h)) F.act ∧
      ∀ i, i ≠ z → i ≠ w →
        F.act (stage (tr A) 0 (unitVec i)) =
          stage (tr (recut h)) 0 (fun k => unitVec i k + (if i=j then unitVec z k else 0)) := by
  let F := SE.iso (k:=0) (l:=1) (trCut₁ h)
  let G := SE.iso (k:=0) (l:=1) (trCut₂ h)
  refine ⟨F.thenIso G,(Path.edge (trCut₁ h)).append (Path.edge (trCut₂ h)),?_⟩
  intro i iz iw
  have Prow : tr (P h) (unitVec i) =
      fun k => unitVec i k + (if i=j then unitVec w k else 0) := by
    funext k
    change en (tr (P h)) i k = _
    rw [en_tr]
    change replace w (unitVec j) (by intro k; unfold unitVec; split <;> omega) (unitVec k) i = _
    rw [replace_unit]
    by_cases kw : k=w <;> by_cases ij : i=j
    all_goals simp_all [unitVec,eq_comm (a:=w)]
    all_goals first | exact Ne.symm ij | split <;> simp_all [eq_comm]
  have Urow : ∀ a : Fin d, tr (U z w) (unitVec a) = if a=w then unitVec z else unitVec a := by
    intro a; funext k
    change en (tr (U z w)) a k = _
    rw [en_tr]
    change (if a=w then 0 else unitVec k a) + (if a=w then unitVec k z else 0) = _
    by_cases aw : a=w <;> simp [aw,unitVec,eq_comm (a:=a),eq_comm (a:=z)]
  change G.act (F.act (stage (tr A) 0 (unitVec i))) = _
  rw [show F.act (stage (tr A) 0 (unitVec i)) = stage (tr (splitGraph h)) 0 (tr (P h) (unitVec i)) from map_rep _ (trCut₁ h).forward 0 0 _,
    show G.act (stage (tr (splitGraph h)) 0 (tr (P h) (unitVec i))) = stage (tr (recut h)) 0 (tr (U z w) (tr (P h) (unitVec i))) from map_rep _ (trCut₂ h).forward 0 0 _,Prow]
  congr 1
  funext k
  rw [Mat.add,Urow]
  by_cases ij : i=j <;> simp [ij,Urow,iw,h.jw]
end SFTDimension.TrackedRecut
