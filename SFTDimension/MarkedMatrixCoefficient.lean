import SFTDimension.MarkedMatrixRoute

/-! Exact signed multiplicity of the polynomial increments retained by
the marked route. No choice of expansion order affects this value. -/
namespace SFTDimension.Rectangle.Positive.Coeff
variable {d n : Nat} {A B Y : Counts d}

theorem count_replicate_edge (m : Nat) (i j : Edge d) :
    (List.replicate m i).count j = if i=j then m else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ]
    by_cases h : i=j
    · subst j; rw [List.count_cons_self,ih]; simp
    · rw [List.count_cons_of_ne h,ih,if_neg h,if_neg h]

theorem count_copies (Y : Counts d) (l : List (Edge d)) (h : l.Nodup) (j : Edge d) :
    (copies Y l).count j = if j∈l then (Y j).toNat else 0 := by
  induction l with
  | nil => simp [copies]
  | cons i l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    change (List.replicate (Y i).toNat i ++ copies Y l).count j = _
    rw [List.count_append,count_replicate_edge,ih nd]
    by_cases eq : i=j
    · subst j; simp [ne]
    · simp [eq,Ne.symm eq]

theorem signed_multiplicity (a : Apply A B Y n) (j : Edge d) :
    ((pos Y n).count j : Int)-((neg Y n).count j : Int)=Y j := by
  unfold pos neg
  rw [count_copies _ _ (nodup d n),count_copies _ _ (nodup d n)]
  by_cases hj : j∈keys d n
  · rw [if_pos hj,if_pos hj]
    unfold minus
    omega
  · rw [if_neg hj,if_neg hj]
    rw [a.1 _ (by have := mt (mem_keys j).mpr hj; omega)]
    decide

end SFTDimension.Rectangle.Positive.Coeff

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open Rectangle Rectangle.Positive Rectangle.Positive.Coeff
open MergeRouteAction
variable {d h : Nat} {s : Fin d}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

/-- On a right step, the signed multiplicity is precisely the
transpose of the right polynomial coordinate change; left steps have
zero column substitution. -/
def rightCoeff {A B : Counts d} : LongStep h s A B → Counts d
  | .left .. => fun _=>0
  | .right P N .. => fun j => (P.count j : Int)-(N.count j : Int)

theorem step_right_exact {A B : Counts d} {Y : M Int d}
    (rect : Rectangular Y) (poly : Polynomial Y) (hd : 0<h)
    (delay : SeriesDeterminant.Delayed h Y)
    (supplier : ∀ j, ((I -ₘ adjacency A) ⊙ Y) s j = fun _=>0)
    (eq : (I -ₘ adjacency A) ⊙ (I +ₘ Y) = I -ₘ adjacency B) :
    ∃ p : LongStep (h-1) s A B, rightCoeff p = read_increment (transposeM Y) := by
  have et := congrArg transposeM eq
  rw [transpose_comp,transpose_add,transpose_sub,transpose_sub,transpose_I,
    transpose_adjacency,transpose_adjacency] at et
  have z : ∀ i j, transposeM Y i j 0=0 := fun i j=>delay j i 0 hd
  rw [←exact_increment z] at et
  obtain ⟨n,hn⟩ := read_increment_finite (transpose_poly poly)
  have st : ∀ i : Edge d, i.src=s → A i=B i := by
    rw [mul_add_right,right_id] at eq
    rintro ⟨i,j,k⟩ e
    change i=s at e; subst i
    have t := congrFun (congrFun (congrFun eq s) j) (k+1)
    rw [show (I -ₘ adjacency A +ₘ (I -ₘ adjacency A) ⊙ Y) s j (k+1) =
      (I -ₘ adjacency A) s j (k+1) + ((I -ₘ adjacency A) ⊙ Y) s j (k+1) from rfl,
      supplier,presentation_column,presentation_column] at t
    simp [SupplierWords.column] at t
    omega
  have a := matrix_apply hn et
  let p : LongStep (h-1) s A B :=
    .right _ _ (Coeff.rect a (read_increment_rect (transpose_rect rect))) st (algebra a)
      (by intro j hj
          apply Classical.byContradiction; intro hb
          exact (support a j).mp hj (delay j.dst j.src (j.extra+1) (by omega)))
  refine ⟨p,?_⟩
  funext j
  exact signed_multiplicity a j

#print axioms Rectangle.Positive.Coeff.signed_multiplicity
#print axioms step_right_exact
end SFTDimension.HubChart

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open Rectangle Rectangle.Positive Rectangle.Positive.Coeff
open MergeRouteAction
variable {d h : Nat} {s : Fin d}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

theorem step_left_exact {A B : Counts d} {Y : M Int d}
    (rect : Rectangular Y) (poly : Polynomial Y) (hd : 0<h)
    (delay : SeriesDeterminant.Delayed h Y)
    (supplier : ∀ j, Y s j = fun _=>0)
    (eq : (I +ₘ Y) ⊙ (I -ₘ adjacency A) = I -ₘ adjacency B) :
    ∃ p : LongStep (h-1) s A B, rightCoeff p = fun _=>0 := by
  obtain ⟨n,hn⟩ := read_increment_finite poly
  have e := exact_increment (fun i j => delay i j 0 hd)
  rw [←e] at eq
  have a := matrix_apply hn eq
  let p : LongStep (h-1) s A B :=
    .left _ _ (Coeff.rect a (read_increment_rect rect))
      (by intro j hj he
          exact (support a j).mp hj (congrFun (he ▸ supplier j.dst) (j.extra+1)))
      (algebra a)
      (by intro j hj
          apply Classical.byContradiction; intro hb
          exact (support a j).mp hj (delay j.src j.dst (j.extra+1) (by omega)))
  exact ⟨p,rfl⟩

/-- A proof-indexed matrix route with its explicit right coefficients.
The left factor contributes zero to the dimension action. This interface
is independent of the order or naming of the actual positive expansions. -/
inductive RightTracked (s : Fin d) (h : Nat) :
    M Int d → M Int d → List (M Int d) → List (Counts d) → Prop where
  | nil (A) : RightTracked s h A A [] []
  | left {A Y C l v} (rect : Rectangular Y) (poly : Polynomial Y)
      (late : SeriesDeterminant.Delayed h Y) (protect : ∀ j, Y s j=fun _=>0)
      (tail : RightTracked s h ((I +ₘ Y) ⊙ A) C l v) :
      RightTracked s h A C (A::l) ((fun _=>0)::v)
  | right {A Y C l v} (rect : Rectangular Y) (poly : Polynomial Y)
      (late : SeriesDeterminant.Delayed h Y) (protect : ∀ j, (A ⊙ Y) s j=fun _=>0)
      (tail : RightTracked s h (A ⊙ (I +ₘ Y)) C l v) :
      RightTracked s h A C (A::l) (read_increment (transposeM Y)::v)

namespace RelativeLongRoute

def coefficients {F : Supply.Family} {e : Fin d→Nat} :
    {A B : Counts d} → RelativeLongRoute F h s e A B → List (Counts d)
  | _,_,.done _ => []
  | _,_,.step _ p r => rightCoeff p :: coefficients r

end RelativeLongRoute

theorem RightTracked.forget {A B : M Int d} {l : List (M Int d)} {v : List (Counts d)}
    (p : RightTracked s h A B l v) : MatrixRoute s h A B l := by
  induction p with
  | nil => exact .nil _
  | left r f l p t ih => exact .cons (.left r f l p) ih
  | right r f l p t ih => exact .cons (.right r f l p) ih

theorem RightTracked.marked {A B : M Int d} {l : List (M Int d)} {v : List (Counts d)}
    {F : Supply.Family} {e : Fin d→Nat}
    (p : RightTracked s h A B l v) (hh : 0<h)
    (id : ∀ i j,A i j 0=I i j 0)
    (last : RelativeBuffered F s e (read_presentation B))
    (buffer : ∀ X∈l,RelativeBuffered F s e (read_presentation X)) :
    ∃ r : RelativeLongRoute F (h-1) s e (read_presentation A) (read_presentation B),
      RelativeLongRoute.coefficients r = v := by
  induction p with
  | nil => exact ⟨.done last,rfl⟩
  | @left A Y C l v r f ld prot t ih =>
    let Z := (I +ₘ Y) ⊙ A
    have m : MatrixStep s h A Z := .left r f ld prot
    have id' : ∀ i j,Z i j 0=I i j 0 :=
      fun i j=>(m.early i j 0 hh).symm.trans (id i j)
    obtain ⟨p,eq⟩ := step_left_exact (s:=s) r f hh ld prot
      (A:=read_presentation A) (B:=read_presentation Z)
      (by rw [exact_presentation id,exact_presentation id'])
    obtain ⟨tail,et⟩ := ih id' last (fun X h=>buffer X (List.mem_cons_of_mem _ h))
    exact ⟨.step (buffer _ List.mem_cons_self) p tail,by rw [RelativeLongRoute.coefficients,eq,et]⟩
  | @right A Y C l v r f ld prot t ih =>
    let Z := A ⊙ (I +ₘ Y)
    have m : MatrixStep s h A Z := .right r f ld prot
    have id' : ∀ i j,Z i j 0=I i j 0 :=
      fun i j=>(m.early i j 0 hh).symm.trans (id i j)
    obtain ⟨p,eq⟩ := step_right_exact (s:=s) r f hh ld
      (A:=read_presentation A) (B:=read_presentation Z)
      (by rw [exact_presentation id]; exact prot)
      (by rw [exact_presentation id,exact_presentation id'])
    obtain ⟨tail,et⟩ := ih id' last (fun X h=>buffer X (List.mem_cons_of_mem _ h))
    exact ⟨.step (buffer _ List.mem_cons_self) p tail,by rw [RelativeLongRoute.coefficients,eq,et]⟩

#print axioms RightTracked.forget
#print axioms RightTracked.marked
end SFTDimension.HubChart
