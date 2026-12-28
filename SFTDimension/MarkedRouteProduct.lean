import SFTDimension.MarkedMatrixCoefficient
import SFTDimension.WeightedTableDet

/-! 
Exact chronological coefficient product of an actual signed relative
weighted route. The route and its lists are retained; equality of
endpoint presentation matrices is not used to identify its action.
-/
namespace SFTDimension.MarkedRouteProduct
open Whitehead PresentationModel MergeRouteAction Rectangle
open Rectangle.Positive Supply
open Lean.Grind AddCommMonoid AddCommGroup
open HubChart
open Lean.Grind Semiring Std AnalyticSpareBounds RankFreeCapNorm RankFreeDiscountNorm
noncomputable section

abbrev Free (d : Nat) := Stream.M d
abbrev PM (d : Nat) := SeriesDeterminant.Mat Int d
variable {d w : Nat} {s : Fin d} {A B C : Counts d}
variable {F : Family} {e : Fin d → Nat}

def freeFamily (k : Nat) (i : Fin d) : Free d :=
  (Free d).power k (FreePolynomialMatrix.gen i)

theorem freeFamily_shift (k l : Nat) (i : Fin d) :
    (Free d).power k (freeFamily l i) = freeFamily (k+l) i :=
  (DirectCut.power_add _ _ _ _).symm

variable {V X : Space}

theorem evalSum_hom (h : Hom V X) (z : Nat → Fin d → V)
    (k : Nat) (i : Fin d) (L : List (Edge d)) :
    h (evalSum z k i L) = evalSum (fun n j => h (z n j)) k i L := by
  induction L with
  | nil => exact h.zero
  | cons c l ih =>
    unfold evalSum
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,h.add]
    unfold evalSum at ih
    rw [ih]
    by_cases q : i=c.dst
    · simp [q]
    · simp [q,h.zero]

theorem stepEval_hom (h : Hom V X) (z : Nat → Fin d → V)
    (p : LongStep w s A B) (k : Nat) (i : Fin d) :
    h (stepEval p z k i) =
      stepEval p (fun n j => h (z n j)) k i := by
  cases p with
  | left _ _ _ _ _ _ => rfl
  | right P N rect hs alg late =>
    unfold stepEval
    rw [h.add,h.add,h.neg,evalSum_hom,evalSum_hom]

theorem stepEval_shift {G : Type} [AddCommGroup G]
    (z : Nat → Fin d → G) (p : LongStep w s A B) (k l : Nat) (i : Fin d) :
    stepEval p (fun n j => z (k+n) j) l i = stepEval p z (k+l) i := by
  cases p with
  | left _ _ _ _ _ _ => rfl
  | right P N rect hs alg late =>
    simp only [stepEval,evalSum,Nat.add_assoc]

/-- Integral free polynomial map with the actual step's values on the
chosen original vertices. In particular repeated edges are not deduped. -/
def stepHom (p : LongStep w s A B) : Hom (Free d) (Free d) :=
  WeightedPresentation.extendBasis (basis (Stream.Z d)) (stepEval p freeFamily 0)

theorem stepHom_gen (p : LongStep w s A B) (i : Fin d) :
    stepHom p (FreePolynomialMatrix.gen i) = stepEval p freeFamily 0 i :=
  WeightedPresentation.extendBasis_gen (basis (Stream.Z d)) _ _

theorem stepHom_family (p : LongStep w s A B) (k : Nat) (i : Fin d) :
    stepHom p (freeFamily k i) = stepEval p freeFamily k i := by
  change stepHom p ((Free d).power k (FreePolynomialMatrix.gen i)) = _
  rw [Hom.power,stepHom_gen,stepEval_hom]
  have eq : (fun n j => (Free d).power k (freeFamily n j)) =
      (fun n j => freeFamily (k+n) j) := by
    funext j n
    exact freeFamily_shift k j n
  rw [eq,stepEval_shift,Nat.add_zero]

def routeHom : {A C : Counts d} →
    RelativeLongRoute F w s e A C → Hom (Free d) (Free d)
  | _,_,.done _ => Hom.ident _
  | _,_,.step _ p r => (routeHom r).comp (stepHom p)

theorem routeHom_eval (r : RelativeLongRoute F w s e A C) (k : Nat) (i : Fin d) :
    routeHom r (freeFamily k i) = r.eval freeFamily k i := by
  induction r generalizing k i with
  | done _ => rfl
  | step h p r ih =>
    change routeHom r (stepHom p (freeFamily k i)) =
      stepEval p (r.eval freeFamily) k i
    rw [stepHom_family,stepEval_hom]
    have eq : (fun n j => routeHom r (freeFamily n j)) = r.eval freeFamily :=
      funext (fun n => funext (ih n))
    rw [eq]

theorem eval_hom (h : Hom V X) (r : RelativeLongRoute F w s e A C)
    (z : Nat → Fin d → V) (k : Nat) (i : Fin d) :
    h (r.eval z k i) = r.eval (fun n j => h (z n j)) k i := by
  induction r generalizing k i with
  | done _ => rfl
  | step hr p r ih =>
    change h (stepEval p (r.eval z) k i) = _
    rw [stepEval_hom]
    have eq : (fun n j => h (r.eval z n j)) =
      r.eval (fun n j => h (z n j)) := funext (fun n => funext (ih n))
    rw [eq]
    rfl

/-- Literal coefficient of one delayed free generator. -/
theorem free_at (p n : Nat) (i j : Fin d) :
    (freeFamily p j).atN n i = if p=n ∧ i=j then 1 else 0 := by
  unfold freeFamily
  rw [Stream.power_at]
  by_cases h : p≤n
  · rw [if_pos h,FreePolynomialMatrix.gen_coeff]
    by_cases t : p=n
    · subst n
      simp
    · have nz : n-p≠0 := by omega
      simp [t,nz]
  · have t : p≠n := by omega
    simp [h,t]

theorem term_zero (c : Edge d) (i j : Fin d) :
    ((if j=c.dst then freeFamily (0+(c.extra+1)) c.src else 0) : Free d).atN 0 i = 0 := by
  by_cases h : j=c.dst
  · rw [if_pos h,free_at]
    simp
  · rw [if_neg h]
    rfl

theorem term_pos (c : Edge d) (n : Nat) (i j : Fin d) :
    ((if j=c.dst then freeFamily (0+(c.extra+1)) c.src else 0) : Free d).atN (n+1) i =
      if c=⟨i,j,n⟩ then 1 else 0 := by
  by_cases h : j=c.dst
  · rw [if_pos h,free_at]
    by_cases t : c=⟨i,j,n⟩
    · subst c
      simp
    · have ne : c.extra = n → ¬i = c.src := fun q r => t (Edge.ext r.symm h.symm q)
      simp [t]; exact ne
  · rw [if_neg h]
    have t : c≠⟨i,j,n⟩ := by
      intro q
      subst c
      exact h rfl
    rw [if_neg t]
    rfl

theorem sum_zero_coeff (L : List (Edge d)) (i j : Fin d) :
    (evalSum freeFamily 0 j L).atN 0 i = 0 := by
  induction L with
  | nil => rfl
  | cons c l ih =>
    change (if j=c.dst then freeFamily (0+(c.extra+1)) c.src else 0).atN 0 i +
      (evalSum freeFamily 0 j l).atN 0 i = 0
    rw [term_zero,ih,Int.zero_add]

theorem sum_count_coeff (L : List (Edge d)) (i j : Fin d) (n : Nat) :
    (evalSum freeFamily 0 j L).atN (n+1) i = (L.count ⟨i,j,n⟩ : Int) := by
  induction L with
  | nil => rfl
  | cons c l ih =>
    change (if j=c.dst then freeFamily (0+(c.extra+1)) c.src else 0).atN (n+1) i +
      (evalSum freeFamily 0 j l).atN (n+1) i = ((c::l).count ⟨i,j,n⟩ : Int)
    rw [term_pos,ih]
    by_cases h : c=⟨i,j,n⟩
    · subst c
      rw [if_pos rfl,List.count_cons_self]
      omega
    · rw [if_neg h,List.count_cons_of_ne h,Int.zero_add]

/-- The actual signed list coefficient determines the whole free map,
not just its reduction by the relation matrix. -/
theorem read_step (p : LongStep w s A B) :
    FreePolynomialMatrix.read (stepHom p) =
      AnalyticMatrix.add AnalyticMatrix.I (HubChart.adjacency (rightCoeff p)) := by
  funext i j n
  change (stepHom p (FreePolynomialMatrix.gen j)).atN n i = _
  rw [stepHom_gen]
  cases p with
  | left P N rect hs alg late =>
    change (freeFamily 0 j).atN n i = _
    rw [free_at]
    cases n with
    | zero => by_cases ij : i=j <;> simp [AnalyticMatrix.add,AnalyticMatrix.I,SeriesDeterminant.identity,
                    SeriesInverse.unit,ij,HubChart.adjacency]
    | succ n => by_cases ij : i=j <;> simp [AnalyticMatrix.add,AnalyticMatrix.I,SeriesDeterminant.identity,
                      SeriesInverse.unit,ij,HubChart.adjacency,rightCoeff]
  | right P N rect hs alg late =>
    change (freeFamily 0 j).atN n i + (evalSum freeFamily 0 j P).atN n i +
      -(evalSum freeFamily 0 j N).atN n i = _
    rw [free_at]
    cases n with
    | zero =>
      rw [sum_zero_coeff,sum_zero_coeff]
      by_cases ij : i=j <;> simp [AnalyticMatrix.add,AnalyticMatrix.I,SeriesDeterminant.identity,
            SeriesInverse.unit,ij,HubChart.adjacency]
    | succ n =>
      rw [sum_count_coeff,sum_count_coeff]
      by_cases ij : i=j <;> simp [AnalyticMatrix.add,AnalyticMatrix.I,SeriesDeterminant.identity,
            SeriesInverse.unit,ij,HubChart.adjacency,rightCoeff,Int.sub_eq_add_neg]

/-- Column convention: later steps multiply on the left. Equivalently
the transpose is the chronological product of physical right factors. -/
def products : List (Counts d) → PM d
  | [] => AnalyticMatrix.I
  | head::tail => SeriesDeterminant.compose (products tail)
      (AnalyticMatrix.add AnalyticMatrix.I (HubChart.adjacency head))

theorem read_route (r : RelativeLongRoute F w s e A C) :
    FreePolynomialMatrix.read (routeHom r) =
      products (HubChart.RelativeLongRoute.coefficients r) := by
  induction r with
  | done _ => exact FreePolynomialMatrix.read_identity
  | step h p r ih =>
    change FreePolynomialMatrix.read ((routeHom r).comp (stepHom p)) =
      SeriesDeterminant.compose (products (HubChart.RelativeLongRoute.coefficients r))
        (AnalyticMatrix.add AnalyticMatrix.I (HubChart.adjacency (rightCoeff p)))
    rw [FreePolynomialMatrix.read_comp,ih,read_step]

/-- No existential replacement of the actual f. Its value is fixed on
the entire weighted quotient by its supplied generator-action theorem. -/
theorem quotient_action (r : RelativeLongRoute F w s e A C)
    (D : Data (lab A)) (J : Data (lab C)) (f : Conj A C)
    (code_action : ∀ k i, D.act J f (D.gen k i) = r.eval J.gen k i) :
    (WeightedTableDet.dimHom (D.act J f) (D.act_morphism J f)).comp
      (WeightedPresentation.quotientMap D) =
      (WeightedPresentation.quotientMap J).comp (routeHom r) := by
  apply (basis (Stream.Z d)).unique
  intro i
  change D.act J f (WeightedPresentation.quotientMap D (FreePolynomialMatrix.gen i)) =
    WeightedPresentation.quotientMap J (routeHom r (FreePolynomialMatrix.gen i))
  rw [show FreePolynomialMatrix.gen i=freeFamily 0 i from rfl,routeHom_eval]
  rw [eval_hom]
  have h : (fun n j => WeightedPresentation.quotientMap J (freeFamily n j)) = J.gen := by
    funext n j
    exact WeightedPresentation.quotient_power J n j
  rw [h,show WeightedPresentation.quotientMap D (freeFamily 0 i)=D.gen 0 i from WeightedPresentation.quotient_power D 0 i]
  exact code_action 0 i

/-- Wrap the existing actual marked positive route theorem without losing
the canonical map. This returns the exact column-matrix product supplied
by the signed multiplicities, with no arbitrary new conjugacy. -/
theorem actual_product (r : RelativeLongRoute F w s e A C)
    (fa : Retiming.FiniteTable A) (ha : F.Ready s e A) (hc : F.Ready s e C)
    (exits : ExitSupply s A) (D : Data (lab A)) (J : Data (lab C)) :
    ∃ (f : Conj A C) (L : Hom (Free d) (Free d)),
      FreePolynomialMatrix.read L = products (HubChart.RelativeLongRoute.coefficients r) ∧
      (WeightedTableDet.dimHom (D.act J f) (D.act_morphism J f)).comp
        (WeightedPresentation.quotientMap D) =
          (WeightedPresentation.quotientMap J).comp L := by
  obtain ⟨q,prep,tail,U,V,g,f,_,_,_,_,_,_,_,action⟩ :=
    r.open_action fa ha hc exits D J
  exact ⟨f,routeHom r,read_route r,quotient_action r D J f action⟩

/-- A left physical factor contributes identity; the coefficient
encoding therefore discards it without any cancellation of M. -/
theorem products_left (v : List (Counts d)) :
    products ((fun _ => 0)::v)=products v := by
  change SeriesDeterminant.compose (products v)
    (AnalyticMatrix.add AnalyticMatrix.I (HubChart.adjacency (fun _=>0)))=_
  have h : AnalyticMatrix.add (AnalyticMatrix.I : PM d)
      (HubChart.adjacency (fun _=>0))=AnalyticMatrix.I := by
    funext i j n
    cases n <;> simp [AnalyticMatrix.add,HubChart.adjacency]
  rw [h,AnalyticMatrix.right_id]

/-- A right physical step appends its transpose on the right of
the remaining column product (or appends the physical factor
on the left of the remaining physical row product). -/
theorem products_right (Y : PM d) (v : List (Counts d))
    (h : ∀ i j,Y i j 0=0) :
    products (HubChart.read_increment (HubChart.transposeM Y)::v)=
      SeriesDeterminant.compose (products v)
        (HubChart.transposeM (AnalyticMatrix.add AnalyticMatrix.I Y)) := by
  rw [products]
  rw [show HubChart.adjacency (HubChart.read_increment (HubChart.transposeM Y))=HubChart.transposeM Y from HubChart.exact_increment (fun i j=>h j i),
      HubChart.transpose_add,HubChart.transpose_I]

/-- Apply the exact right-coefficient transport to a matrix route.
The physical buffer supplies the positive implementation, while v is
the chronological coefficient list of this particular matrix route. -/
theorem actual_matrix_product {h : Nat} {X Y : PM d}
    {l : List (PM d)} {v : List (Counts d)}
    (p : RightTracked s h X Y l v) (hh : 0<h)
    (id : ∀ i j,X i j 0=AnalyticMatrix.I i j 0)
    (last : RelativeBuffered F s e (read_presentation Y))
    (buffer : ∀ Z∈l,RelativeBuffered F s e (read_presentation Z))
    (fa : Retiming.FiniteTable (read_presentation X))
    (ha : F.Ready s e (read_presentation X))
    (hc : F.Ready s e (read_presentation Y))
    (exits : ExitSupply s (read_presentation X))
    (D : Data (lab (read_presentation X))) (J : Data (lab (read_presentation Y))) :
    ∃ (f : Conj (read_presentation X) (read_presentation Y))
      (L : Hom (Free d) (Free d)),
      FreePolynomialMatrix.read L = products v ∧
      (WeightedTableDet.dimHom (D.act J f) (D.act_morphism J f)).comp
        (WeightedPresentation.quotientMap D) =
          (WeightedPresentation.quotientMap J).comp L := by
  obtain ⟨r,er⟩ := p.marked hh id last buffer
  obtain ⟨f,L,hL,hQ⟩ := actual_product r fa ha hc exits D J
  exact ⟨f,L,hL.trans (congrArg products er),hQ⟩

/-- A supplied algebraic lift G of a specified quotient morphism U
is compared with the tracked product at the FREE-module level. If
their readouts agree then the actual map is exactly U, by quotient
surjectivity, not just a map with compatible sign-gyration. -/
theorem realize_given (r : RelativeLongRoute F w s e A C)
    (fa : Retiming.FiniteTable A) (ha : F.Ready s e A) (hc : F.Ready s e C)
    (exits : ExitSupply s A) (D : Data (lab A)) (J : Data (lab C))
    (U : Hom (limit D.graph) (limit J.graph)) (G : Hom (Free d) (Free d))
    (mark : FreePolynomialMatrix.read G =
      products (HubChart.RelativeLongRoute.coefficients r))
    (lift : U.comp (WeightedPresentation.quotientMap D) =
      (WeightedPresentation.quotientMap J).comp G) :
    ∃ f : Conj A C, ∀ x, D.act J f x=U x := by
  obtain ⟨f,L,hL,hQ⟩ := actual_product r fa ha hc exits D J
  have eL : L=G := FreePolynomialMatrix.read_inj (hL.trans mark.symm)
  rw [eL,←lift] at hQ
  refine ⟨f,fun x=>?_⟩
  obtain ⟨y,rfl⟩ := WeightedPresentation.quotient_onto D x
  exact congrArg (fun (h : Hom (Free d) (limit J.graph)) =>
    h y) hQ

/-- Concatenation is anti-multiplicative in column coordinates. -/
theorem products_append (v u : List (Counts d)) :
    products (v++u)=SeriesDeterminant.compose (products u) (products v) := by
  induction v with
  | nil => exact (AnalyticMatrix.right_id _).symm
  | cons c v ih =>
    change SeriesDeterminant.compose (products (v++u))
      (AnalyticMatrix.add AnalyticMatrix.I (HubChart.adjacency c)) = _
    rw [ih,AnalyticMatrix.mul_assocM]
    rfl

theorem tracked_trans {h : Nat} {X Y Z : PM d}
    {l t : List (PM d)} {v u : List (Counts d)}
    (p : RightTracked s h X Y l v) (q : RightTracked s h Y Z t u) :
    RightTracked s h X Z (l++t) (v++u) := by
  induction p with
  | nil => exact q
  | left r f l p t ih => exact .left r f l p (ih q)
  | right r f l p t ih => exact .right r f l p (ih q)

open SeriesInverse SeriesDeterminant AnalyticSpare
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

/-- Same four left physical factors as four_left_path, but retain
the four identity contributions. -/
theorem four_left_tracked {h : Nat} (F X Y : PM d) (s : Fin d)
    (xr : Rectangular X) (yr : Rectangular Y)
    (xp : Polynomial X) (yp : Polynomial Y)
    (xd : SeriesDeterminant.Delayed h X) (yd : SeriesDeterminant.Delayed h Y)
    (xs : ∀ j, X s j=fun _=>0) (ys : ∀ j, Y s j=fun _=>0) :
    let F1 := (AnalyticMatrix.I -ₘ Y) ⊙ F
    let F2 := (AnalyticMatrix.I -ₘ X) ⊙ F1
    let F3 := (AnalyticMatrix.I +ₘ Y) ⊙ F2
    RightTracked s h F ((AnalyticMatrix.I +ₘ X) ⊙ F3)
      [F,F1,F2,F3] [fun _=>0,fun _=>0,fun _=>0,fun _=>0] :=
  .left yr.neg (neg_poly yp) (neg_delay yd) (neg_row ys)
    (.left xr.neg (neg_poly xp) (neg_delay xd) (neg_row xs)
      (.left yr yp yd ys (.left xr xp xd xs (.nil _))))

def rightFourCoeffs (X Y : PM d) : List (Counts d) :=
  [read_increment (transposeM X), read_increment (transposeM Y),
    read_increment (transposeM (AnalyticMatrix.neg X)),
    read_increment (transposeM (AnalyticMatrix.neg Y))]

/-- Lift the exact chronological commutator word, before erasing its
four factors. Same supplier argument as four_right_path. -/
theorem four_right_tracked {h : Nat} (F X Y : PM d) (s : Fin d)
    (xr : Rectangular X) (yr : Rectangular Y)
    (xp : Polynomial X) (yp : Polynomial Y)
    (xd : SeriesDeterminant.Delayed h X) (yd : SeriesDeterminant.Delayed h Y)
    (xs : ∀ j, (F ⊙ X) s j=fun _=>0) (ys : ∀ j, (F ⊙ Y) s j=fun _=>0) :
    let F1 := F ⊙ (AnalyticMatrix.I +ₘ X)
    let F2 := F1 ⊙ (AnalyticMatrix.I +ₘ Y)
    let F3 := F2 ⊙ (AnalyticMatrix.I -ₘ X)
    RightTracked s h F (F3 ⊙ (AnalyticMatrix.I -ₘ Y))
      [F,F1,F2,F3] (rightFourCoeffs X Y) := by
  dsimp only [rightFourCoeffs]
  have m1 : MatrixStep s h F (F ⊙ (AnalyticMatrix.I +ₘ X)) :=
    .right xr xp xd xs
  have t2 := right_protect_transfer m1.same ys
  have m2 : MatrixStep s h (F ⊙ (AnalyticMatrix.I +ₘ X))
      ((F ⊙ (AnalyticMatrix.I +ₘ X)) ⊙ (AnalyticMatrix.I +ₘ Y)) :=
    .right yr yp yd t2
  have e := m1.same.trans m2.same
  have t3 := neg_protect (right_protect_transfer e xs)
  have m3 : MatrixStep s h ((F ⊙ (AnalyticMatrix.I +ₘ X)) ⊙ (AnalyticMatrix.I +ₘ Y))
      (((F ⊙ (AnalyticMatrix.I +ₘ X)) ⊙ (AnalyticMatrix.I +ₘ Y)) ⊙ (AnalyticMatrix.I -ₘ X)) :=
    .right xr.neg (neg_poly xp) (neg_delay xd) t3
  exact .right xr xp xd xs (.right yr yp yd t2
    (.right xr.neg (neg_poly xp) (neg_delay xd) t3
      (.right yr.neg (neg_poly yp) (neg_delay yd)
        (neg_protect (right_protect_transfer (e.trans m3.same) ys)) (.nil _))))

/-- Its exact free product, independent of the presentation F. -/
theorem rightFour_product (X Y : PM d)
    (xz : ∀ i j,X i j 0=0) (yz : ∀ i j,Y i j 0=0) :
    products (rightFourCoeffs X Y) = transposeM
      (((AnalyticMatrix.I +ₘ X) ⊙ (AnalyticMatrix.I +ₘ Y)) ⊙
        (AnalyticMatrix.I -ₘ X) ⊙ (AnalyticMatrix.I -ₘ Y)) := by
  unfold rightFourCoeffs
  rw [products_right X _ xz,products_right Y _ yz,
      products_right (AnalyticMatrix.neg X) _ (by intro i j; simp [AnalyticMatrix.neg,xz]),
      products_right (AnalyticMatrix.neg Y) _ (by intro i j; simp [AnalyticMatrix.neg,yz])]
  change (((AnalyticMatrix.I ⊙ transposeM (AnalyticMatrix.I -ₘ Y)) ⊙
    transposeM (AnalyticMatrix.I -ₘ X)) ⊙
    transposeM (AnalyticMatrix.I +ₘ Y)) ⊙ transposeM (AnalyticMatrix.I +ₘ X) = _
  rw [AnalyticMatrix.left_id,transpose_comp,transpose_comp,transpose_comp]
  simp only [AnalyticMatrix.mul_assocM]

theorem leftFour_product : products
    ([fun _=>0,fun _=>0,fun _=>0,fun _=>0] : List (Counts d)) = AnalyticMatrix.I := by
  rw [products_left,products_left,products_left,products_left]
  rfl

/-- Replace only the erasing final transport of the offset compiler.
All quantitative buffer estimates are those of offset_field_marked.
The result keeps the specified free coefficient product and the exact
conjugacy acting on its weighted quotient. -/
theorem offset_field_product {K : Type} [Field K] [LE K] [LT K]
    [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    (J : Layout d) {R Q : Counts d}
    {l : List (PM d)} {v : List (Counts d)} {a h C : Nat}
    (route : RightTracked J.s a
      (AnalyticMatrix.sub AnalyticMatrix.I (HubChart.adjacency (J.table R)))
      (AnalyticMatrix.sub AnalyticMatrix.I (HubChart.adjacency (J.table Q))) l v)
    (ha : 0<a) (r : J.Reserves R) (q : J.Reserves Q)
    (w : Fin d→Nat) (offset : ∀ i,J.seed i≤w i+C)
    (localBound : ∀j,J.F.threshold 1 0 (J.duration j)<h)
    (late : ∀ Z∈l,SourceDelayed w (h+C)
      (AnalyticMatrix.sub Z (AnalyticMatrix.sub AnalyticMatrix.I (HubChart.adjacency (J.table R)))))
    (cap : ∀ Z∈l,Discount (supplyFieldWeight (K:=K) J)
      ((supplyFieldWeight (K:=K) J)^C) w
      (transM (castMatrix (K:=K)
      (AnalyticMatrix.sub Z (AnalyticMatrix.sub AnalyticMatrix.I (HubChart.adjacency (J.table R)))))))
    (D : Data (lab (J.table R))) (E : Data (lab (J.table Q))) :
    ∃ (f : Conj (J.table R) (J.table Q)) (L : Hom (Free d) (Free d)),
      FreePolynomialMatrix.read L = products v ∧
      (WeightedTableDet.dimHom (D.act E f) (D.act_morphism E f)).comp
        (WeightedPresentation.quotientMap D) =
          (WeightedPresentation.quotientMap E).comp L := by
  have same {A B : PM d} {l : List (PM d)} (p : MatrixRoute J.s a A B l) :
      ∀ Z∈l,SupplierRow J.s A Z := by
    induction p with
    | nil => simp
    | cons m _ ih =>
      intro Z hz
      rcases List.mem_cons.mp hz with rfl|u
      · rfl
      · exact m.same.trans (ih _ u)
  have p := route.marked ha (identity_zero (J.table R))
    (by rw [read_table]; exact relative_self q.ready q.table_finite)
    (fun Z hz=>relative_of_scaled_field_cap J r (same route.forget Z hz)
      (sourceDelay_seed_of_offset J w offset _ (late Z hz)) localBound
      (discount_field_seed_of_offset J w offset (cap Z hz)))
  rw [read_table,read_table] at p
  obtain ⟨p,hp⟩ := p
  have ex : ExitSupply J.s (J.table R) := fun i hi => ⟨_,(r.exit i hi).2⟩
  obtain ⟨f,L,hL,hQ⟩ := actual_product p r.table_finite r.ready q.ready ex D E
  exact ⟨f,L,hL.trans (congrArg products hp),hQ⟩

#print axioms read_route
#print axioms quotient_action
#print axioms actual_product
#print axioms actual_matrix_product
#print axioms realize_given
#print axioms offset_field_product
#print axioms four_right_tracked
#print axioms rightFour_product
end
end SFTDimension.MarkedRouteProduct
