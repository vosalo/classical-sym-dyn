import SFTDimension.MarkedRelativeRoute
import SFTDimension.SeedScaledFieldLegality

/-! Retain the signed coefficient lists when turning a physical matrix
route into a relative-buffer route. The previous `relative` theorem
forgets these lists into a proposition-only chain. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open Rectangle Rectangle.Positive Rectangle.Positive.Coeff
open MergeRouteAction
variable {d h : Nat} {s : Fin d}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

theorem step_left_marked {A B : Counts d} {Y : M Int d}
    (rect : Rectangular Y) (poly : Polynomial Y) (hd : 0<h)
    (delay : SeriesDeterminant.Delayed h Y)
    (supplier : ∀ j, Y s j = fun _=>0)
    (eq : (I +ₘ Y) ⊙ (I -ₘ adjacency A) = I -ₘ adjacency B) :
    Nonempty (LongStep (h-1) s A B) := by
  obtain ⟨n,hn⟩ := read_increment_finite poly
  have e := exact_increment (fun i j => delay i j 0 hd)
  rw [←e] at eq
  have a := matrix_apply hn eq
  refine ⟨.left _ _ (Coeff.rect a (read_increment_rect rect)) ?_ (algebra a) ?_⟩
  · intro j hj he
    exact (support a j).mp hj (congrFun (he ▸ supplier j.dst) (j.extra+1))
  · intro j hj
    apply Classical.byContradiction; intro hb
    exact (support a j).mp hj (delay j.src j.dst (j.extra+1) (by omega))

theorem step_right_marked {A B : Counts d} {Y : M Int d}
    (rect : Rectangular Y) (poly : Polynomial Y) (hd : 0<h)
    (delay : SeriesDeterminant.Delayed h Y)
    (supplier : ∀ j, ((I -ₘ adjacency A) ⊙ Y) s j = fun _=>0)
    (eq : (I -ₘ adjacency A) ⊙ (I +ₘ Y) = I -ₘ adjacency B) :
    Nonempty (LongStep (h-1) s A B) := by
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
  refine ⟨.right _ _ (Coeff.rect a (read_increment_rect (transpose_rect rect))) st (algebra a) ?_⟩
  intro j hj
  apply Classical.byContradiction; intro hb
  exact (support a j).mp hj (delay j.dst j.src (j.extra+1) (by omega))

theorem MatrixStep.to_marked {A B : M Int d} (m : MatrixStep s h A B) (hh : 0<h)
    (id : ∀ i j, A i j 0=I i j 0) :
    Nonempty (LongStep (h-1) s (read_presentation A) (read_presentation B)) := by
  have id' : ∀ i j, B i j 0=I i j 0 :=
    fun i j=>(m.early i j 0 hh).symm.trans (id i j)
  cases m with
  | @left Y rect poly late protect =>
    apply step_left_marked rect poly hh late protect
    rw [exact_presentation id,exact_presentation id']
  | @right Y rect poly late protect =>
    apply step_right_marked rect poly hh late
    · rw [exact_presentation id]; exact protect
    · rw [exact_presentation id,exact_presentation id']

theorem MatrixRoute.marked_relative {A B : M Int d} {l : List (M Int d)}
    {F : Supply.Family} {e : Fin d→Nat}
    (p : MatrixRoute s h A B l) (hh : 0<h)
    (id : ∀ i j,A i j 0=I i j 0)
    (last : RelativeBuffered F s e (read_presentation B))
    (buffer : ∀ X∈l,RelativeBuffered F s e (read_presentation X)) :
    Nonempty (RelativeLongRoute F (h-1) s e (read_presentation A) (read_presentation B)) := by
  induction p with
  | nil => exact ⟨.done last⟩
  | cons m _ ih =>
    obtain ⟨step⟩ := m.to_marked hh id
    obtain ⟨rest⟩ := ih (fun i j=>(m.early i j 0 hh).symm.trans (id i j)) last
      (fun X h=>buffer X (List.mem_cons_of_mem _ h))
    exact ⟨.step (buffer _ List.mem_cons_self) step rest⟩

#print axioms MatrixStep.to_marked
#print axioms MatrixRoute.marked_relative
end SFTDimension.HubChart

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open Rectangle Rectangle.Positive RankFreeCapNorm RankFreeDiscountNorm AnalyticSpareBounds
open MergeRouteAction
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h C : Nat}

/-- The same relative-buffer inequalities as the unmarked compiler
suffice for a signed-list route with its actual unit-time marked action.
Both endpoint preparations are explicitly removed. -/
theorem MatrixRoute.offset_field_marked (J : Layout d) {R Q : Counts d}
    {l : List (M Int d)} {a : Nat}
    (route : MatrixRoute J.s a (sub I (adjacency (J.table R)))
        (sub I (adjacency (J.table Q))) l)
    (ha : 0<a) (r : J.Reserves R) (q : J.Reserves Q)
    (w : Fin d→Nat) (offset : ∀ i,J.seed i≤w i+C)
    (localBound : ∀j,J.F.threshold 1 0 (J.duration j)<h)
    (late : ∀ Z∈l,SourceDelayed w (h+C) (sub Z (sub I (adjacency (J.table R)))))
    (cap : ∀ Z∈l,Discount (supplyFieldWeight (K:=K) J) ((supplyFieldWeight (K:=K) J)^C) w
      (transM (castMatrix (K:=K) (sub Z (sub I (adjacency (J.table R)))))))
    (D : Data (lab (J.table R))) (E : Data (lab (J.table Q))) :
    ∃ (p : RelativeLongRoute J.F (a-1) J.s J.seed (J.table R) (J.table Q))
      (f : Conj (J.table R) (J.table Q)),
      ∀ k i, D.act E f (D.gen k i) = p.eval E.gen k i := by
  have same {A B : M Int d} {l : List (M Int d)} (p : MatrixRoute J.s a A B l) :
      ∀ Z∈l,SupplierRow J.s A Z := by
    induction p with
    | nil => simp
    | cons m _ ih =>
      intro Z hz
      rcases List.mem_cons.mp hz with rfl|u
      · rfl
      · exact m.same.trans (ih _ u)
  have p := route.marked_relative ha (identity_zero (J.table R))
    (by rw [read_table]; exact relative_self q.ready q.table_finite)
    (fun Z hz=>relative_of_scaled_field_cap J r (same route Z hz)
      (sourceDelay_seed_of_offset J w offset _ (late Z hz)) localBound
      (discount_field_seed_of_offset J w offset (cap Z hz)))
  rw [read_table,read_table] at p
  obtain ⟨p⟩ := p
  have ex : ExitSupply J.s (J.table R) := fun i hi => ⟨_,(r.exit i hi).2⟩
  obtain ⟨_,_,_,_,_,_,f,_,_,_,_,_,_,_,H⟩ := p.open_action r.table_finite r.ready q.ready ex D E
  exact ⟨p,f,H⟩

#print axioms MatrixRoute.offset_field_marked
end SFTDimension.HubChart
