import SFTDimension.ClockIdeal

/-! A single finite marking family spanning the entire quotient.
Integral membership uses the image of the raw order, not saturation
in the projected coordinates. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring OrderGraph.RationalCoordinate
open OrderGraph.Normalization (plus scale zero)
open OrderGraph.CornerCoordinateEvaluation (rsum)
open FreeCoordinateElimination (ZSpan)
open FreeCoordinateElimination.MatrixRows (shadowGenerators)
open RationalLatticeBasis (denom denom_ne_zero compress expand_compress)
variable {n : Nat} (T : End n)

def factor (y : RingQ T) := denom [coords T y]
theorem factor_nz (y : RingQ T) : factor T y ≠ 0 := denom_ne_zero _

theorem clearOrdinary (y : RingQ T) :
    (ordinary T).mem ((scalars T).re (factor T y)*y) := by
  let d := factor T y
  let u := rawScalar T d * y.val
  refine ⟨u,(integer_iff _).mp ?_,?_⟩
  · intro i
    refine ⟨compress d (coords T y) i,?_⟩
    have e := congrFun (expand_compress [coords T y] (x:=coords T y) (by simp)) i
    change d⁻¹*((compress d (coords T y) i : Int):Rat)=coords T y i at e
    change _=d*coords T y i
    exact (by have eq := congrArg (fun x : Rat=> d*x) e
              simpa only [←mul_assoc,Rat.mul_inv_cancel _ (factor_nz T y),one_mul,d] using eq)
  · rw [show u=rawScalar T d*y.val from rfl,(quotient_image T).mul,
      show proj T y.val=y from Subtype.ext y.property]
    rfl

theorem coords_zero : coords T 0=zero := by
  change coords T (proj T 0)=_
  rw [coords_proj]
  change FreeCoordinateElimination.MatrixRows.shadow _ (pack (0:End n))=_
  rw [pack_zero,(FreeCoordinateElimination.MatrixRows.shadow_linear _).zero]

def marks (i : Fin (shadowGenerators T.entry).length) :=
  decode T ((shadowGenerators T.entry).get i)

theorem generator {x : Flat n} (hx : x∈shadowGenerators T.entry) :
    (ordinary T).mem (decode T x) ∧ coords T (decode T x)=x := by
  obtain ⟨a,ha,rfl⟩ := (projected_generators T _).mp (.gen _ hx)
  rw [decode_coords]
  exact ⟨⟨a,ha,rfl⟩,rfl⟩

theorem marksOrd (i) : (ordinary T).mem (marks T i) :=
  (generator T (List.get_mem _ i)).1

abbrev Terms := List (Rat × Fin (shadowGenerators T.entry).length)

def result (l : Terms T) := coords T (rsum (scalars T) (marks T) l)

theorem result_cons (a : Rat) (i) (l : Terms T) :
    result T ((a,i)::l)=plus (scale a (coords T (marks T i))) (result T l) := by
  unfold result
  rw [rsum,coords_add,coords_scale]

theorem result_nil : result T []=zero := coords_zero T

theorem result_append (l k : Terms T) :
    result T (l++k)=plus (result T l) (result T k) := by
  induction l with
  | nil => rw [List.nil_append,result_nil]; funext i; exact (AddCommMonoid.zero_add _).symm
  | cons h l ih =>
    obtain ⟨a,i⟩ := h
    rw [List.cons_append,result_cons,result_cons,ih]
    funext j; exact (add_assoc _ _ _).symm

theorem result_scale (a : Rat) (l : Terms T) :
    result T (l.map (fun p=>(a*p.1,p.2)))=scale a (result T l) := by
  induction l with
  | nil => rw [List.map_nil,result_nil]; funext i; exact (mul_zero _).symm
  | cons h l ih =>
    obtain ⟨u,i⟩ := h
    rw [List.map_cons,result_cons,ih,result_cons]
    funext j
    simp only [scale,plus,mul_assoc,left_distrib]

theorem markTerms {x : Flat n} (h : ZSpan (shadowGenerators T.entry) x) :
    ∃ l, result T l=x := by
  induction h with
  | zero => exact ⟨[],result_nil T⟩
  | gen g hg =>
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
    refine ⟨[(1,i)],?_⟩
    rw [result_cons,result_nil,marks,(generator T (List.get_mem _ i)).2]
    funext j; simp only [plus,scale,zero,one_mul,add_zero]
  | add _ _ h k =>
    obtain ⟨l,rfl⟩ := h
    obtain ⟨m,rfl⟩ := k
    exact ⟨_,result_append T l m⟩
  | times a _ h =>
    obtain ⟨l,rfl⟩ := h
    exact ⟨_,result_scale T a l⟩

theorem marksSpan (z : RingQ T) : ∃ l, z=rsum (scalars T) (marks T) l := by
  obtain ⟨l,hl⟩ := markTerms T ((ordinary_iff T _).mp (clearOrdinary T z))
  rw [coords_scale] at hl
  refine ⟨l.map (fun p=>((factor T z)⁻¹*p.1,p.2)),?_⟩
  apply coords_inj T
  rw [←result,result_scale,hl]
  funext i
  simp only [scale,←mul_assoc,Rat.inv_mul_cancel _ (factor_nz T z),one_mul]

end SFTDimension.ClockTrace
