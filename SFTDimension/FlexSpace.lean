import SFTDimension.ClockCoordinates

/-! A rational matrix subalgebra specified by linear rows, with a distinguished
central element. The equations may impose invariant subspaces, additional
intertwinings, or restrictions on the induced action. -/
namespace SFTDimension.ClockTrace.Flex
open Lean.Grind Semiring OrderGraph.RationalCoordinate
open OrderGraph.LocalizedCornerReadout
open FreeCoordinateElimination
open FreeCoordinateElimination.MatrixRows (entries flatten product traceRight traceRow product_left_linear)
open OrderGraph.Normalization (Linear plus minus scale)
open IntegralRounding (sum_zero)

structure Setup (n : Nat) where
  ring : ClosedSpec (End n)
  scalar : ∀ a, ring.mem (End.scalar a)
  rows : List (Row (n*n))
  spec : ∀ x, Chart.Solves rows (pack x) ↔ ring.mem x
  tick : End n
  inside : ring.mem tick
  comm : ∀ x, ring.mem x → tick*x=x*tick

variable {d n : Nat}
abbrev Algebra (T : Setup n) := T.ring.Carrier
def clock (T : Setup n) : Algebra T := ⟨T.tick,T.inside⟩
theorem central (T : Setup n) (x : Algebra T) : clock T*x = x*clock T :=
  Subtype.ext (T.comm _ x.property)
def invisible (T : Setup n) (x : Algebra T) :=
  Null (subTrace T.ring) (clock T) x
theorem regular (T : Setup n) : RegularPowers (Algebra T) :=
  (rationalCoords T.ring T.scalar).regular
theorem raw_nil (T : Setup n) (x : Algebra T) (h : invisible T x) :
    Nil (T.tick*x.val) := by
  obtain ⟨k,e⟩ := Null.nilTime h (regular T) (sub_detect _)
  have p (a : Algebra T) (k : Nat) : (a^k).val = a.val^k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ,pow_succ,←ih]; rfl
  exact ⟨k,(p (clock T*x) k).symm.trans (congrArg Subtype.val e)⟩

def Member (T : Setup d) (x : VecQ (d*d)) := Chart.Solves T.rows x
theorem member_iff (T : Setup d) (x : VecQ (d*d)) :
    Chart.Solves T.rows x ↔ Member T x := Iff.rfl
theorem belongs (T : Setup d) (x : End d) : Member T (pack x) ↔ T.ring.mem x := T.spec x
def baseChart (T : Setup d) := Chart.solve T.rows
theorem base_correct (T : Setup d) (x : VecQ (d*d)) :
    (baseChart T).proj x=x ↔ Member T x :=
  (baseChart T).fixed_iff (Chart.solve_good _) x

theorem test_basis (T : Setup d) (r : Row (d*d)) :
    (∀ y ∈ (baseChart T).vectorBasis, r.act y=0) ↔
      (∀ y, Member T y → r.act y=0) := by
  let P := baseChart T
  have hP : Chart.Good P (T.rows) := Chart.solve_good _
  constructor
  · intro test y hy
    have fix := hP.fix y ((member_iff T y).mpr hy)
    let s := r.pull P.proj hP.lin
    have rowzero : s.act y=0 := by
      rw [s.expand]
      apply sum_zero
      intro i
      change y i*r.act (P.proj (basis i))=0
      cases e : P.free i with
      | false => rw [hP.drop i e,r.zero,Semiring.mul_zero]
      | true =>
        have mem : P.proj (basis i)∈P.vectorBasis := List.mem_map.mpr
          ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,e⟩,rfl⟩
        rw [test _ mem,Semiring.mul_zero]
    change r.act (P.proj y)=0 at rowzero
    rwa [fix] at rowzero
  · intro test b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact test _ ((member_iff T _).mp (hP.image (basis i)))

def pairedRows (T : Setup d) (F : VecQ (d*d) → VecQ (d*d)) (lin : Linear F) : List (Row (d*d)) :=
  T.rows ++ (baseChart T).vectorBasis.map (fun b => (traceRow b).pull F lin)

theorem paired_iff (T : Setup d) (F : VecQ (d*d) → VecQ (d*d)) (lin : Linear F)
    (x : VecQ (d*d)) : Chart.Solves (pairedRows T F lin) x ↔
      Member T x ∧ ∀ y, Member T y → (traceRow y).act (F x) = 0 := by
  change _ ↔ Member T x ∧ ∀ y, Member T y → (traceRight (F x)).act y = 0
  rw [←test_basis]
  constructor
  · intro h
    refine ⟨(member_iff T x).mp (fun r hr => h r (List.mem_append_left _ hr)),?_⟩
    intro y hy
    exact h ((traceRow y).pull F lin)
      (List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩))
  · rintro ⟨hx,hy⟩ r hr
    rcases List.mem_append.mp hr with hc|ht
    · exact (member_iff T x).mpr hx r hc
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
      exact hy _ hb

/-- Row order x T y, which becomes y T x in the composition algebra.
The trace is invariant under cyclic rotation to T x y. -/
def weightedRows (T : Setup d) : List (Row (d*d)) :=
  pairedRows T (fun x => product x (pack T.tick)) (product_left_linear _)

def WeightedIdeal (T : Setup d) (x : VecQ (d*d)) : Prop :=
  Member T x ∧ ∀ y, Member T y → (traceRow y).act (product x (pack T.tick))=0

theorem weightedRows_iff (T : Setup d) (x : VecQ (d*d)) :
    Chart.Solves (weightedRows T) x ↔ WeightedIdeal T x :=
  paired_iff T _ (product_left_linear _) x

def weightedChart (T : Setup d) : Chart (d*d) := Chart.solve (weightedRows T)

theorem weighted_correct (T : Setup d) (x : VecQ (d*d)) :
    (weightedChart T).proj x=x ↔ WeightedIdeal T x :=
  ((weightedChart T).fixed_iff (Chart.solve_good _) x).trans (weightedRows_iff T x)

/-- For centralizing inputs this is a representative in the complement
of the weighted kernel selected by the free coordinates of its chart. -/
def shadow (T : Setup d) (x : VecQ (d*d)) := minus x ((weightedChart T).proj x)

theorem weighted_good (T : Setup d) : Chart.Good (weightedChart T) (weightedRows T) :=
  Chart.solve_good _

theorem shadow_linear (T : Setup d) : Linear (shadow T) := by
  constructor
  · intro x y
    unfold shadow
    rw [(weighted_good T).lin.add]
    funext j
    simp only [plus,minus]; grind
  · intro a x
    unfold shadow
    rw [(weighted_good T).lin.mul]
    funext j
    simp only [scale,minus]; grind

theorem shadow_zero_iff (T : Setup d) (x : VecQ (d*d)) :
    shadow T x=OrderGraph.Normalization.zero ↔ WeightedIdeal T x := by
  rw [←weighted_correct]
  constructor
  · intro h
    funext i
    have e := congrFun h i
    simp only [shadow,minus,OrderGraph.Normalization.zero] at e
    grind
  · intro h
    unfold shadow; rw [h]; funext i
    simp only [minus,OrderGraph.Normalization.zero]; grind

theorem shadow_eq (T : Setup d) (x y : VecQ (d*d)) :
    shadow T x=shadow T y ↔ WeightedIdeal T (minus x y) := by
  rw [←shadow_zero_iff,(shadow_linear _).sub]
  constructor
  · intro h; rw [h]; funext i
    simp only [minus,OrderGraph.Normalization.zero]; grind
  · intro h
    funext i
    have e := congrFun h i
    simp only [minus,OrderGraph.Normalization.zero] at e
    grind

theorem member_sub {T : Setup d} {x y : VecQ (d*d)} (h : Member T x)
    (k : Member T y) : Member T (minus x y) := by
  rw [←member_iff] at h k ⊢
  intro r hr
  rw [r.sub,h r hr,k r hr]; grind

theorem shadow_member {T : Setup d} {x : VecQ (d*d)} (h : Member T x) :
    Member T (shadow T x) := by
  have hw := (weightedRows_iff T _).mp ((weighted_good T).image x)
  exact member_sub h hw.1

theorem shadow_idem (T : Setup d) (x : VecQ (d*d)) :
    shadow T (shadow T x) = shadow T x := by
  conv => lhs; arg 2; unfold shadow
  rw [(shadow_linear _).sub,(shadow_zero_iff T _).mpr
    ((weightedRows_iff T _).mp ((weighted_good T).image x))]
  funext i
  simp only [minus,OrderGraph.Normalization.zero]; grind

def shadowGenerators (T : Setup d) := (baseChart T).latticeGenerators.map (shadow T)

theorem shadowGenerators_iff (T : Setup d) (x : VecQ (d*d)) :
    ZSpan (shadowGenerators T) x ↔ ∃ y, Member T y ∧ Chart.IsIntegral y ∧ shadow T y=x := by
  rw [shadowGenerators,ZSpan.map_iff (shadow_linear T)]
  apply exists_congr
  intro y
  rw [(baseChart T).integerKernel_iff (Chart.solve_good _),member_iff,and_assoc]

theorem weighted_iff (T : Setup n) (X : Algebra T) :
    WeightedIdeal T (pack X.val) ↔ invisible T X := by
  have h := (belongs T X.val).mpr X.property
  unfold WeightedIdeal
  rw [and_iff_right h,←pack_mul]
  constructor
  · intro p y
    have e := p (pack y.val) ((belongs T y.val).mpr y.property)
    rw [pair_trace,cycle] at e
    exact e
  · intro p y hy
    let Y : Algebra T := ⟨unpack y,(belongs T _).mp (by rwa [pack_unpack])⟩
    rw [←pack_unpack y,pair_trace,cycle]
    exact p Y

end SFTDimension.ClockTrace.Flex
