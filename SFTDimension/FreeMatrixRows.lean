import SFTDimension.FreeCoordinateElimination

/-! Computable scalar equations for the raw clock centralizer and
its trace annihilator, with and without one time weight. -/
namespace SFTDimension.FreeCoordinateElimination
open Lean.Grind Semiring Std
open OrderGraph.Normalization
open IntegralRounding (sum sum_zero sum_add sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
namespace MatrixRows
variable {d : Nat}
abbrev Mat (d : Nat) := Fin d → Fin d → Rat

private def index (i j : Fin d) : Fin (d*d) :=
  ⟨j.val+d*i.val,by
    have le := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul,Nat.mul_comm i.val d] at le
    omega⟩

private def row (k : Fin (d*d)) : Fin d :=
  ⟨k.val/d,(Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Fin.pos k))).mpr k.isLt⟩

private def col (k : Fin (d*d)) : Fin d :=
  ⟨k.val%d,Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Fin.pos k))⟩

private theorem index_pair (k : Fin (d*d)) : index (row k) (col k)=k :=
  Fin.ext (Nat.mod_add_div k.val d)

private theorem row_index (i j : Fin d) : row (index i j)=i := by
  apply Fin.ext
  change (j.val+d*i.val)/d=i.val
  rw [Nat.add_mul_div_left _ _ (Fin.pos j),Nat.div_eq_of_lt j.isLt,Nat.zero_add]

private theorem col_index (i j : Fin d) : col (index i j)=j := by
  apply Fin.ext
  change (j.val+d*i.val)%d=j.val
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

def flatten (A : Mat d) : Vec (d*d) := fun k=>A (row k) (col k)
def entries (x : Vec (d*d)) : Mat d := fun i j=>x (index i j)

theorem flatten_entries (x : Vec (d*d)) : flatten (entries x)=x := by
  funext k; exact congrArg x (index_pair k)

theorem entries_flatten (A : Mat d) : entries (flatten A)=A := by
  funext i j
  simp [entries,flatten,row_index,col_index]

def product (x y : Vec (d*d)) : Vec (d*d) :=
  flatten (fun i j=>sum d (fun k=>entries x i k*entries y k j))

/-- The (i,j)-entry of XT-TX, as an actual scalar linear row. -/
def commRow (T : Mat d) (i j : Fin d) : Row (d*d) where
  act x := sum d (fun k=>entries x i k*T k j)-sum d (fun k=>T i k*entries x k j)
  add x y := by
    simp only [entries,plus,Semiring.right_distrib,Semiring.left_distrib,sum_add]
    exact (show ∀ a b c e : Rat, (a+b)-(c+e)=(a-c)+(b-e) by intros; grind) _ _ _ _
  mul a x := by
    change sum d (fun k=>(a*entries x i k)*T k j)-sum d (fun k=>T i k*(a*entries x k j)) =
      a*(sum d (fun k=>entries x i k*T k j)-sum d (fun k=>T i k*entries x k j))
    have e : (fun k=>T i k*(a*entries x k j))=(fun k=>a*(T i k*entries x k j)) := by
      funext k; grind
    rw [e]
    simp only [Semiring.mul_assoc,Row.sum_mul]
    grind

def traceRow (b : Vec (d*d)) : Row (d*d) where
  act x := sum d (fun i=>sum d (fun j=>entries x i j*entries b j i))
  add x y := by
    simp only [entries,plus,Semiring.right_distrib,sum_add]
  mul a x := by
    simp only [entries,scale,Semiring.mul_assoc,Row.sum_mul]

/-- The same bilinear pairing, linear in the OTHER argument. -/
def traceRight (x : Vec (d*d)) : Row (d*d) where
  act b := (traceRow b).act x
  add b c := by simp only [traceRow,entries,plus,Semiring.left_distrib,sum_add]
  mul a b := by
    change sum d (fun i=>sum d (fun j=>entries x i j*(a*entries b j i))) = _
    have e (i : Fin d) : (fun j=>entries x i j*(a*entries b j i)) =
        (fun j=>a*(entries x i j*entries b j i)) := by
      funext j; grind
    simp only [e,Row.sum_mul,traceRow]

def commRows (T : Mat d) : List (Row (d*d)) :=
  (List.finRange d).flatMap (fun i=>(List.finRange d).map (fun j=>commRow T i j))

def Centralizes (T : Mat d) (x : Vec (d*d)) : Prop :=
  ∀ i j, sum d (fun k=>entries x i k*T k j)=sum d (fun k=>T i k*entries x k j)

theorem centralizes_iff (T : Mat d) (x : Vec (d*d)) :
    Chart.Solves (commRows T) x ↔ Centralizes T x := by
  constructor
  · intro h i j
    have he := h (commRow T i j) (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩)
    simp only [commRow] at he
    grind
  · intro h r hr
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    simp only [commRow,h i j]; grind

def centralChart (T : Mat d) : Chart (d*d) := Chart.solve (commRows T)

theorem central_correct (T : Mat d) (x : Vec (d*d)) :
    (centralChart T).proj x=x ↔ Centralizes T x :=
  ((centralChart T).fixed_iff (Chart.solve_good _) x).trans (centralizes_iff T x)

theorem product_left_linear (y : Vec (d*d)) : Linear (fun x => product x y) where
  add := by
    intro x z
    funext k
    simp only [product,flatten,entries,plus,right_distrib,sum_add]
  mul := by
    intro a x
    funext k
    simp only [product,flatten,entries,scale,mul_assoc,Row.sum_mul]

theorem test_basis (T : Mat d) (r : Row (d*d)) :
    (∀ y ∈ (centralChart T).vectorBasis, r.act y=0) ↔
      (∀ y, Centralizes T y → r.act y=0) := by
  let P := centralChart T
  have hP : Chart.Good P (commRows T) := Chart.solve_good _
  constructor
  · intro test y hy
    have fix := hP.fix y ((centralizes_iff T y).mpr hy)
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
    exact test _ ((centralizes_iff T _).mp (hP.image (basis i)))

def pairedRows (T : Mat d) (F : Vec (d*d) → Vec (d*d)) (lin : Linear F) : List (Row (d*d)) :=
  commRows T ++ (centralChart T).vectorBasis.map (fun b => (traceRow b).pull F lin)

theorem paired_iff (T : Mat d) (F : Vec (d*d) → Vec (d*d)) (lin : Linear F)
    (x : Vec (d*d)) : Chart.Solves (pairedRows T F lin) x ↔
      Centralizes T x ∧ ∀ y, Centralizes T y → (traceRow y).act (F x) = 0 := by
  change _ ↔ Centralizes T x ∧ ∀ y, Centralizes T y → (traceRight (F x)).act y = 0
  rw [←test_basis]
  constructor
  · intro h
    refine ⟨(centralizes_iff T x).mp (fun r hr => h r (List.mem_append_left _ hr)),?_⟩
    intro y hy
    exact h ((traceRow y).pull F lin)
      (List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩))
  · rintro ⟨hx,hy⟩ r hr
    rcases List.mem_append.mp hr with hc|ht
    · exact (centralizes_iff T x).mpr hx r hc
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
      exact hy _ hb

def radicalRows (T : Mat d) : List (Row (d*d)) :=
  pairedRows T id ⟨fun _ _ => rfl,fun _ _ => rfl⟩

def TraceIdeal (T : Mat d) (x : Vec (d*d)) : Prop :=
  Centralizes T x ∧ ∀ y, Centralizes T y → (traceRow y).act x=0

theorem radicalRows_iff (T : Mat d) (x : Vec (d*d)) :
    Chart.Solves (radicalRows T) x ↔ TraceIdeal T x :=
  paired_iff T id ⟨fun _ _ => rfl,fun _ _ => rfl⟩ x

def radicalChart (T : Mat d) : Chart (d*d) := Chart.solve (radicalRows T)

theorem radical_correct (T : Mat d) (x : Vec (d*d)) :
    (radicalChart T).proj x=x ↔ TraceIdeal T x :=
  ((radicalChart T).fixed_iff (Chart.solve_good _) x).trans (radicalRows_iff T x)

/-- Row order x T y, which becomes y T x in the composition algebra.
The trace is invariant under cyclic rotation to T x y. -/
def weightedRows (T : Mat d) : List (Row (d*d)) :=
  pairedRows T (fun x => product x (flatten T)) (product_left_linear _)

def WeightedIdeal (T : Mat d) (x : Vec (d*d)) : Prop :=
  Centralizes T x ∧ ∀ y, Centralizes T y → (traceRow y).act (product x (flatten T))=0

theorem weightedRows_iff (T : Mat d) (x : Vec (d*d)) :
    Chart.Solves (weightedRows T) x ↔ WeightedIdeal T x :=
  paired_iff T _ (product_left_linear _) x

def weightedChart (T : Mat d) : Chart (d*d) := Chart.solve (weightedRows T)

theorem weighted_correct (T : Mat d) (x : Vec (d*d)) :
    (weightedChart T).proj x=x ↔ WeightedIdeal T x :=
  ((weightedChart T).fixed_iff (Chart.solve_good _) x).trans (weightedRows_iff T x)

/-- For centralizing inputs this is a representative in the complement
of the weighted kernel selected by the free coordinates of its chart. -/
def shadow (T : Mat d) (x : Vec (d*d)) := minus x ((weightedChart T).proj x)

theorem weighted_good (T : Mat d) : Chart.Good (weightedChart T) (weightedRows T) :=
  Chart.solve_good _

theorem shadow_linear (T : Mat d) : Linear (shadow T) := by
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

theorem shadow_zero_iff (T : Mat d) (x : Vec (d*d)) :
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

theorem shadow_eq (T : Mat d) (x y : Vec (d*d)) :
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

theorem central_sub {T : Mat d} {x y : Vec (d*d)} (h : Centralizes T x)
    (k : Centralizes T y) : Centralizes T (minus x y) := by
  rw [←centralizes_iff] at h k ⊢
  intro r hr
  rw [r.sub,h r hr,k r hr]; grind

theorem shadow_central {T : Mat d} {x : Vec (d*d)} (h : Centralizes T x) :
    Centralizes T (shadow T x) := by
  have hw := (weightedRows_iff T _).mp ((weighted_good T).image x)
  exact central_sub h hw.1

theorem shadow_idem (T : Mat d) (x : Vec (d*d)) :
    shadow T (shadow T x) = shadow T x := by
  conv => lhs; arg 2; unfold shadow
  rw [(shadow_linear _).sub,(shadow_zero_iff T _).mpr
    ((weightedRows_iff T _).mp ((weighted_good T).image x))]
  funext i
  simp only [minus,OrderGraph.Normalization.zero]; grind

theorem shadow_free (T : Mat d) (x : Vec (d*d)) (i : Fin (d*d))
    (hi : (weightedChart T).free i=true) : shadow T x i=0 := by
  unfold shadow minus
  rw [(weighted_good T).keep x i hi]; grind

theorem shadow_trace (T : Mat d) {x y : Vec (d*d)}
    (hx : Centralizes T x) (hy : Centralizes T y) :
    shadow T x=shadow T y ↔
      ∀ z, Centralizes T z → (traceRow z).act (product x (flatten T)) =
        (traceRow z).act (product y (flatten T)) := by
  rw [shadow_eq,WeightedIdeal,and_iff_right (central_sub hx hy)]
  have e : product (minus x y) (flatten T) =
      minus (product x (flatten T)) (product y (flatten T)) :=
    (product_left_linear _).sub x y
  rw [e]
  apply forall_congr'; intro z
  apply forall_congr'; intro _
  rw [(traceRow z).sub]
  exact (show ∀ a b : Rat, a-b=0 ↔ a=b by intros; grind) _ _

def shadowGenerators (T : Mat d) := (centralChart T).latticeGenerators.map (shadow T)

theorem shadowGenerators_iff (T : Mat d) (x : Vec (d*d)) :
    ZSpan (shadowGenerators T) x ↔ ∃ y, Centralizes T y ∧ Chart.IsIntegral y ∧ shadow T y=x := by
  rw [shadowGenerators,ZSpan.map_iff (shadow_linear T)]
  apply exists_congr
  intro y
  rw [(centralChart T).integerKernel_iff (Chart.solve_good _),centralizes_iff,and_assoc]

#print axioms central_correct
#print axioms weighted_correct
#print axioms shadow_trace
#print axioms shadowGenerators_iff
end MatrixRows
end SFTDimension.FreeCoordinateElimination
