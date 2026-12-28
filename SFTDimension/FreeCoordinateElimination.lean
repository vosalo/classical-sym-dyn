import SFTDimension.OrderGraphNormalization
import SFTDimension.IntegralRounding
import SFTDimension.AbsolutePolynomialRationalLift

/-! Executable rational homogeneous elimination with a coordinate retraction,
its complementary span projection and generators of the full integral
solution lattice by a finite denominator box. -/
namespace SFTDimension.FreeCoordinateElimination
open Lean.Grind Semiring Std
open OrderGraph.Normalization
open IntegralRounding (sum sum_zero sum_add sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast

abbrev Vec (n : Nat) := V Rat (Fin n)
variable {n m : Nat}

def basis (j : Fin n) : Vec n := fun i=>if i=j then 1 else 0

/-- Scalar linear row. Proof fields are erased; the function is computable. -/
structure Row (n : Nat) where
  act : Vec n → Rat
  add : ∀ x y, act (plus x y)=act x+act y
  mul : ∀ a x, act (scale a x)=a*act x

namespace Row
variable (r : Row n)

theorem zero : r.act OrderGraph.Normalization.zero=0 := by
  have t := r.mul 0 OrderGraph.Normalization.zero
  have eq : scale (0:Rat) (OrderGraph.Normalization.zero : Vec n)=OrderGraph.Normalization.zero := by
    funext i; simp [scale,OrderGraph.Normalization.zero]
  rw [eq,Semiring.zero_mul] at t
  exact t

theorem sub (x y : Vec n) : r.act (minus x y)=r.act x-r.act y := by
  have eq : minus x y=plus x (scale (-1:Rat) y) := by
    funext i; simp only [minus,plus,scale]; grind
  rw [eq,r.add,r.mul]; grind

def pull (p : Vec n → Vec n) (hp : Linear p) : Row n where
  act x := r.act (p x)
  add x y := by rw [hp.add,r.add]
  mul a x := by rw [hp.mul,r.mul]

def coordinate (i : Fin n) : Row n where
  act x := x i
  add _ _ := rfl
  mul _ _ := rfl

theorem sum_mul (a : Rat) (f : Fin m → Rat) :
    sum m (fun i=>a*f i)=a*sum m f := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    simp only [sum]
    rw [ih (fun i=>f i.castSucc),Semiring.left_distrib]

/-- Every input row is represented by its actual rational coefficient list. -/
def fromCoeff (c : Vec n) : Row n where
  act x := sum n (fun i=>c i*x i)
  add x y := by
    change sum n (fun i=>c i*(x i+y i))=_
    simp only [Semiring.left_distrib]
    exact sum_add _ _
  mul a x := by
    change sum n (fun i=>c i*(a*x i))=a*sum n (fun i=>c i*x i)
    have eq : (fun i=>c i*(a*x i))=(fun i=>a*(c i*x i)) := by
      funext i; grind
    rw [eq,sum_mul]

/-- Finite additivity, derived from `Row.add`. -/
theorem finiteSum (g : Fin m → Vec n) :
    r.act (fun i=>sum m (fun j=>g j i))=sum m (fun j=>r.act (g j)) := by
  induction m with
  | zero => exact r.zero
  | succ m ih =>
    change r.act (plus (fun i=>sum m (fun j=>g j.castSucc i)) (g (Fin.last m))) =
      sum m (fun j=>r.act (g j.castSucc))+r.act (g (Fin.last m))
    rw [r.add,ih]

/-- Exact row expansion in the original coordinate vectors. -/
theorem expand (x : Vec n) : r.act x=sum n (fun j=>x j*r.act (basis j)) := by
  have decomp : (fun i=>sum n (fun j=>(scale (x j) (basis j)) i))=x := by
    funext i
    have e : (fun j=>(scale (x j) (basis j)) i)=(fun j=>if j=i then x i else 0) := by
      funext j
      by_cases h : j=i
      · subst j; simp [scale,basis]
      · simp [scale,basis,h,Ne.symm h]
    rw [e,sum_pick]
  calc
    r.act x = r.act (fun i=>sum n (fun j=>(scale (x j) (basis j)) i)) := congrArg r.act decomp.symm
    _ = sum n (fun j=>r.act (scale (x j) (basis j))) := r.finiteSum _
    _ = _ := by simp only [r.mul]

theorem coeff_add (x y z : Vec n) :
    (fromCoeff (plus x y)).act z=(fromCoeff x).act z+(fromCoeff y).act z := by
  simp only [fromCoeff,plus,Semiring.right_distrib]
  exact sum_add _ _

theorem coeff_scale (a : Rat) (x z : Vec n) :
    (fromCoeff (scale a x)).act z=a*(fromCoeff x).act z := by
  simp only [fromCoeff,scale,Semiring.mul_assoc]
  exact sum_mul _ _

theorem coeff_basis (i : Fin n) (x : Vec n) : (fromCoeff (basis i)).act x=x i := by
  change sum n (fun j=>basis i j*x j)=x i
  have eq : (fun j=>basis i j*x j)=(fun j=>if j=i then x i else 0) := by
    funext j; by_cases e : j=i
    · subst j; simp [basis]
    · simp [basis,e]
  rw [eq,sum_pick]

end Row

/-- Finite rational linear span, with no imported dimension theory. -/
inductive Span (gs : List (Vec n)) : Vec n → Prop where
  | zero : Span gs OrderGraph.Normalization.zero
  | gen (g : Vec n) : g∈gs → Span gs g
  | add {x y : Vec n} : Span gs x → Span gs y → Span gs (plus x y)
  | times (a : Rat) {x : Vec n} : Span gs x → Span gs (scale a x)

namespace Span
variable {gs hs : List (Vec n)}

theorem mono (incl : ∀ g∈gs, g∈hs) {x : Vec n} (h : Span gs x) : Span hs x := by
  induction h with
  | zero => exact .zero
  | gen g hg => exact .gen g (incl g hg)
  | add h₁ h₂ ih₁ ih₂ => exact .add ih₁ ih₂
  | times a _ ih => exact .times a ih

theorem sub {x y : Vec n} (hx : Span gs x) (hy : Span gs y) : Span gs (minus x y) := by
  have eq : minus x y=plus x (scale (-1:Rat) y) := by
    funext i; simp only [minus,plus,scale]; grind
  rw [eq]; exact .add hx (.times _ hy)

end Span

/-- Ordinary integer span, kept distinct from rational `Span`. -/
inductive ZSpan (gs : List (Vec n)) : Vec n → Prop where
  | zero : ZSpan gs OrderGraph.Normalization.zero
  | gen (g : Vec n) : g∈gs → ZSpan gs g
  | add {x y : Vec n} : ZSpan gs x → ZSpan gs y → ZSpan gs (plus x y)
  | times (a : Int) {x : Vec n} : ZSpan gs x → ZSpan gs (scale (a:Rat) x)

/-- Both pieces of data are finite-coordinate functions, with no choice
or proof-dependent computation. -/
structure Chart (n : Nat) where
  proj : Vec n → Vec n
  free : Fin n → Bool

namespace Chart
variable (P : Chart n)

def start : Chart n := ⟨id,fun _=>true⟩

def nonzeroAt (r : Row n) (i : Fin n) : Bool := P.free i && decide (r.act (P.proj (basis i))≠0)

def pivot (r : Row n) : Option (Fin n) := (List.finRange n).find? (P.nonzeroAt r)

def cut (r : Row n) (j : Fin n) : Chart n where
  proj x := minus (P.proj x) (scale (r.act (P.proj x) * (r.act (P.proj (basis j)))⁻¹) (P.proj (basis j)))
  free i := if i=j then false else P.free i

def step (r : Row n) : Chart n :=
  match P.pivot r with
  | none => P
  | some j => P.cut r j

/-- Rows are consumed in reverse input order. -/
def solve : List (Row n) → Chart n
  | [] => start
  | r::rs => (solve rs).step r

def Solves (rs : List (Row n)) (x : Vec n) : Prop := ∀ r ∈ rs, r.act x=0

structure Good (P : Chart n) (rs : List (Row n)) : Prop where
  lin : Linear P.proj
  drop : ∀ j, P.free j=false → P.proj (basis j)=OrderGraph.Normalization.zero
  keep : ∀ x j, P.free j=true → P.proj x j=x j
  image : ∀ x, Solves rs (P.proj x)
  fix : ∀ x, Solves rs x → P.proj x=x

theorem good_start : Good (start : Chart n) [] where
  lin := ⟨fun _ _=>rfl,fun _ _=>rfl⟩
  drop := by intro j h; simp [start] at h
  keep := fun _ _ _=>rfl
  image := by intro x r h; simp at h
  fix := fun _ _=>rfl

private theorem cut_linear (r : Row n) (j : Fin n) (h : Linear P.proj) : Linear (P.cut r j).proj := by
  constructor
  · intro x y
    simp only [cut,h.add,r.add]
    funext i
    simp only [plus,minus,scale]; grind
  · intro a x
    simp only [cut,h.mul,r.mul]
    funext i
    simp only [scale,minus]; grind

private theorem cut_row (r : Row n) (j : Fin n) (nz : r.act (P.proj (basis j))≠0) (x : Vec n) :
    r.act ((P.cut r j).proj x)=0 := by
  simp only [cut,r.sub,r.mul]
  rw [Semiring.mul_assoc,Field.inv_mul_cancel nz,Semiring.mul_one]
  grind

private theorem cut_good (r : Row n) (j : Fin n) (_hj : P.free j=true)
    (nz : r.act (P.proj (basis j))≠0) {rs : List (Row n)} (h : Good P rs) : Good (P.cut r j) (r::rs) where
  lin := P.cut_linear r j h.lin
  drop := by
    intro i hi
    by_cases e : i=j
    · subst i
      simp only [cut,Field.mul_inv_cancel nz]
      funext k; simp only [minus,scale,OrderGraph.Normalization.zero]; grind
    · have old : P.free i=false := by simpa [cut,e] using hi
      have hd := h.drop i old
      simp only [cut,hd,r.zero,Semiring.zero_mul]
      funext k; simp [minus,scale,OrderGraph.Normalization.zero]; grind
  keep := by
    intro x i hi
    have e : i≠j := by
      intro eq; subst i; simp [cut] at hi
    have old : P.free i=true := by simpa [cut,e] using hi
    have eq := h.keep (basis j) i old
    simp [basis,e] at eq
    simp [cut,minus,scale,eq,h.keep x i old]; grind
  image := by
    intro x a ha
    simp only [List.mem_cons] at ha
    rcases ha with e|old
    · subst a; exact P.cut_row r j nz x
    · simp only [cut,a.sub,a.mul,h.image x a old,h.image (basis j) a old,Semiring.mul_zero]
      grind
  fix := by
    intro x hx
    have old : Solves rs x := by intro a ha; exact hx a (List.mem_cons_of_mem _ ha)
    have new := hx r (List.mem_cons_self)
    simp only [cut,h.fix x old,new,Semiring.zero_mul]
    funext i; simp [minus,scale]; grind

private theorem no_pivot_row (r : Row n) (e : P.pivot r=none) {rs : List (Row n)}
    (h : Good P rs) (x : Vec n) : r.act (P.proj x)=0 := by
  change (r.pull P.proj h.lin).act x=0
  rw [(r.pull P.proj h.lin).expand]
  apply sum_zero
  intro i
  change x i*r.act (P.proj (basis i))=0
  cases hi : P.free i with
  | false => rw [h.drop i hi,r.zero,Semiring.mul_zero]
  | true =>
    by_cases hz : r.act (P.proj (basis i))=0
    · rw [hz,Semiring.mul_zero]
    · have bad := List.find?_eq_none.mp (show (List.finRange n).find? (P.nonzeroAt r)=none from e)
          i (List.mem_finRange i)
      exact False.elim (bad (by simp [nonzeroAt,hi,hz]))

theorem step_good (r : Row n) {rs : List (Row n)} (h : Good P rs) : Good (P.step r) (r::rs) := by
  cases e : P.pivot r with
  | none =>
    simp only [step,e]
    refine ⟨h.lin,h.drop,h.keep,?_,?_⟩
    · intro x a ha
      simp only [List.mem_cons] at ha
      rcases ha with he|ha
      · subst a; exact P.no_pivot_row r e h x
      · exact h.image x a ha
    · intro x hx; exact h.fix x (fun a ha=>hx a (List.mem_cons_of_mem _ ha))
  | some j =>
    have ok := List.find?_some (show (List.finRange n).find? (P.nonzeroAt r)=some j from e)
    have ok' : P.free j=true ∧ r.act (P.proj (basis j))≠0 := by simpa [nonzeroAt] using ok
    simp only [step,e]
    exact P.cut_good r j ok'.1 ok'.2 h

/-- Totality and both directions of homogeneous kernel correctness. -/
theorem solve_good (rs : List (Row n)) : Good (solve rs) rs := by
  induction rs with
  | nil => exact good_start
  | cons r rs ih => exact (solve rs).step_good r ih

theorem fixed_iff {rs : List (Row n)} (h : Good P rs) (x : Vec n) : P.proj x=x ↔ Solves rs x := by
  constructor
  · intro e; rw [←e]; exact h.image x
  · exact h.fix x

/-- Full active-column expansion and its coordinate provenance. -/
theorem column_expansion {rs : List (Row n)} (h : Good P rs) (x : Vec n) :
    P.proj x = fun i=>sum n (fun j=>x j*P.proj (basis j) i) := by
  funext i
  exact ((Row.coordinate i).pull P.proj h.lin).expand x

def vectorBasis : List (Vec n) :=
  ((List.finRange n).filter P.free).map (fun i=>P.proj (basis i))

/-- Off-mask columns vanish; on-mask coordinate rows recover coefficients
uniquely. This is independence as well as spanning, without using a
rank theorem. -/
theorem coefficient_readout {rs : List (Row n)} (h : Good P rs) (u : Vec n) (i : Fin n)
    (hi : P.free i=true) : sum n (fun j=>u j*P.proj (basis j) i)=u i := by
  rw [←congrFun (P.column_expansion h u) i,h.keep u i hi]

/-- Transpose of the coordinate map; this is executable from its columns. -/
def transpose (x : Vec n) : Vec n := fun i=>(Row.fromCoeff x).act (P.proj (basis i))

def spanProj (x : Vec n) : Vec n := minus x (P.transpose x)

def spanChart : Chart n := ⟨P.spanProj,fun i=>!(P.free i)⟩

theorem transpose_linear : Linear P.transpose where
  add x y := by funext i; exact Row.coeff_add x y _
  mul a x := by funext i; exact Row.coeff_scale a x _

theorem spanProj_linear : Linear P.spanProj where
  add x y := by
    simp only [spanProj,P.transpose_linear.add]
    funext i; simp only [plus,minus]; grind
  mul a x := by
    simp only [spanProj,P.transpose_linear.mul]
    funext i; simp only [scale,minus]; grind

/-- Transposing the rank-one update retains explicit generator provenance.
There is no use of dimension or rank-nullity. -/
theorem span_cut (g : Vec n) (j : Fin n) (x : Vec n) :
    (P.cut (Row.fromCoeff g) j).spanProj x =
      plus (P.spanProj x) (scale ((Row.fromCoeff x).act (P.proj (basis j)) *
        ((Row.fromCoeff g).act (P.proj (basis j)))⁻¹) (P.transpose g)) := by
  funext i
  simp only [spanProj,transpose,minus,plus,scale,cut,Row.sub,Row.mul]
  grind

def spanRows (gs : List (Vec n)) : Chart n := solve (gs.map Row.fromCoeff)

/-- The transpose complement's image lies in the span of actual
input vectors, with the recursive rank-one identity as proof. -/
theorem span_in (gs : List (Vec n)) (x : Vec n) : Span gs ((spanRows gs).spanProj x) := by
  induction gs generalizing x with
  | nil =>
    have he : (spanRows ([]:List (Vec n))).spanProj x=OrderGraph.Normalization.zero := by
      funext i
      change x i-(Row.fromCoeff x).act (basis i)=0
      have eq : (Row.fromCoeff x).act (basis i)=x i := by
        change sum n (fun j=>x j*basis i j)=x i
        have e : (fun j=>x j*basis i j)=(fun j=>if j=i then x i else 0) := by
          funext j; by_cases e : j=i
          · subst j; simp [basis]
          · simp [basis,e]
        rw [e,sum_pick]
      rw [eq]; grind
    rw [he]; exact .zero
  | cons g gs ih =>
    let P := spanRows gs
    change Span (g::gs) ((P.step (Row.fromCoeff g)).spanProj x)
    have pre (y : Vec n) : Span (g::gs) (P.spanProj y) :=
      Span.mono (fun a ha=>List.mem_cons_of_mem _ ha) (ih y)
    cases e : P.pivot (Row.fromCoeff g) with
    | none => simpa [step,e] using pre x
    | some j =>
      simp only [step,e,span_cut]
      have eq : P.transpose g=minus g (P.spanProj g) := by
        funext i; simp only [spanProj,minus]; grind
      rw [eq]
      exact .add (pre x) (.times _ (Span.sub (.gen _ List.mem_cons_self) (pre g)))

/-- The transpose kills each generator, and hence its full span. -/
theorem transpose_kills (gs : List (Vec n)) {x : Vec n} (hx : Span gs x) :
    (spanRows gs).transpose x=OrderGraph.Normalization.zero := by
  let P := spanRows gs
  have h : Good P (gs.map Row.fromCoeff) := solve_good _
  induction hx with
  | zero => exact P.transpose_linear.zero
  | gen g hg =>
    funext i
    exact h.image (basis i) (Row.fromCoeff g) (List.mem_map.mpr ⟨g,hg,rfl⟩)
  | add hx hy ix iy =>
    rw [P.transpose_linear.add,ix,iy]
    funext i; simp [plus,OrderGraph.Normalization.zero]; grind
  | times a hx ix =>
    rw [P.transpose_linear.mul,ix]
    funext i; simp [scale,OrderGraph.Normalization.zero]

theorem span_fix (gs : List (Vec n)) {x : Vec n} (hx : Span gs x) :
    (spanRows gs).spanProj x=x := by
  rw [spanProj,transpose_kills gs hx]
  funext i; simp [minus,OrderGraph.Normalization.zero]; grind

theorem span_membership_iff (gs : List (Vec n)) (x : Vec n) :
    (spanRows gs).transpose x=OrderGraph.Normalization.zero ↔ Span gs x := by
  constructor
  · intro hx
    have eq : (spanRows gs).spanProj x=x := by
      rw [spanProj,hx]; funext i; simp [minus,OrderGraph.Normalization.zero]; grind
    rw [←eq]; exact span_in gs x
  · exact transpose_kills gs

/-- The complementary chart's free entries are precisely the old
inactive entries. Its columns now serve as a basis of the generator span. -/
theorem spanChart_keep {rs : List (Row n)} (h : Good P rs) (x : Vec n) (i : Fin n)
    (hi : P.spanChart.free i=true) : P.spanChart.proj x i=x i := by
  have old : P.free i=false := by
    cases e : P.free i with
    | false => rfl
    | true => simp [spanChart,e] at hi
  change x i-(Row.fromCoeff x).act (P.proj (basis i))=x i
  rw [h.drop i old,(Row.fromCoeff x).zero]; grind

theorem spanChart_drop {rs : List (Row n)} (h : Good P rs) (i : Fin n)
    (hi : P.spanChart.free i=false) : P.spanChart.proj (basis i)=OrderGraph.Normalization.zero := by
  have old : P.free i=true := by
    cases e : P.free i with
    | false => simp [spanChart,e] at hi
    | true => rfl
  have eq : P.transpose (basis i)=basis i := by
    funext j
    change (Row.fromCoeff (basis i)).act (P.proj (basis j))=basis i j
    rw [Row.coeff_basis,h.keep (basis j) i old]
    by_cases e : j=i
    · subst j; rfl
    · simp [basis,e,Ne.symm e]
  change minus (basis i) (P.transpose (basis i))=OrderGraph.Normalization.zero
  rw [eq]; funext j; simp [minus,OrderGraph.Normalization.zero]; grind

/-- A direct chart of the row span, functioning as an executable
rational basis producer via `vectorBasis`. -/
def span (gs : List (Vec n)) : Chart n := (spanRows gs).spanChart

/-! `span_in`, `span_fix`, `spanChart_drop` and `spanChart_keep` give the
same coordinate-retraction conditions as `Good` with `Span gs` in place
of the row-equation predicate. They justify the complement's columns
and the quotient coordinate map. -/

/-- Integral-kernel generator producer: standard denominator product,
finite residue-box enumeration and exact integrality test. The complete
paper proof is in the companion note; the proof script follows below. -/
def denominator : Nat :=
  ((List.finRange n).flatMap (fun j=>(List.finRange n).map (fun i=>(P.proj (basis j) i).den))).foldr (·*·) 1

/-- Enumerate vectors of residue coordinates, using no unbounded search. -/
def boxes (L : Nat) : (m : Nat) → List (Vec m)
  | 0 => [fun _=>0]
  | m+1 => (List.range L).flatMap (fun a=>(boxes L m).map (fun x=>fun i=>Fin.lastCases (a:Rat) x i))

/-- Integrality test by equality with the reduced rational numerator. -/
def integral (x : Vec n) : Bool := (List.finRange n).all (fun i=>decide (((x i).num:Rat)=x i))

def IsIntegral (x : Vec n) : Prop := ∀ i, ∃ z : Int, (z:Rat)=x i

theorem integral_iff (x : Vec n) : integral x=true ↔ IsIntegral x := by
  simp only [integral,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_iff]
  constructor
  · intro h i; exact ⟨_,h i⟩
  · intro h i; obtain ⟨a,ha⟩ := h i
    rw [←ha,Rat.num_intCast]

private theorem integer_zero : IsIntegral (OrderGraph.Normalization.zero : Vec n) := by
  intro i; exact ⟨0,rfl⟩

private theorem integer_add {x y : Vec n} (hx : IsIntegral x) (hy : IsIntegral y) : IsIntegral (plus x y) := by
  intro i; obtain ⟨a,ha⟩ := hx i; obtain ⟨b,hb⟩ := hy i
  exact ⟨a+b,by rw [Rat.intCast_add,ha,hb] <;> rfl⟩

private theorem integer_sub {x y : Vec n} (hx : IsIntegral x) (hy : IsIntegral y) : IsIntegral (minus x y) := by
  intro i; obtain ⟨a,ha⟩ := hx i; obtain ⟨b,hb⟩ := hy i
  exact ⟨a-b,by rw [Ring.intCast_sub,ha,hb] <;> rfl⟩

private theorem integer_scale (a : Int) {x : Vec n} (hx : IsIntegral x) : IsIntegral (scale (a:Rat) x) := by
  intro i; obtain ⟨b,hb⟩ := hx i
  exact ⟨a*b,by rw [Rat.intCast_mul,hb] <;> rfl⟩

def latticeGenerators : List (Vec n) :=
  (P.vectorBasis.map (scale (P.denominator:Rat))) ++
  (((boxes P.denominator n).map P.proj).filter integral)

/-- Complete finite residue enumeration in original ambient coordinates. -/
theorem boxes_complete (L : Nat) (v : Fin m → Nat) (bound : ∀ i, v i<L) :
    (fun i=>(v i:Rat))∈boxes L m := by
  induction m with
  | zero =>
    apply List.mem_singleton.mpr
    funext i; exact Fin.elim0 i
  | succ m ih =>
    apply List.mem_flatMap.mpr
    refine ⟨v (Fin.last m),List.mem_range.mpr (bound _),?_⟩
    apply List.mem_map.mpr
    refine ⟨fun i=>(v i.castSucc:Rat),ih _ (fun i=>bound i.castSucc),?_⟩
    funext i
    cases i using Fin.lastCases <;> simp

private def denProd (l : List Rat) : Nat := (l.map Rat.den).foldr (·*·) 1

private theorem denProd_pos (l : List Rat) : 0<denProd l := by
  induction l with
  | nil => decide
  | cons a l ih => exact Nat.mul_pos a.den_pos ih

private theorem denProd_clears (l : List Rat) {x : Rat} (hx : x∈l) :
    ∃ z : Int, (z:Rat)=(denProd l:Rat)*x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with e|e
    · subst x
      refine ⟨a.num*(denProd l:Int),?_⟩
      change _=((a.den*denProd l:Nat):Rat)*a
      rw [Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_mul]
      have eq := SFTDimension.AbsolutePolynomialRationalLift.den_mul a
      grind
    · obtain ⟨z,hz⟩ := ih e
      refine ⟨(a.den:Int)*z,?_⟩
      change _=((a.den*denProd l:Nat):Rat)*x
      rw [Rat.intCast_mul,Rat.intCast_natCast,hz,Rat.natCast_mul,Semiring.mul_assoc]

private def allEntries : List Rat :=
  (List.finRange n).flatMap (fun j=>(List.finRange n).map (fun i=>P.proj (basis j) i))

private theorem denom_eq : P.denominator=denProd P.allEntries := by
  simp only [denominator,denProd,allEntries,List.map_flatMap,List.map_map] <;> rfl

theorem denominator_pos : 0<P.denominator := by rw [P.denom_eq]; exact denProd_pos _

theorem denominator_integral (j : Fin n) : IsIntegral (scale (P.denominator:Rat) (P.proj (basis j))) := by
  intro i
  rw [P.denom_eq]
  exact denProd_clears _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩)

/-- Every named ordinary generator preserves the exact row equations and
is integral in the original coordinates. -/
theorem generator_sound {rs : List (Row n)} (h : Good P rs) {x : Vec n}
    (hx : x∈P.latticeGenerators) : Solves rs x ∧ IsIntegral x := by
  rcases List.mem_append.mp hx with left|right
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp left
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    refine ⟨?_,P.denominator_integral j⟩
    intro r hr
    rw [r.mul,h.image (basis j) r hr,Semiring.mul_zero]
  · obtain ⟨hm,hi⟩ := List.mem_filter.mp right
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨h.image q,(integral_iff _).mp hi⟩

theorem lattice_sound {rs : List (Row n)} (h : Good P rs) {x : Vec n}
    (hx : ZSpan P.latticeGenerators x) : Solves rs x ∧ IsIntegral x := by
  induction hx with
  | zero => exact ⟨fun r _=>r.zero,integer_zero⟩
  | gen g hg => exact P.generator_sound h hg
  | add hx hy ix iy =>
    refine ⟨?_,integer_add ix.2 iy.2⟩
    intro r hr; rw [r.add,ix.1 r hr,iy.1 r hr]; grind
  | times a hx ix =>
    refine ⟨?_,integer_scale _ ix.2⟩
    intro r hr; rw [r.mul,ix.1 r hr,Semiring.mul_zero]

private theorem zspan_sum (gs : List (Vec n)) (v : Fin m → Vec n)
    (each : ∀ j, ZSpan gs (v j)) : ZSpan gs (fun i=>sum m (fun j=>v j i)) := by
  induction m with
  | zero => exact .zero
  | succ m ih =>
    exact .add (ih _ (fun j=>each j.castSucc)) (each (Fin.last m))

/-- Complete direction: divide every ambient integral coordinate by L,
project the equality, and keep the one remainder vector. Neither Smith
normal form nor an independent integral basis is required. -/
theorem lattice_complete {rs : List (Row n)} (h : Good P rs) (x : Vec n)
    (hx : Solves rs x) (hi : IsIntegral x) : ZSpan P.latticeGenerators x := by
  let L := P.denominator
  have Lp : 0<L := P.denominator_pos
  let u : Fin n → Int := fun i=>(x i).num
  have ux (i : Fin n) : (u i:Rat)=x i := by
    obtain ⟨a,ha⟩ := hi i
    change ((x i).num:Rat)=x i
    rw [←ha,Rat.num_intCast]
  let q : Fin n → Nat := fun i=>(u i%(L:Int)).toNat
  have qb (i : Fin n) : q i<L := by
    have := Int.emod_lt_of_pos (u i) (show (0:Int)<L by omega)
    unfold q; omega
  let w : Vec n := fun i=>(q i:Rat)
  let z : Fin n → Int := fun i=>u i/(L:Int)
  let v : Vec n := fun i=>(z i:Rat)
  have split : x=plus w (scale (L:Rat) v) := by
    funext i
    have ee := Int.emod_add_mul_ediv (u i) (L:Int)
    have eq := congrArg (fun a : Int=>(a:Rat)) ee
    have nz := Int.emod_nonneg (u i) (show (L:Int)≠0 by omega)
    change x i=(q i:Rat)+(L:Rat)*(z i:Rat)
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,ux] at eq
    rw [←eq]
    unfold q z
    rw [←Rat.intCast_natCast ((u i%(L:Int)).toNat),Int.toNat_of_nonneg nz]
  let term (j : Fin n) := scale (z j:Rat) (scale (L:Rat) (P.proj (basis j)))
  have terms (j : Fin n) : ZSpan P.latticeGenerators (term j) := by
    cases e : P.free j with
    | false =>
      have eq : term j=OrderGraph.Normalization.zero := by
        unfold term; rw [h.drop j e]
        funext i; simp [scale,OrderGraph.Normalization.zero]
      rw [eq]; exact .zero
    | true =>
      apply ZSpan.times
      apply ZSpan.gen
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_map.mpr
        ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,e⟩,rfl⟩,rfl⟩)
  have linearTerm : P.proj (scale (L:Rat) v)=fun i=>sum n (fun j=>term j i) := by
    rw [P.column_expansion h]
    funext i
    apply congrArg (sum n)
    funext j
    simp only [term,scale,v]; grind
  have goodv : ZSpan P.latticeGenerators (P.proj (scale (L:Rat) v)) := by
    rw [linearTerm]; exact zspan_sum _ _ terms
  have eq : x=plus (P.proj w) (P.proj (scale (L:Rat) v)) := by
    rw [←h.lin.add,←split,h.fix x hx]
  have eq' : P.proj w=minus x (P.proj (scale (L:Rat) v)) := by
    rw [eq]; funext i; simp only [plus,minus]; grind
  have wi : IsIntegral (P.proj w) := by
    rw [eq']; exact integer_sub hi (P.lattice_sound h goodv).2
  rw [eq]
  refine .add (.gen _ ?_) goodv
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr
    ⟨w,boxes_complete L q qb,rfl⟩,(integral_iff _).mpr wi⟩)

theorem integerKernel_iff {rs : List (Row n)} (h : Good P rs) (x : Vec n) :
    ZSpan P.latticeGenerators x ↔ Solves rs x ∧ IsIntegral x :=
  ⟨P.lattice_sound h,fun q=>P.lattice_complete h x q.1 q.2⟩

/-! The denominator boxes include all ambient coordinates. Inactive ones
are immaterial by Good.drop. -/

theorem rationalKernel_iff {rs : List (Row n)} (h : Good P rs) (x : Vec n) :
    Span P.latticeGenerators x ↔ Solves rs x := by
  constructor
  · intro hx
    induction hx with
    | zero => exact fun r _ => r.zero
    | gen g hg => exact (P.generator_sound h hg).1
    | add _ _ p q =>
      intro r hr
      rw [r.add,p r hr,q r hr,add_zero]
    | times a _ p =>
      intro r hr
      rw [r.mul,p r hr,mul_zero]
  · intro hx
    have nonzero : (P.denominator:Rat) ≠ 0 := by
      have := Rat.natCast_pos.mpr P.denominator_pos
      grind
    have terms (j : Fin n) : Span P.latticeGenerators (P.proj (basis j)) := by
      cases e : P.free j with
      | false => rw [h.drop j e]; exact .zero
      | true =>
        have mem : scale (P.denominator:Rat) (P.proj (basis j)) ∈ P.latticeGenerators :=
          List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_map.mpr
            ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,e⟩,rfl⟩,rfl⟩)
        have eq : scale (P.denominator:Rat)⁻¹
            (scale (P.denominator:Rat) (P.proj (basis j))) = P.proj (basis j) := by
          funext i
          simp only [scale,←mul_assoc,Field.inv_mul_cancel nonzero,one_mul]
        exact eq ▸ Span.times _ (Span.gen _ mem)
    have span_sum {m} (v : Fin m → Vec n)
        (each : ∀ j, Span P.latticeGenerators (v j)) :
        Span P.latticeGenerators (fun i=>sum m (fun j=>v j i)) := by
      induction m with
      | zero => exact .zero
      | succ m ih => exact .add (ih _ (fun j=>each j.castSucc)) (each (Fin.last m))
    rw [←h.fix x hx,P.column_expansion h]
    exact span_sum (fun j=>scale (x j) (P.proj (basis j))) (fun j=>.times _ (terms j))

end Chart

theorem ZSpan.map_iff {f : Vec n → Vec n} (hf : Linear f) (gs : List (Vec n)) (x : Vec n) :
    ZSpan (gs.map f) x ↔ ∃ y, ZSpan gs y ∧ f y=x := by
  constructor
  · intro hx
    induction hx with
    | zero => exact ⟨_,.zero,hf.zero⟩
    | gen g hg =>
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hg
      exact ⟨_,.gen y hy,rfl⟩
    | add _ _ p q =>
      obtain ⟨x,hx,rfl⟩ := p
      obtain ⟨y,hy,rfl⟩ := q
      exact ⟨_,.add hx hy,hf.add x y⟩
    | times a _ p =>
      obtain ⟨x,hx,rfl⟩ := p
      exact ⟨_,.times a hx,hf.mul _ x⟩
  · rintro ⟨y,hy,rfl⟩
    induction hy with
    | zero => rw [hf.zero]; exact .zero
    | gen g hg => exact .gen _ (List.mem_map.mpr ⟨g,hg,rfl⟩)
    | add _ _ p q => rw [hf.add]; exact .add p q
    | times a _ p => rw [hf.mul]; exact .times a p

end SFTDimension.FreeCoordinateElimination
