import SFTDimension.FreeMatrixRows
import SFTDimension.NormalRing

/-! Coordinate conversion between row equations and composition endomorphisms.
Works even in dimension zero. No assumptions on the transient space. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring OrderGraph.RationalCoordinate
open FreeCoordinateElimination FreeCoordinateElimination.MatrixRows
open OrderGraph.Normalization (Linear plus minus scale)
open IntegralRounding (sum)
variable {n : Nat}
abbrev Flat (n : Nat) := VecQ (n*n)
def pack (X : End n) : Flat n := flatten X.entry
def unpack (x : Flat n) : End n := End.ofRows (entries x)

theorem entries_pack (X : End n) : entries (pack X) = X.entry := entries_flatten _
theorem pack_unpack (x : Flat n) : pack (unpack x) = x := by
  have e : (unpack x).entry = entries x := funext fun i => funext (End.entry_ofRows _ i)
  rw [pack,e,flatten_entries]

theorem unpack_pack (X : End n) : unpack (pack X)=X := by
  rw [unpack,entries_pack,End.table]

theorem pack_inj {X Y : End n} (e : pack X=pack Y) : X=Y := by
  rw [←unpack_pack X,←unpack_pack Y,e]

theorem pack_sub (X Y : End n) : pack (X-Y)=minus (pack X) (pack Y) := by
  have h : (X-Y).entry = fun i j => X.entry i j - Y.entry i j := by
    funext i j
    change X.entry i j + (-1:Rat)*Y.entry i j = _
    grind
  unfold pack
  rw [h]; rfl

theorem pack_zero (n : Nat) : pack (0:End n)=OrderGraph.Normalization.zero := by
  have h : (0:End n).entry = fun _ _ => 0 := by
    funext i j
    change End.scalar 0 (End.basis i) j = 0
    rw [End.scalar_zero]; rfl
  rw [pack,h]; rfl

private theorem list_append_sum (l k : List Rat) : (l++k).sum=l.sum+k.sum := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [List.cons_append,List.sum_cons,ih]; grind

theorem sum_fins (f : Fin n→Rat) : sum n f=((List.finRange n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [IntegralRounding.sum,ih,List.finRange_succ_last,List.map_append,List.map_map,list_append_sum]
    rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Semiring.add_zero]
    rfl

theorem entry_comp (X Y : End n) (i j : Fin n) :
    (X*Y).entry i j = sum n (fun k => Y.entry i k*X.entry k j) := by
  conv => lhs; rw [←X.table]
  rw [sum_fins]; rfl

theorem pack_mul (X Y : End n) : pack (X*Y)=product (pack Y) (pack X) := by
  rw [product,entries_pack,entries_pack,pack,
    show (X*Y).entry=_ from funext fun i => funext (entry_comp X Y i)]

theorem pair_trace (X Y : End n) :
    (traceRow (pack Y)).act (pack X) = trace (Y*X) := by
  change sum n (fun i=>sum n (fun j=>entries (pack X) i j*entries (pack Y) j i)) = _
  rw [entries_pack,entries_pack,trace,←sum_fins]
  simp only [entry_comp]

theorem central_iff (T X : End n) :
    Centralizes T.entry (pack X) ↔ T*X=X*T := by
  unfold Centralizes
  rw [entries_pack]
  constructor
  · intro h
    apply End.eq_basis
    intro i j
    rw [entry_comp,entry_comp,h]
  · intro h i j
    rw [←entry_comp,←entry_comp,h]

theorem weighted_iff (T : End n) (X : Algebra T) :
    WeightedIdeal T.entry (pack X.val) ↔ invisible T X := by
  have h := (central_iff T X.val).mpr X.property
  unfold WeightedIdeal
  rw [and_iff_right h,show flatten T.entry=pack T from rfl,←pack_mul]
  constructor
  · intro p y
    have e := p (pack y.val) ((central_iff T y.val).mpr y.property)
    rw [pair_trace,cycle] at e
    exact e
  · intro p y hy
    let Y : Algebra T := ⟨unpack y,(central_iff T _).mp (by rwa [pack_unpack])⟩
    rw [←pack_unpack y,pair_trace,cycle]
    exact p Y

theorem integer_iff (X : End n) :
    Chart.IsIntegral (pack X) ↔ ∃ z, End.integralMap z=X := by
  constructor
  · intro h
    refine ⟨End.floorRows X,End.eq_basis ?_⟩
    intro i j
    have z : ∃ a : Int, (a:Rat)=entries (pack X) i j := h _
    rw [entries_pack] at z
    obtain ⟨a,ha⟩ := z
    rw [End.integral_entry,End.floorRows,Signed.ZMat.entry_ofRows,←ha,End.floor_cast]
  · rintro ⟨z,rfl⟩
    have e : (End.integralMap z).entry = fun i j => (z.entry i j:Rat) :=
      funext fun i => funext (End.integral_entry z i)
    rw [pack,e]
    intro i
    exact ⟨_,rfl⟩

def rawGenerators (T : End n) := (centralChart T.entry).latticeGenerators

theorem raw_exact (T X : End n) :
    ZSpan (rawGenerators T) (pack X) ↔ T*X=X*T ∧ ∃ z, End.integralMap z=X := by
  rw [rawGenerators,centralChart,Chart.integerKernel_iff _ (Chart.solve_good _),
    centralizes_iff,central_iff,integer_iff]

theorem raw_rational (T X : End n) :
    Span (rawGenerators T) (pack X) ↔ T*X=X*T := by
  rw [rawGenerators,centralChart,Chart.rationalKernel_iff _ (Chart.solve_good _),
    centralizes_iff,central_iff]

end SFTDimension.ClockTrace
