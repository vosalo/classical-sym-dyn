import SFTDimension.PaidReferenceBounds
import SFTDimension.PaidConjugateWalk
import SFTDimension.SeedScaledReferenceInverse

/-! The two concrete paid-board factors are polynomial analytic units.
They have the common source filtration, uniform mass bounds, and
any old ordinary nonhub coordinate is an untouched spare. -/
namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra HubChart AnalyticSpare AnalyticSpareBounds
open AnalyticJointError
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub
local infixl:65 " +ₘ " => AnalyticMatrix.add
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

private theorem square_pair {d : Nat} {A : M K d}
    (sq : A⊙A=fun _ _ _=>0) :
    (I -ₘ A)⊙(I +ₘ A)=I ∧ (I +ₘ A)⊙(I -ₘ A)=I := by
  constructor
  · rw [mul_sub_left,mul_add_right,mul_add_right,left_id,left_id,right_id,sq]
    funext i j k; unfold sub add neg; grind
  · rw [mul_add_left,mul_sub_right,mul_sub_right,left_id,left_id,right_id,sq]
    funext i j k; unfold sub add neg; grind

private theorem poly_pair {d : Nat} {A : M K d}
    (p : Polynomial A) : Polynomial (I -ₘ A) ∧ Polynomial (I +ₘ A) := by
  obtain ⟨L,hL⟩:=p
  obtain ⟨M,hM⟩:=I_poly (K:=K) (d:=d)
  constructor <;> refine ⟨max L M,fun i j k hk=>?_⟩ <;>
    simp only [sub,add,neg] <;> rw [hL _ _ _ (by omega),hM _ _ _ (by omega)] <;> grind

private theorem integral_pair {d : Nat} {A : M K d}
    (p : AllIntegral A) : AllIntegral (I -ₘ A) ∧ AllIntegral (I +ₘ A) := by
  refine ⟨integral_subM I_integral p,?_⟩
  intro i j k
  obtain ⟨z,hz⟩ := I_integral (K:=K) (d:=d) i j k
  obtain ⟨w,hw⟩ := p i j k
  refine ⟨z+w,?_⟩
  unfold add; rw [hz,hw,Ring.intCast_add]

variable {d m : Nat} (o : Fin d) (E : Nat) (D : Fin d→Nat)
variable {r : {x : K // 0≤x}}

theorem AX_square : AX (K:=K) (m:=m) o E D ⊙ AX o E D=fun _ _ _=>0 := by
  have t := congrArg (castMatrix (K:=K)) (Xsquare (m:=m) o E D)
  rw [cast_comp] at t
  exact t.trans (by funext i j k; exact Ring.intCast_zero)

theorem AY_square : AY (K:=K) (m:=m) o E ⊙ AY o E=fun _ _ _=>0 := by
  have t := congrArg (castMatrix (K:=K)) (Ysquare (m:=m) o E)
  rw [cast_comp] at t
  exact t.trans (by funext i j k; exact Ring.intCast_zero)

theorem AX_poly (h : Nat) (bd : ∀j,D j≤h) : Polynomial (AX (K:=K) (m:=m) o E D) := by
  refine ⟨E+2+h,fun i j k hk=>?_⟩
  rw [AX_entry]
  split
  · change (if k=E+1+weights o D j then (1:K) else 0)=0
    have q:=bd (copyOf o j)
    change weights o D j≤h at q
    rw [if_neg (by omega)]
  · rfl

theorem AY_poly : Polynomial (AY (K:=K) (m:=m) o E) := by
  refine ⟨E+2,fun i j k hk=>?_⟩
  rw [AY_entry]; split
  · change (if k=E+1 then (1:K) else 0)=0
    rw [if_neg (by omega)]
  · rfl

theorem AX_integral : AllIntegral (AX (K:=K) (m:=m) o E D) := fun i j k=>⟨Xblock o E D i j k,rfl⟩
theorem AY_integral : AllIntegral (AY (K:=K) (m:=m) o E) := fun i j k=>⟨Yblock o E i j k,rfl⟩

def leftChart (r : {x : K // 0≤x}) {S : K} (r1 : r.val≤1) (Sp : 0≤S)
    (sw : sum (rank d m) (fun j=>r.val^weights o D j)≤S) :
    AnalyticMatrix.Unit K (rank d m) r where
  f := I -ₘ AX o E D
  g := I +ₘ AX o E D
  left := (square_pair (AX_square o E D)).2
  right := (square_pair (AX_square o E D)).1
  bounded := ⟨1+S, by have := OrderedRing.zero_le_one (R:=K); grind,
    norm_sub r.property (norm_I _) (AX_norm o E D r.property r1 sw),
    norm_add r.property (norm_I _) (AX_norm o E D r.property r1 sw)⟩

def rightChart (r : {x : K // 0≤x}) (r1 : r.val≤1) :
    AnalyticMatrix.Unit K (rank d m) r where
  f := I +ₘ AY o E
  g := I -ₘ AY o E
  left := (square_pair (AY_square (m:=m) o E)).1
  right := (square_pair (AY_square (m:=m) o E)).2
  bounded := ⟨1+1, by have := OrderedRing.zero_le_one (R:=K); grind,
    norm_add r.property (norm_I _) (AY_norm o E r.property r1),
    norm_sub r.property (norm_I _) (AY_norm o E r.property r1)⟩

variable {S : K} (r1 : r.val≤1) (Sp : 0≤S)
variable (sw : sum (rank d m) (fun j=>r.val^weights o D j)≤S)
local notation "P" => leftChart o E D r r1 Sp sw
local notation "Q" => rightChart (m:=m) o E r r1
local notation "w" => weights (m:=m) o D
local notation "B" => (1+1+S:K)

theorem leftChart_poly (h : Nat) (bd : ∀j,D j≤h) : PolyUnit P := by
  exact ⟨(poly_pair (AX_poly o E D h bd)).1,(poly_pair (AX_poly o E D h bd)).2,
    (integral_pair (AX_integral o E D)).1,(integral_pair (AX_integral o E D)).2⟩

theorem rightChart_poly : PolyUnit Q :=
  ⟨(poly_pair (AY_poly o E)).2,(poly_pair (AY_poly o E)).1,
    (integral_pair (AY_integral o E)).2,(integral_pair (AY_integral o E)).1⟩

theorem leftChart_WA : WA w (P).f ∧ WA w (P).g :=
  ⟨(WA.ident w).add (AX_WA o E D).neg,(WA.ident w).add (AX_WA o E D)⟩

theorem rightChart_WA (hz : D o=0) : WA w (Q).f ∧ WA w (Q).g :=
  ⟨(WA.ident w).add (AY_WA o E D hz),(WA.ident w).add (AY_WA o E D hz).neg⟩

theorem leftChart_norm : NormBound r.val B (P).f ∧ NormBound r.val B (P).g := by
  have one := OrderedRing.zero_le_one (R:=K)
  exact ⟨norm_mono (norm_sub r.property (norm_I _) (AX_norm o E D r.property r1 sw)) (by grind),
    norm_mono (norm_add r.property (norm_I _) (AX_norm o E D r.property r1 sw)) (by grind)⟩

include Sp in
theorem rightChart_norm : NormBound r.val B (Q).f ∧ NormBound r.val B (Q).g := by
  exact ⟨norm_mono (norm_add r.property (norm_I _) (AY_norm o E r.property r1)) (by grind),
    norm_mono (norm_sub r.property (norm_I _) (AY_norm o E r.property r1)) (by grind)⟩

theorem leftChart_weight (hz : D o=0) : RightWeightBound r.val B (fun j=>r.val^w j) (P).f ∧
    RightWeightBound r.val B (fun j=>r.val^w j) (P).g := by
  have wp (j : Fin (rank d m)) := power_nonneg r.property (w j)
  have f := (RightWeightBound.ident w r.property).add r.property wp (AX_weight o E D r.property r1 hz).neg
  have g := (RightWeightBound.ident w r.property).add r.property wp (AX_weight o E D r.property r1 hz)
  exact ⟨f.mono_generic wp (by grind),g.mono_generic wp (by grind)⟩

include Sp sw in
theorem rightChart_weight (hz : D o=0) : RightWeightBound r.val B (fun j=>r.val^w j) (Q).f ∧
    RightWeightBound r.val B (fun j=>r.val^w j) (Q).g := by
  have one := OrderedRing.zero_le_one (R:=K)
  have wp (j : Fin (rank d m)) := power_nonneg r.property (w j)
  have f := (RightWeightBound.ident w r.property).add r.property wp (AY_weight o E D r.property r1 hz Sp sw)
  have g := (RightWeightBound.ident w r.property).add r.property wp (AY_weight o E D r.property r1 hz Sp sw).neg
  exact ⟨f.mono_generic wp (by grind),g.mono_generic wp (by grind)⟩

theorem old_fix_left (s : Fin (rank d m)) (old : s.val<d) (ne : s≠srcHub o) : FixSlot P s := by
  have u (i : Fin (rank d m)) : AX (K:=K) o E D i s=fun _=>0 := by
    rw [AX_entry,if_neg (fun q=>by have := q.2; omega)]
  have v (i : Fin (rank d m)) : AX (K:=K) o E D s i=fun _=>0 := by
    rw [AX_entry,if_neg (fun q=>ne q.1)]
  intro i
  constructor
  · funext k; change I i s k + -(AX o E D i s k)=_
    rw [u]; grind
  constructor
  · funext k; change I s i k + -(AX o E D s i k)=_
    rw [v]; grind
  constructor
  · funext k; change I i s k+AX o E D i s k=_
    rw [u]; grind
  · funext k; change I s i k+AX o E D s i k=_
    rw [v]; grind

theorem old_fix_right (s : Fin (rank d m)) (old : s.val<d) (ne : s≠srcHub o) : FixSlot Q s := by
  have u (i : Fin (rank d m)) : AY (K:=K) o E i s=fun _=>0 := by
    rw [AY_entry,if_neg (fun q=>ne q.1)]
  have v (i : Fin (rank d m)) : AY (K:=K) o E s i=fun _=>0 := by
    rw [AY_entry,if_neg (fun q=>by have := q.2; omega)]
  intro i
  constructor
  · funext k; change I i s k+AY o E i s k=_
    rw [u]; grind
  constructor
  · funext k; change I s i k+AY o E s i k=_
    rw [v]; grind
  constructor
  · funext k; change I i s k + -(AY o E i s k)=_
    rw [u]; grind
  · funext k; change I s i k + -(AY o E s i k)=_
    rw [v]; grind

theorem untouched_spare {c : Nat} (hc : 4≤c) (cd : c≤d)
    (ordinary : ∀j : Fin d,j.val<c→D j=0)
    (i j : Fin (rank d m)) :
    ∃ s, w s=0 ∧ FixSlot P s ∧ FixSlot Q s ∧ i≠s ∧ s≠j := by
  have low : 4≤rank d m := Nat.le_trans hc (Nat.le_trans cd (old_le d m))
  have sp : ∃ k : Nat,k<4∧k≠o.val∧k≠i.val∧k≠j.val := by
    apply Classical.byContradiction
    intro no
    have f (k : Nat) (hk:k<4) : k=o.val∨k=i.val∨k=j.val := by
      by_cases a : k=o.val
      · exact .inl a
      by_cases b : k=i.val
      · exact .inr (.inl b)
      by_cases d : k=j.val
      · exact .inr (.inr d)
      exact False.elim (no ⟨k,hk,a,b,d⟩)
    have v0:=f 0 (by omega);have v1:=f 1 (by omega)
    have v2:=f 2 (by omega);have v3:=f 3 (by omega)
    omega
  obtain ⟨k,k4,ko,ki,kj⟩ := sp
  let s : Fin (rank d m) := ⟨k,by omega⟩
  have so : s≠srcHub o := fun z=>ko (congrArg Fin.val z)
  have sd : s.val<d := by dsimp [s]; omega
  have sk : s.val<c := by dsimp [s]; omega
  have sz : w s=0 := by
    change D (copyOf o s)=0
    apply ordinary
    change s.val%d<c
    rwa [Nat.mod_eq_of_lt sd]
  exact ⟨s,sz,old_fix_left o E D r1 Sp sw s sd so,old_fix_right o E r1 s sd so,
    fun z=>ki (congrArg Fin.val z).symm,fun z=>kj (congrArg Fin.val z)⟩

#print axioms untouched_spare

section Actual
variable {c E m N : Nat} {X : State c} {v : Fin c} {W : Fin X.rank→Nat}
variable (p : Prepared X v W E m N)
variable (r : {x : K // 0≤x}) (r1 : r.val≤1) {S : K} (Sp : 0≤S)
variable (sw : sum (rank X.rank m) (fun j=>r.val^weights (X.hub v) W j)≤S)

theorem Prepared.chart_transport :
    logicalPresentation (K:=K) p.table =
      presentation (logicalPresentation (RankTiling.pad p.old (rank X.rank m)))
        (leftChart (X.hub v) E W r r1 Sp sw) (rightChart (m:=m) (X.hub v) E r r1) := by
  rw [p.cast_sandwich]
  unfold presentation
  change _ = (I -ₘ AX (X.hub v) E W) ⊙ (logicalPresentation (RankTiling.pad p.old (rank X.rank m)) ⊙ (I -ₘ AY (X.hub v) E))
  rw [mul_assocM]

#print axioms Prepared.chart_transport
end Actual
end SFTDimension.PrepaidPorts.Board
