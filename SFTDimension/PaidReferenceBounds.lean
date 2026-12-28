import SFTDimension.PaidReference
import SFTDimension.PaidPortIdentity
import SFTDimension.CommonChartBounds

/-! Analytic transport through the paid grid: rank-free norm estimates,
exact source filtration, and padded identity preserving estimates. -/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {r b : K} {A : Counts d}

theorem logical_pad_old (h : d≤e) (i j : Fin d) :
    logicalPresentation (K:=K) (RankTiling.pad A e) (inc h i) (inc h j)=logicalPresentation A i j := by
  funext k
  have eq : inc h i=inc h j ↔ i=j := ⟨fun z=>RankTiling.inc_inj h z,congrArg _⟩
  unfold logicalPresentation sub add neg I identity
  have idEq : (if inc h i=inc h j then SeriesInverse.unit K else fun _=>0)=
      (if i=j then SeriesInverse.unit K else fun _=>0) := by
    by_cases q:i=j
    · rw [if_pos q,if_pos (eq.mpr q)]
    · rw [if_neg q,if_neg (fun z=>q (eq.mp z))]
  rw [idEq]
  cases k with
  | zero=>rfl
  | succ k=>
    change _ + -(if True then (RankTiling.pad A e (RankTiling.incEdge h ⟨j,i,k⟩):K) else 0)=_
    rw [RankTiling.pad_old]
    rfl

theorem logical_pad_fresh (_h : d≤e) (i j : Fin e) (q : d≤i.val∨d≤j.val) :
    logicalPresentation (K:=K) (RankTiling.pad A e) i j=I i j := by
  funext k
  have z : fullAdj (K:=K) (RankTiling.pad A e) j i k=0 := by
    cases k with
    | zero=>rfl
    | succ k=>
      change (if True then (RankTiling.pad A e ⟨j,i,k⟩:K) else 0)=0
      rw [if_pos trivial]
      have p : RankTiling.pad A e ⟨j,i,k⟩=0 := by
        unfold RankTiling.pad
        split
        · next h=>change j.val<d ∧ i.val<d at h; omega
        · rfl
      rw [p,Ring.intCast_zero]
  unfold logicalPresentation sub add neg
  change I i j k + -(fullAdj (K:=K) (RankTiling.pad A e) j i k)=_
  rw [z]; grind

private theorem padSum (h : d≤e) (f : Fin e→K) (g : Fin d→K)
    (eq : ∀j,f (inc h j)=g j) (zero : ∀j,d≤j.val→f j=0) : sum e f=sum d g := by
  have t : d+(e-d)=e := by omega
  have sum_eq {a b : Nat} (q : a=b) (f : Fin a→K) : sum a f=sum b (fun j=>f (Fin.cast q.symm j)) := by subst b; rfl
  have ce := sum_eq t.symm f
  rw [ce,SeriesBlockComparison.sum_blocks]
  have z (j : Fin d) : f (Fin.cast t (Fin.castAdd (e-d) j))=g j := eq j
  simp only [z]
  rw [sum_zero _ (fun j=>zero _ (by change d≤d+j.val; omega)),add_zero]

theorem padded_norm (h : d≤e) (b1 : 1≤b) (bound : NormBound r b (logicalPresentation (K:=K) A)) :
    NormBound r b (logicalPresentation (K:=K) (RankTiling.pad A e)) := by
  intro n i
  by_cases q : i.val<d
  · let i' : Fin d := ⟨i.val,q⟩
    have eq (j : Fin d) : mass r (logicalPresentation (K:=K) (RankTiling.pad A e) i (inc h j)) n=
        mass r (logicalPresentation (K:=K) A i' j) n := by
      change mass r (logicalPresentation (K:=K) (RankTiling.pad A e) (inc h i') (inc h j)) n=_
      rw [logical_pad_old h]
    have zero (j : Fin e) (new : d≤j.val) : mass r (logicalPresentation (K:=K) (RankTiling.pad A e) i j) n=0 := by
      rw [logical_pad_fresh h i j (.inr new)]
      have ne : i≠j := by intro z; rw [←z] at new; omega
      simp [I,identity,ne,SeriesDeterminant.mass_zero]
    rw [padSum h _ _ eq zero]
    exact bound n i'
  · have eq (j : Fin e) : mass r (logicalPresentation (K:=K) (RankTiling.pad A e) i j) n=
        if j=i then mass r (SeriesInverse.unit K) n else 0 := by
      rw [logical_pad_fresh h i j (.inl (by omega))]
      by_cases z : j=i
      · subst j; simp [I,identity]
      · simp [I,identity,z,Ne.symm z,SeriesDeterminant.mass_zero]
    simp only [eq,sum_pick]
    exact IsPreorder.le_trans _ _ _ (SeriesDeterminant.mass_unit _ _) b1

theorem padded_weight (h : d≤e) (b1 : 1≤b) (rp : 0≤r) (D : Fin d→Nat) (w : Fin e→Nat)
    (old : ∀j,w (inc h j)=D j)
    (bound : RightWeightBound r b (fun j=>r^D j) (logicalPresentation (K:=K) A)) :
    RightWeightBound r b (fun j=>r^w j) (logicalPresentation (K:=K) (RankTiling.pad A e)) := by
  intro n j
  by_cases q : j.val<d
  · let j' : Fin d := ⟨j.val,q⟩
    have eq (i : Fin d) : r^w (inc h i)*mass r (logicalPresentation (K:=K) (RankTiling.pad A e) (inc h i) j) n=
        r^D i*mass r (logicalPresentation (K:=K) A i j') n := by
      change r^w (inc h i)*mass r (logicalPresentation (K:=K) (RankTiling.pad A e) (inc h i) (inc h j')) n=_
      rw [old,logical_pad_old h]
    have zero (i : Fin e) (new : d≤i.val) : r^w i*mass r (logicalPresentation (K:=K) (RankTiling.pad A e) i j) n=0 := by
      rw [logical_pad_fresh h i j (.inl new)]
      have ne : i≠j := by intro z; rw [z] at new; omega
      simp [I,identity,ne,SeriesDeterminant.mass_zero,mul_zero]
    change sum e (fun i=>r^w i*mass r (logicalPresentation (K:=K) (RankTiling.pad A e) i j) n)≤_
    rw [padSum h _ _ eq zero]
    change _≤b*r^w (inc h j')
    rw [old]; exact bound n j'
  · have eq (i : Fin e) : r^w i*mass r (logicalPresentation (K:=K) (RankTiling.pad A e) i j) n=
        if i=j then r^w j*mass r (SeriesInverse.unit K) n else 0 := by
      rw [logical_pad_fresh h i j (.inr (by omega))]
      by_cases z : i=j
      · subst i; simp [I,identity]
      · simp [I,identity,z,SeriesDeterminant.mass_zero,mul_zero]
    simp only [eq,sum_pick]
    have t := OrderedRing.mul_le_mul_of_nonneg_left (SeriesDeterminant.mass_unit r n) (power_nonneg rp (w j))
    rw [mul_one] at t
    have u := OrderedRing.mul_le_mul_of_nonneg_right b1 (power_nonneg rp (w j))
    rw [one_mul] at u
    exact IsPreorder.le_trans _ _ _ t u

theorem padded_WA (h : d≤e) (D : Fin d→Nat) (w : Fin e→Nat)
    (old : ∀j,w (inc h j)=D j) (bound : WA D (logicalPresentation (K:=K) A)) :
    WA w (logicalPresentation (K:=K) (RankTiling.pad A e)) := by
  intro i j k small
  by_cases q : d≤i.val∨d≤j.val
  · rw [logical_pad_fresh h i j q]
    exact WA.ident w i j k small
  · let i' : Fin d := ⟨i.val,by omega⟩
    let j' : Fin d := ⟨j.val,by omega⟩
    change logicalPresentation (K:=K) (RankTiling.pad A e) (inc h i') (inc h j') k=0
    rw [logical_pad_old h]
    change k+w (inc h i')<w (inc h j') at small
    rw [old,old] at small
    exact bound i' j' k small

#print axioms padded_norm
#print axioms padded_weight
#print axioms padded_WA
end SFTDimension.MarkedBorder

namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra HubChart
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d m : Nat} (o : Fin d) (E : Nat) (D : Fin d→Nat)

def AX : M K (rank d m) := castMatrix (Xblock o E D)
def AY : M K (rank d m) := castMatrix (Yblock o E)

theorem AX_entry (i j : Fin (rank d m)) : AX (K:=K) o E D i j=
    if i=srcHub o ∧ d≤j.val then (fun k=>if k=E+1+weights o D j then 1 else 0) else fun _=>0 := by
  funext k
  change ((Xblock o E D i j k : Int):K)=_
  unfold Xblock weights
  by_cases q:i=srcHub o ∧ d≤j.val
  · rw [if_pos q,if_pos q]
    by_cases z:k=E+1+D (copyOf o j) <;> simp [z,Ring.intCast_zero,Ring.intCast_one]
  · rw [if_neg q,if_neg q,Ring.intCast_zero]

theorem AY_entry (i j : Fin (rank d m)) : AY (K:=K) o E i j=
    if j=srcHub o ∧ d≤i.val then (fun k=>if k=E+1 then 1 else 0) else fun _=>0 := by
  funext k
  change ((Yblock o E i j k : Int):K)=_
  unfold Yblock
  by_cases q:j=srcHub o ∧ d≤i.val
  · rw [if_pos q,if_pos q]
    by_cases z:k=E+1 <;> simp [z,Ring.intCast_zero,Ring.intCast_one]
  · rw [if_neg q,if_neg q,Ring.intCast_zero]

theorem weights_hub : weights (m:=m) o D (srcHub o)=D o := congrArg D (old_copy o o)

theorem AX_WA : WA (weights (m:=m) o D) (AX (K:=K) o E D) := by
  intro i j k small
  rw [AX_entry]
  split
  · change (if k=E+1+weights o D j then (1:K) else 0)=0
    rw [if_neg (by omega)]
  · rfl

theorem AY_WA (hz : D o=0) : WA (weights (m:=m) o D) (AY (K:=K) o E) := by
  intro i j k small
  rw [AY_entry]
  split
  · next q=>rw [q.1,weights_hub,hz] at small; omega
  · rfl

variable {r S : K} (rp : 0≤r) (r1 : r≤1)
include rp r1

theorem AX_mass (n : Nat) (i j : Fin (rank d m)) :
    mass r (AX (K:=K) o E D i j) n≤r^weights o D j := by
  rw [AX_entry]
  split
  · refine IsPreorder.le_trans _ _ _ (mass_one_monomial rp _ _) ?_
    rw [pow_add]
    have z := OrderedRing.mul_le_mul_of_nonneg_right (power_le_one rp r1 (E+1)) (power_nonneg rp (weights o D j))
    rwa [one_mul] at z
  · rw [SeriesDeterminant.mass_zero]; exact power_nonneg rp _

theorem AY_mass (n : Nat) (i j : Fin (rank d m)) : mass r (AY (K:=K) o E i j) n≤1 := by
  rw [AY_entry]; split
  · exact IsPreorder.le_trans _ _ _ (mass_one_monomial rp _ _) (power_le_one rp r1 _)
  · rw [SeriesDeterminant.mass_zero]; exact OrderedRing.zero_le_one

theorem AX_norm (sw : sum (rank d m) (fun j=>r^weights o D j)≤S) : NormBound r S (AX (K:=K) (m:=m) o E D) := by
  intro n i
  exact IsPreorder.le_trans _ _ _ (sum_mono (AX_mass o E D rp r1 n i)) sw

theorem AY_norm : NormBound r 1 (AY (K:=K) (m:=m) o E) := by
  intro n i
  have t (j : Fin (rank d m)) : mass r (AY (K:=K) o E i j) n≤if j=srcHub o then (1:K) else 0 := by
    by_cases q:j=srcHub o
    · rw [if_pos q]; exact AY_mass o E rp r1 _ _ _
    · rw [AY_entry,if_neg (fun h=>q h.1),SeriesDeterminant.mass_zero,if_neg q]; exact IsPreorder.le_refl _
  exact IsPreorder.le_trans _ _ _ (sum_mono t) (by rw [sum_pick]; exact IsPreorder.le_refl _)

theorem AX_weight (hz : D o=0) : RightWeightBound r 1 (fun j=>r^weights (m:=m) o D j) (AX (K:=K) o E D) := by
  intro n j
  change sum (rank d m) (fun i=>r^weights o D i*mass r (AX (K:=K) o E D i j) n)≤1*r^weights o D j
  have t (i : Fin (rank d m)) : r^weights o D i*mass r (AX (K:=K) o E D i j) n≤
      if i=srcHub o then r^weights o D j else 0 := by
    by_cases q:i=srcHub o
    · subst i; rw [if_pos rfl,weights_hub,hz,pow_zero,one_mul]; exact AX_mass o E D rp r1 _ _ _
    · rw [AX_entry,if_neg (fun h=>q h.1),SeriesDeterminant.mass_zero,mul_zero,if_neg q]; exact IsPreorder.le_refl _
  apply IsPreorder.le_trans _ _ _ (sum_mono t)
  rw [sum_pick,one_mul]; exact IsPreorder.le_refl _

theorem AY_weight (hz : D o=0) (Sp : 0≤S) (sw : sum (rank d m) (fun j=>r^weights o D j)≤S) :
    RightWeightBound r S (fun j=>r^weights (m:=m) o D j) (AY (K:=K) o E) := by
  intro n j
  change sum (rank d m) (fun i=>r^weights o D i*mass r (AY (K:=K) o E i j) n)≤S*r^weights o D j
  by_cases q:j=srcHub o
  · subst j; rw [weights_hub,hz,pow_zero,mul_one]
    apply IsPreorder.le_trans _ _ _ (sum_mono (g:=fun i=>r^weights o D i) (fun i=>?_)) sw
    have t := OrderedRing.mul_le_mul_of_nonneg_left (AY_mass o E rp r1 n i (srcHub o)) (power_nonneg rp (weights o D i))
    rwa [mul_one] at t
  · have t (i : Fin (rank d m)) : mass r (AY (K:=K) o E i j) n=0 := by rw [AY_entry,if_neg (fun h=>q h.1),SeriesDeterminant.mass_zero]
    simp only [t,mul_zero,sum_zero _ (fun _=>rfl)]
    exact OrderedRing.mul_nonneg Sp (power_nonneg rp _)

#print axioms AX_norm
#print axioms AX_weight
#print axioms AY_norm
#print axioms AY_weight
#print axioms AX_WA
#print axioms AY_WA
end SFTDimension.PrepaidPorts.Board

namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra HubChart
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

private theorem cast_logical {d : Nat} (B : Counts d) :
    castMatrix (K:=K) (logicalPresentation (K:=Int) B)=logicalPresentation (K:=K) B := by
  unfold logicalPresentation
  rw [cast_sub,cast_I]
  have t : castMatrix (K:=K) (fun i j=>fullAdj (K:=Int) B j i)=fun i j=>fullAdj (K:=K) B j i := by
    funext i j k
    cases k with
    | zero=>exact Ring.intCast_zero
    | succ k=>rfl
  rw [t]

variable {c E m N : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
namespace Prepared
variable (P : Prepared X v D E m N)

theorem cast_sandwich : logicalPresentation (K:=K) P.table =
    (I -ₘ AX (X.hub v) E D) ⊙ logicalPresentation (RankTiling.pad P.old (rank X.rank m)) ⊙ (I -ₘ AY (X.hub v) E) := by
  have t := congrArg (castMatrix (K:=K)) P.table_sandwich
  rw [cast_logical,cast_comp,cast_comp,cast_sub,cast_sub,cast_I] at t
  unfold oldPresentation at t
  rw [cast_logical] at t
  exact t

/-- The actual new-board presentation has rank-independent norm and
filtration bounds. Its old weights are copied and all newly attached
coordinate weights are exactly those used in the paid-port formula. -/
theorem actual_bounds {r b c0 S : K} (rp : 0≤r) (r1 : r≤1) (b1 : 1≤b) (c1 : 1≤c0) (Sp : 0≤S)
    (sw : sum (rank X.rank m) (fun j=>r^weights (X.hub v) D j)≤S)
    (norm : NormBound r b (logicalPresentation (K:=K) P.old))
    (wt : RightWeightBound r c0 (fun j=>r^D j) (logicalPresentation (K:=K) P.old))
    (wa : WA D (logicalPresentation (K:=K) P.old)) :
    NormBound r (((1+S)*b)*(1+1)) (logicalPresentation (K:=K) P.table) ∧
    RightWeightBound r (((1+1)*c0)*(1+S)) (fun j=>r^weights (X.hub v) D j) (logicalPresentation (K:=K) P.table) ∧
    WA (weights (m:=m) (X.hub v) D) (logicalPresentation (K:=K) P.table) := by
  let o:=X.hub v
  let w := weights (m:=m) o D
  have hz : D o=0 := P.oldJet.ordinary _ v.isLt
  have old : ∀j : Fin X.rank,w (inc (old_le X.rank m) j)=D j := fun j=>congrArg D (old_copy o j)
  have p := padded_norm (old_le X.rank m) b1 norm
  have q := padded_weight (old_le X.rank m) c1 rp D w old wt
  have f := padded_WA (old_le X.rank m) D w old wa
  have wp (j : Fin (rank X.rank m)) : 0≤r^w j := power_nonneg rp _
  have px := norm_sub rp (norm_I r) (AX_norm o E D rp r1 sw)
  have py := norm_sub rp (norm_I r) (AY_norm (K:=K) (m:=m) o E rp r1)
  have qx := (RightWeightBound.ident w rp).add rp wp (AX_weight (m:=m) o E D rp r1 hz).neg
  have qy := (RightWeightBound.ident w rp).add rp wp (AY_weight o E D rp r1 hz Sp sw).neg
  have p1 : 0≤1+S := by grind
  have p2 : 0≤b := by have t := OrderedRing.zero_le_one (R:=K); grind
  have t2 : 0≤(1+1:K) := by have t := OrderedRing.zero_le_one (R:=K); grind
  rw [P.cast_sandwich]
  exact ⟨norm_mul rp t2 (norm_mul rp p2 px p) py,
    RightWeightBound.comp rp (OrderedRing.mul_nonneg t2 (show 0≤c0 by have t := OrderedRing.zero_le_one (R:=K); grind)) wp
      (RightWeightBound.comp rp t2 wp qx q) qy,
    ((WA.ident w).add (AX_WA (m:=m) (K:=K) o E D).neg).comp f |>.comp ((WA.ident w).add (AY_WA (m:=m) (K:=K) o E D hz).neg)⟩

#print axioms cast_sandwich
#print axioms actual_bounds
end Prepared
end SFTDimension.PrepaidPorts.Board

namespace SFTDimension.HubChart.SharedPreparation.Flexible
open Rectangle Rectangle.Positive SFTDimension.Supply
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra MarkedBorder
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {n : Nat} (o : Fin n) (k : Nat)

def liftedWeight (D : Fin n→Nat) : Fin (rank (n:=n) k)→Nat := Canonical.liftTag n k D

theorem weight_sum_eq (D : Fin n→Nat) (r : K) :
    weightSum r (liftedWeight k D)=sum n (fun j=>r^D j)+((4+k:Nat):K) := by
  have t : n+(4+k)=rank (n:=n) k := by unfold rank Canonical.rank; omega
  unfold weightSum
  have sum_eq {a b : Nat} (q : a=b) (f : Fin a→K) : sum a f=sum b (fun j=>f (Fin.cast q.symm j)) := by subst b; rfl
  rw [sum_eq t.symm,SeriesBlockComparison.sum_blocks]
  have old (j : Fin n) : liftedWeight k D (Fin.cast t (Fin.castAdd (4+k) j))=D j := by simp [liftedWeight,Canonical.liftTag,j.isLt]
  have fresh (j : Fin (4+k)) : liftedWeight k D (Fin.cast t (Fin.natAdd n j))=0 := by
    unfold liftedWeight Canonical.liftTag
    rw [dif_neg (by change ¬n+j.val<n; omega)]
  simp only [old,fresh,pow_zero]
  have z (d : Nat) : sum d (fun _=>(1:K))=(d:K) := by
    induction d with
    | zero=>simp [IntegralRounding.sum,Semiring.natCast_zero]
    | succ d ih=>rw [IntegralRounding.sum,ih,Semiring.natCast_succ]
  rw [z]

private theorem sc_logical {d : Nat} (A : Counts d) :
    sc (K:=K) (sub I (adjacency A))=logicalPresentation (K:=K) A := by
  rw [sc_sub,sc_I]
  have e : sc (K:=K) (adjacency A)=fun i j=>fullAdj A j i := by
    funext i j l
    cases l with
    | zero=>exact Ring.intCast_zero
    | succ l=>rfl
  rw [e]
  rfl

/-- The actual compiler frame on the paid board plus the fixed common
supplier chart. The raw logical norms and WA apply to a real count
table. The old hub/marks may occupy arbitrary positions, and all
supplier-chart added coordinates have zero weight. -/
theorem scaledFrame (M : Fin 4→Fin n) (inj : Function.Injective M) (ne : ∀j,M j≠o)
    (F : Family) (link ds ts hs : Nat) (entrance seed D : Fin n→Nat) (A : Counts n)
    (hub : D o=0) (marks : ∀j,D (M j)=0)
    {r b c S : K} (rp : 0≤r) (r1 : r≤1) (bp : 0≤b) (c1 : 1≤c) (Sp : 0≤S)
    (sw : sum n (fun j=>r^D j)+((4+k:Nat):K)≤S)
    (menu : ∀q,mass r (supplierSeries (K:=K) (plan o k M inj ne F link ds ts hs entrance seed)) q≤b)
    (budget : (plan o k M inj ne F link ds ts hs entrance seed).Budget (RankTiling.pad A (rank (n:=n) k)))
    (fn : NormBound r c (logicalPresentation (K:=K) A))
    (fw : RightWeightBound r c (fun j=>r^D j) (logicalPresentation (K:=K) A))
    (wa : WA D (logicalPresentation (K:=K) A)) :
    let P := plan o k M inj ne F link ds ts hs entrance seed
    let H := P.chart budget
    let z := b+1+((k+2:Nat):K)
    let C := ((1+z)*(1+z))*((1+z)*(1+z))
    let B:=1+C+(1+C)*S
    H.ScaledFrame (liftedWeight k D) r B (B*c*B) (sub I (adjacency (RankTiling.pad A (rank (n:=n) k)))) := by
  intro P H z C B
  let w := liftedWeight k D
  have le : n≤rank (n:=n) k := by unfold rank Canonical.rank; omega
  have old : ∀ j : Fin n,w (inc le j)=D j := by intro j; simp [w,liftedWeight,Canonical.liftTag,inc,j.isLt]
  have p := padded_norm le c1 fn
  have q := padded_weight le c1 rp D w old fw
  have f := padded_WA le D w old wa
  have hw : w H.hub=0 := by
    change w (inc le o)=0
    rw [old,hub]
  have nw : ∀ i,P.L.old i=false→w i=0 := by
    intro i g
    change decide (i.val<n)=false at g
    have g' : ¬i.val<n := by simpa using g
    simp [w,liftedWeight,Canonical.liftTag,g']
  have mw : ∀j,w (H.marked j)=0 := by
    intro j; change w (inc le (M j))=0
    rw [old,marks]
  have scf := sc_logical (K:=K) (RankTiling.pad A (rank (n:=n) k))
  have sf : SourceFiltered w (sub I (adjacency (RankTiling.pad A (rank (n:=n) k)))) := by
    intro i j l small
    have q := f i j l small
    rw [←scf] at q
    change ((sub I (adjacency (RankTiling.pad A (rank (n:=n) k))) j i l : Int):K)=0 at q
    apply Int.le_antisymm
    · apply OrderedRing.le_of_intCast_le_intCast (R:=K)
      rw [q,Ring.intCast_zero]; exact IsPreorder.le_refl _
    · apply OrderedRing.le_of_intCast_le_intCast (R:=K)
      rw [q,Ring.intCast_zero]; exact IsPreorder.le_refl _
  rw [←scf] at p q
  have sw' : weightSum r w≤S := by unfold w; rw [weight_sum_eq]; exact sw
  have zp : 0≤1+z := by
    dsimp [z]
    have t : (0:K)≤((k+2:Nat):K) := OrderedRing.natCast_nonneg
    have e : (0:K)≤1 := OrderedRing.zero_le_one
    grind
  have p2 := OrderedRing.mul_nonneg zp zp
  have Cp : 0≤C := OrderedRing.mul_nonneg p2 p2
  have cp : 0≤c := IsPreorder.le_trans _ _ _ OrderedRing.zero_le_one c1
  obtain ⟨pl,pli,pr,pri⟩ := ordinaryChart_bounds rp r1 o k M inj ne F link ds ts hs entrance seed _ b bp menu budget
  exact H.scaledFrame_of_ordinary rp Cp cp Sp sw' hw nw mw sf pl pli pr pri p q

#print axioms weight_sum_eq
#print axioms scaledFrame
end SFTDimension.HubChart.SharedPreparation.Flexible

namespace SFTDimension.HubChart.SharedPreparation.Plan
open Rectangle Rectangle.Positive Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub
local infixl:65 " +ₘ " => AnalyticMatrix.add
variable {d : Nat} (P : Plan d) {A : Counts d}

/-- The compiler frame of the actual logical presentation is literally
its prepared physical chart matrix. The endpoint equation is in the
original time unit, not in a subaction or an abstract quotient. -/
theorem actual_frame (h : P.Budget A) :
    (P.chart h).frame (I -ₘ adjacency A) = I -ₘ adjacency (P.layout.table (P.assign A)) := by
  have co : P.L.coarse (adjacency (P.assign A))=adjacency A := by
    rw [coarse_adjacency P.L (P.assign_good h)]
    exact congrArg adjacency (P.coarse_eq h)
  rw [←co,(P.chart h).frame_start]
  unfold ProtectedHub.physical ProtectedHub.KL ProtectedHub.TR
  unfold leftChart
  rw [mul_assocM,coarse_adjacency P.L (P.assign_good h),mul_assocM]
  have split := physical_split P.L (P.assign_good h) (fun i j n g=>P.assign_newTarget h i j n g)
  rw [←mul_assocM (I -ₘ P.L.C),split]
  exact group_presentation _ _

#print axioms actual_frame
end SFTDimension.HubChart.SharedPreparation.Plan
