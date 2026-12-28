import SFTDimension.SeedScaledReferenceInverse

/-! Absolute scalar mass of the row-replaced determinant comes from
summable deletion mass, not from an assumed finite-size reference. -/
namespace SFTDimension.CoreExtract
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeColumnBounds
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {c h n E t : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}

/-- Each named principal loop costs precisely at most r^D in its own
column, rather than a constant per extracted vertex. -/
theorem Mark.principal_col_duration (g : Mark X v D h n E t) (hn : h≤n) (r : K)
    (rp : 0≤r) (j : Fin X.rank) (N : Nat) :
    colMass r N (fun i k=>principalAdj (K:=K) X v D k i) j≤r^D j := by
  have off (i : Fin X.rank) (ne : i≠j) : principalAdj (K:=K) X v D j i=fun _=>0 := by
    funext l; cases l with
    | zero=>rfl
    | succ l=>unfold principalAdj selectedAdj PrincipalNonhub PrincipalEdge; simp [Ne.symm ne]
  unfold colMass
  have eq : (fun i=>mass r (principalAdj (K:=K) X v D j i) N)=
      (fun i=>if i=j then mass r (principalAdj (K:=K) X v D j j) N else 0) := by
    funext i; by_cases q:i=j
    · subst i; rw [if_pos rfl]
    · rw [off i q,if_neg q,SeriesDeterminant.mass_zero]
  rw [eq,sum_pick]
  by_cases old : j.val<c
  · have z : principalAdj (K:=K) X v D j j=fun _=>0 := by
      funext l; cases l with
      | zero=>rfl
      | succ l=>unfold principalAdj selectedAdj PrincipalNonhub PrincipalEdge; simp [show ¬c≤j.val by omega]
    rw [z,SeriesDeterminant.mass_zero]
    exact power_nonneg rp _
  · have md := g.marked j (Nat.le_of_not_gt old)
    have hub : j≠X.hub v := fun q=>old (q ▸ v.isLt)
    have z : principalAdj (K:=K) X v D j j=(fun k=>if k=D j then (1:K) else 0) := by
      funext k; cases k with
      | zero=>simp [show (0:Nat)≠D j by omega]; rfl
      | succ k=>
        unfold principalAdj selectedAdj PrincipalNonhub PrincipalEdge Nonhub
        by_cases q : k+1=D j
        · have e := g.loops ⟨j,j,k⟩ (Nat.le_of_not_gt old) rfl (by dsimp only; omega)
          rw [if_pos q] at e
          simp [hub,old,q,e,Ring.intCast_one]
        · simp [q]
    rw [z]
    exact mass_one_monomial rp _ _

/-- The total entry mass of the padded deletion is bounded by the
summable duration inventory and both discounted tails. -/
theorem Mark.deletion_total_mass (g : Mark X v D h n E t) (clr : Cleared v X h) (hn : h≤n)
    (s u M a b S : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (bo : u^(h+1)*M≤s^(2*(E+1))*a)
    (bm : u^(n+1)*M≤s^(2*(E+1)+h)*(b*(s*u)^h))
    (ret : FirstMassBound X.table (X.hub v) s M)
    (inventory : sum X.rank (fun j=>(s*u)^D j)≤S) :
    TotalBound (s*u) ((1+a+b)*S) (fun i j=>deletion X v j i) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  obtain ⟨old,tail⟩ := g.discounted_deletion_tails clr D g.ordinary g.duration_le s u M a b sp hs up hu ap bp bo bm ret
  intro N
  unfold totalMass
  change sum X.rank (fun j=>sum X.rank (fun i=>mass (s*u) (deletion (K:=K) X v j i) N))≤(1+a+b)*S
  have t := sum_mono (f:=fun j=>sum X.rank (fun i=>mass (s*u) (deletion (K:=K) X v j i) N))
    (g:=fun j=>(1+a+b)*(s*u)^D j) (fun j=>by
      have x := g.principal_col_duration hn (s*u) rp j N
      change sum X.rank (fun i=>mass (s*u) (principalAdj (K:=K) X v D j i) N)≤(s*u)^D j at x
      rw [deletion_split (D:=D)]
      have tt := sum_mono (f:=fun i=>mass (s*u) (add (principalAdj (K:=K) X v D)
        (add (oldAdj X v) (markTailAdj X v D)) j i) N)
        (g:=fun i=>mass (s*u) (principalAdj (K:=K) X v D j i) N+
          (mass (s*u) (oldAdj (K:=K) X v j i) N+mass (s*u) (markTailAdj (K:=K) X v D j i) N)) (fun i=>
          IsPreorder.le_trans _ _ _ (mass_add rp _ _ _) (OrderedAdd.add_le_add (IsPreorder.le_refl _) (mass_add rp _ _ _)))
      rw [sum_add,sum_add] at tt
      exact IsPreorder.le_trans _ _ _ tt (by have a:=old N j; have b:=tail N j; grind))
  rw [sum_scalar_mul] at t
  exact IsPreorder.le_trans _ _ _ t (OrderedRing.mul_le_mul_of_nonneg_left inventory (by grind))

#print axioms Mark.principal_col_duration
#print axioms Mark.deletion_total_mass
end SFTDimension.CoreExtract

namespace SFTDimension.RankFreeCapNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeColumnBounds RankFreeColumnAlgebra SeriesAdjugate RankFreeReferenceAdjugate
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {r b : K}

/-- The diagonal cofactor is the actual padded hub-deletion determinant.
Column independence of the corresponding adjugate entry gives the
identity without needing to bound the rank-growing entrance column. -/
theorem hub_row_det_delete (A : M K d) (o : Fin d) :
    det (replaceRow (sub I A) o (basis o))=det (sub I (hubDelete A o)) := by
  have t := adj_col_independent (sub I A) o o (basis o)
  change det (replaceRow (replaceCol (sub I A) o (basis o)) o (basis o))=
    det (replaceRow (sub I A) o (basis o)) at t
  have eq : replaceRow (replaceCol (sub I A) o (basis o)) o (basis o)=sub I (hubDelete A o) := by
    funext i j n; unfold replaceRow replaceCol sub add neg basis I identity hubDelete
    by_cases q : i=o
    · subst i
      by_cases q' : j=o
      · subst j; simp; grind
      · simp [q',Ne.symm q']; grind
    · by_cases q' : j=o
      · subst j; simp [q,Ne.symm q]; grind
      · simp [q,q']
  rw [eq] at t
  exact t.symm

/-- A direct rank-independent determinant bound from total weighted
mass of the actual hub deletion. The constants precede d,r,A,o. -/
theorem hub_row_scalar_uniform (arch : Arch K) (B : K) (Bp : 0≤B) :
    ∃ C : K, 1≤C ∧ ∀ (d : Nat) (r : K), 0≤r → ∀ (A : M K d) (o : Fin d),
      TotalBound r B (hubDelete A o) → ∀ n,mass r (det (replaceRow (sub I A) o (basis o))) n≤C := by
  obtain ⟨C,c1,t⟩ := uniform_near_pair arch B Bp
  refine ⟨C,c1,?_⟩
  intro d r rp A o bound n
  have tb : totalMass r n (neg (hubDelete A o))+totalMass r n (fun (_ _ : Fin d) (_ : Nat)=>(0:K))≤B := by
    rw [totalMass_zero,add_zero]
    unfold totalMass colMass neg
    simp only [RankFreeEntryDet.mass_neg]
    exact bound n
  have g := (t d n r rp (neg (hubDelete A o)) (fun _ _ _=>0) tb).1
  have eq : near (neg (hubDelete A o))=sub I (hubDelete A o) := near_eq_add _
  rw [hub_row_det_delete,←eq]
  exact g

#print axioms hub_row_det_delete
#print axioms hub_row_scalar_uniform
end SFTDimension.RankFreeCapNorm

namespace SFTDimension.RankFreeCapNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeColumnBounds RankFreeColumnAlgebra SeriesAdjugate RankFreeReferenceAdjugate
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {r b c e : K}

/-- The same explicit triangular inverse also has ordinary row bound
from the ordinary deleted and full presentation norms. -/
theorem hub_row_inverse_ordinary (A : M K d) (o : Fin d) (rp : 0≤r)
    (bp : 0≤b) (cp : 0≤c) (ep : 0≤e) (small : 1+b*c≤c)
    (late : AnalyticMatrix.Delayed 1 A) (db : NormBound r b (hubDelete A o))
    (fb : NormBound r e (sub I A)) :
    ∃ H, compose H (replaceRow (sub I A) o (basis o))=I ∧
      compose (replaceRow (sub I A) o (basis o)) H=I ∧ NormBound r (c*(1+e)) H := by
  let J := hubDelete A o
  let C := hubOffCol A o
  have jl : AnalyticMatrix.Delayed 1 J := by
    intro i j k l; unfold J hubDelete; split; exact late i j k l; rfl
  have jleft := seriesSum_right jl
  have jright := seriesSum_left jl
  have cj : compose C C=fun _ _ _=>0 := hubOffCol_sq A o
  have cb : NormBound r e C := by
    intro n i
    refine IsPreorder.le_trans _ _ _ (sum_mono (g:=fun j=>mass r (sub I A i j) n) (fun j=>?_)) (fb n i)
    unfold C hubOffCol
    split
    next t=>
      have ne : i≠j := fun q=>t.1 (q.trans t.2)
      have eq : sub I A i j=fun k=>-A i j k := by
        funext k; unfold sub add neg I identity; rw [if_neg ne]; grind
      change mass r (A i j) n≤mass r (sub I A i j) n
      rw [eq,RankFreeEntryDet.mass_neg]; exact IsPreorder.le_refl _
    next _=>rw [SeriesDeterminant.mass_zero]; exact mass_nonneg rp _ _
  have cleft : compose (add I C) (sub I C)=I := by
    rw [mul_add_left,left_id,mul_sub_right,right_id,cj]
    funext i j n; simp only [add,sub,neg]; grind
  have cright : compose (sub I C) (add I C)=I := by
    rw [mul_add_right,right_id,mul_sub_left,left_id,cj]
    funext i j n; simp only [add,sub,neg]; grind
  refine ⟨compose (seriesSum J) (add I C),?_,?_,?_⟩
  · rw [hub_replace_factor]; change compose (compose (seriesSum J) (add I C)) (compose (sub I C) (sub I J))=I
    rw [mul_assocM,←mul_assocM (add I C) (sub I C),cleft,left_id,jleft]
  · rw [hub_replace_factor]; change compose (compose (sub I C) (sub I J)) (compose (seriesSum J) (add I C))=I
    rw [mul_assocM,←mul_assocM (sub I J) (seriesSum J),jright,left_id,cright]
  · exact norm_mul rp (by grind) (AnalyticMatrix.sum_norm_any rp bp cp small db jl) (norm_add rp (norm_I r) cb)

#print axioms hub_row_inverse_ordinary
end SFTDimension.RankFreeCapNorm

namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm RankFreeColumnBounds
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {c h n E t : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}

/-- The total mass needed for the rank-independent scalar determinant
bound belongs to the actual capped chart, not just the pre-sweep table. -/
theorem capped_deletion_total {B : Counts X.rank} (g : CoreExtract.Mark X v D h n E t)
    (clr : Cleared v X h) (hn : h≤n) (s u M a b S : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (bo : u^(h+1)*M≤s^(2*(E+1))*a)
    (bm : u^(n+1)*M≤s^(2*(E+1)+h)*(b*(s*u)^h))
    (ret : FirstMassBound X.table (X.hub v) s M)
    (inventory : sum X.rank (fun j=>(s*u)^D j)≤S)
    (pres : ∀j : Edge X.rank,j.src≠X.hub v→j.dst≠X.hub v→B j=X.table j) :
    TotalBound (s*u) ((1+a+b)*S) (hubDelete (fun i j=>fullAdj B j i) (X.hub v)) := by
  rw [capped_deletion_eq pres]
  exact g.deletion_total_mass clr hn s u M a b S sp hs up hu ap bp bo bm ret inventory

theorem capped_deletion_ordinary {B : Counts X.rank} (g : CoreExtract.Mark X v D h n E t)
    (clr : Cleared v X h) (hn : h≤n) (s u M a b : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (bo : u^(h+1)*M≤s^(2*(E+1))*a)
    (bm : u^(n+1)*M≤s^(2*(E+1)+h)*b)
    (ret : FirstMassBound X.table (X.hub v) s M)
    (pres : ∀j : Edge X.rank,j.src≠X.hub v→j.dst≠X.hub v→B j=X.table j) :
    NormBound (s*u) (s*u+(a+b)) (hubDelete (fun i j=>fullAdj B j i) (X.hub v)) := by
  rw [capped_deletion_eq pres]
  exact g.deletion_col_bound clr hn s u M a b sp hs up hu ap bp bo bm ret

#print axioms capped_deletion_total
#print axioms capped_deletion_ordinary
end SFTDimension.MarkedBorder
