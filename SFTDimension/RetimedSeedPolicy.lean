import SFTDimension.RetimedSeedReference
import SFTDimension.MarkedReferenceDeterminant

/-! The compiler uses a fixed excess relative to W, the recut seed tag. -/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {c h n E t : Nat} {X : State c} {v : Fin c} {D W : Fin X.rank→Nat}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- The actual seed-retaining chart, before physical hub copies are
added, satisfies WA with any weights below the recut seed tags and
zero weights on the ordinary core. The nonconstant seed degree is
E+W(j)+1, while analytic weight w(j)≤W(j); choosing w=W gives the supplier
seed fixed excess E+1 in duration. -/
theorem SeedProfile.capped_reference_filtered {B : Counts X.rank} (g : SeedProfile c (X.hub v) D W h n E t X.table)
    (hn : 2*h≤n) (w : Fin X.rank→Nat) (oldw : ∀j,j.val<c→w j=0) (wd : ∀j,w j≤W j)
    (O : Fin X.rank→Nat) (lo : ∀j,E+W j<O j)
    (bOut : ∀ j,Exit (X.hub v) O j→B j=(if j.extra=E+W j.src then 1 else 0))
    (deleted : ∀ j : Edge X.rank,j.src≠X.hub v→j.dst≠X.hub v→B j=X.table j) :
    WA w (sub AnalyticMatrix.I (fun i j=>fullAdj (K:=K) B j i)) := by
  intro i j k small
  have ne : i≠j := fun e=>by subst i; omega
  have seed (j : Fin X.rank) : W j≤2*h := by
    by_cases q:j.val<c
    · rw [(g.ordinary j q).2]; omega
    · have a := (g.marked j (by omega)); omega
  have wh (j : Fin X.rank) : w j≤2*h := Nat.le_trans (wd j) (seed j)
  have wHub : w (X.hub v)=0 := oldw _ v.isLt
  have jhub : j≠X.hub v := fun q=>by rw [q,wHub] at small; omega
  have jm : c≤j.val := by
    apply Nat.le_of_not_gt; intro q; rw [oldw j q] at small; omega
  have z : fullAdj (K:=K) B j i k=0 := by
    cases k with
    | zero=>rfl
    | succ k=>
      have eq : B ⟨j,i,k⟩=0 := by
        by_cases ihub : i=X.hub v
        · subst i
          have lt : k<O j := by have a := wd j; have b := lo j; omega
          rw [bOut _ ⟨rfl,jhub,lt⟩,if_neg (by have a:=wd j; simp only; omega)]
        · rw [deleted _ jhub ihub]
          exact g.sparse _ (by have a:=wh j; simp only; omega) jhub ihub ne.symm (.inl jm)
      change (if True then (B ⟨j,i,k⟩:K) else 0)=0
      rw [if_pos trivial,eq,Ring.intCast_zero]
  unfold sub add neg; change AnalyticMatrix.I i j k + -(fullAdj (K:=K) B j i k)=0
  rw [z]; unfold AnalyticMatrix.I identity; rw [if_neg ne]; grind


/-- The compiler weights W may be larger than D, but their discounted
sum is bounded by the original principal inventory (before recutting). -/
theorem SeedProfile.seed_inventory (g : SeedProfile c (X.hub v) D W h n E t X.table)
    (r : K) (rp : 0≤r) (r1 : r≤1) :
    sum X.rank (fun j=>r^W j)≤sum X.rank (fun j=>r^D j) := by
  apply sum_mono
  intro j
  have b : D j≤W j := by
    by_cases q:j.val<c
    · rw [(g.ordinary j q).1,(g.ordinary j q).2]; omega
    · exact (g.marked j (by omega)).2.2.1
  exact StableTrackingNorm.power_antitone r rp r1 b

#print axioms SeedProfile.seed_inventory
#print axioms SeedProfile.capped_reference_filtered
end SFTDimension.MarkedBorder

namespace SFTDimension.MarkedBorder
open CoreExtract
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeColumnBounds
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {c h n E t : Nat} {X : State c} {v : Fin c} {D W : Fin X.rank→Nat}

/-- Each named principal loop costs precisely at most r^D in its own
column, rather than a constant per extracted vertex. -/
theorem SeedProfile.principal_col_duration (g : SeedProfile c (X.hub v) D W h n E t X.table) (hn : h≤n) (r : K)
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
        unfold principalAdj selectedAdj PrincipalNonhub PrincipalEdge CoreExtract.Nonhub
        by_cases q : k+1=D j
        · have e := g.loops ⟨j,j,k⟩ (Nat.le_of_not_gt old) rfl (by dsimp only; omega)
          rw [if_pos q] at e
          simp [hub,old,q,e,Ring.intCast_one]
        · simp [q]
    rw [z]
    exact mass_one_monomial rp _ _

/-- The total entry mass of the padded deletion is bounded by the
summable duration inventory and both discounted tails. -/
theorem SeedProfile.deletion_total_mass (g : SeedProfile c (X.hub v) D W h n E t X.table) (clr : Cleared v X h) (hn : h≤n)
    (s u M a b S : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (bo : u^(h+1)*M≤s^(2*(E+1))*a)
    (bm : u^(n+1)*M≤s^(2*(E+1)+2*h)*(b*(s*u)^(2*h)))
    (ret : FirstMassBound X.table (X.hub v) s M)
    (inventory : sum X.rank (fun j=>(s*u)^D j)≤S) :
    TotalBound (s*u) ((1+a+b)*S) (fun i j=>deletion X v j i) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  obtain ⟨old,tail⟩ := g.discounted_deletion_tails clr D (fun j hj=>(g.ordinary j hj).1) (fun j=>by
    by_cases q:j.val<c
    · rw [(g.ordinary j q).1]; omega
    · have a := (g.marked j (by omega)); omega) s u M a b sp hs up hu ap bp bo bm ret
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

#print axioms SeedProfile.principal_col_duration
#print axioms SeedProfile.deletion_total_mass
end SFTDimension.MarkedBorder

