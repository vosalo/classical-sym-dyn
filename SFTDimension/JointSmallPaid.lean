import SFTDimension.JointRetimedPaid
import SFTDimension.PaidSmallScales
import SFTDimension.PaidReferenceScales
import SFTDimension.PreparedRichPair
import SFTDimension.ColumnSeparatedComparison

/-! Simultaneous actual retimed endpoint preparation. The reference
constants are fixed before the extraction rank, duration inventory,
and right-hand phase correction. The actual paid copies are not
virtual identity coordinates: their hub excursions are genuinely
split from an allocated part of the old menu. -/
namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra RankFreeColumnBounds
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

structure SmallWitness {c : Nat} (X : State c) (v : Fin c)
    (D W : Fin X.rank→Nat) (E m N : Nat) (r s M S x a0 b e y : K) where
  P : Prepared X v W E m 0
  jet : SeedJet c (X.hub v) D W E N P.old
  physical : SeparatedJet c (srcHub (m:=m) (X.hub v))
    (weights (X.hub v) W) (loopProfile (X.hub v) D m) E N P.table
  mass : FullFirstMassBound P.table (srcHub (X.hub v)) s M
  norm : NormBound r (1+((r+(a0+b))+(x+((1+e)+M)))) (logicalPresentation (K:=K) P.old)
  weighted : RightWeightBound r (1+((r+(a0+b))+((1+y)+(((1+e)+M)*S))))
    (fun j=>r^W j) (logicalPresentation (K:=K) P.old)
  wa : WA W (logicalPresentation (K:=K) P.old)
  inventory : sum X.rank (fun j=>r^W j)≤S
  durationInventory : sum X.rank (fun j=>r^D j)≤S
  deletionOrdinary : NormBound r (r+(a0+b)) (hubDelete (fun i j=>fullAdj (K:=K) P.old j i) (X.hub v))
  deletionWeighted : RightWeightBound r (r+(a0+b)) (fun j=>r^W j)
    (hubDelete (fun i j=>fullAdj (K:=K) P.old j i) (X.hub v))
  deletionPerturbation : TotalBound r ((a0+b)*S)
    (sub (hubDelete (fun i j=>fullAdj (K:=K) P.old j i) (X.hub v))
      (fun i j=>CoreExtract.principalAdj (K:=K) X v D j i))
  oldCode : ∃ f : Conj X.table P.old, Retiming.Keeps (X.hub v) f ∧ Retiming.IntervalLocal (X.hub v) f

variable {c E m N h t : Nat} {X : State c} {v : Fin c} {D W : Fin X.rank→Nat}
variable {s u M S x a0 b e y : K}

theorem SmallWitness.build (dep : PaidReferenceScales.SmallDepths s u M a0 b e y E h N)
    (g : RichSeedProfile c (X.hub v) D W h (dep.n-h) E t (2*m) X.table)
    (clr : Cleared v X h) (a : Fin X.rank) (ane : a≠X.hub v) (aw : a.val<c)
    (sp : 0<s) (ss : s≤1) (up : 0<u) (us : u<1) (mp : 0≤M) (xp : 0≤x)
    (ap : 0≤a0) (bp : 0≤b) (ep : 0≤e) (yp : 0≤y)
    (massW : sum X.rank (fun j=>(s*u)^W j)≤S)
    (massD : sum X.rank (fun j=>(s*u)^D j)≤S)
    (budOld : u^(h+1)*M≤s^(2*(E+1))*a0) (budExit : M≤s^(E+1)*x)
    (ret : FullFirstMassBound X.table (X.hub v) s M) :
    Nonempty (SmallWitness X v D W E m N (s*u) s M S x a0 b e y) := by
  have wh (j : Fin X.rank) : W j≤2*h := g.seed_le j
  have dN : N≤dep.n-h := by have a:=dep.n_depth; omega
  have hn : 2*h≤dep.n-h := by have a:=dep.n_filtered; omega
  obtain ⟨P,jet,massOut,norm,wt,wa,cap⟩ :=
    prepare_seed_with_reference g clr a ane aw (fun _=>dep.I) (fun _=>dep.O) dep.I dep.O
      (fun _=>Nat.le_refl _) (fun _=>Nat.le_refl _) (fun _=>dep.I_seed)
      (fun j=>Nat.lt_of_le_of_lt (by have a:=wh j; omega) dep.O_seed)
      dN (fun _=>dep.I_depth) (fun _=>dep.O_depth) hn s u M a0 b e x y S
      sp ss (by grind) (by grind) mp ap bp ep xp yp massW
      budOld dep.mark
      (fun j=>dep.entry _ (wh j)) budExit
      (fun j=>dep.exit_tail _ (wh j)) ret
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) (by grind)
  have r1 : s*u≤1 := by
    have q:=OrderedRing.mul_le_mul_of_nonneg_left (show u≤1 by grind) (show 0≤s by grind)
    rw [mul_one] at q
    exact IsPreorder.le_trans _ _ _ q ss
  have bmark := IsPreorder.le_trans _ _ _ dep.mark
    (OrderedRing.mul_le_mul_of_nonneg_left
      (show b*(s*u)^(2*h)≤b by
        have q:=OrderedRing.mul_le_mul_of_nonneg_left
          (StableTrackingNorm.power_antitone (s*u) rp r1 (Nat.zero_le (2*h))) bp
        rwa [pow_zero,mul_one] at q) (power_nonneg (show 0≤s by grind) _))
  have eq := capped_deletion_eq (K:=K) P.oldInternal
  have dn := g.toSeed.deletion_col_bound clr (by omega) s u M a0 b
    sp ss (by grind) (by grind) ap bp budOld bmark ret.first
  have dw := g.toSeed.deletion_right_weight clr (by omega) W (fun j q=>(g.ordinary j q).2)
    wh s u M a0 b sp ss (by grind) (by grind) ap bp budOld dep.mark ret.first
  have ⟨old,tail⟩ := g.toSeed.discounted_deletion_tails (X:=X) (o:=v) clr D
    (fun j q=>(g.ordinary j q).1) (fun j=>by
      by_cases q:j.val<c
      · rw [(g.ordinary j q).1];omega
      · have z:=(g.marked j (by omega)).2.1;omega)
    s u M a0 b sp ss (by grind) (by grind) ap bp budOld dep.mark ret.first
  refine ⟨⟨P,jet,separated_seed_jet P jet,massOut,norm,wt,wa,massW,massD,?_,?_,?_,cap⟩⟩
  · rw [eq]; exact dn
  · rw [eq]; exact dw
  · rw [eq]
    have diff : sub (fun i j=>CoreExtract.deletion (K:=K) X v j i)
        (fun i j=>CoreExtract.principalAdj (K:=K) X v D j i) =
        (fun i j=>add (CoreExtract.oldAdj (K:=K) X v) (CoreExtract.markTailAdj X v D) j i) := by
      funext i j k
      rw [show CoreExtract.deletion (K:=K) X v = _ from CoreExtract.deletion_split (D:=D)]
      unfold sub add neg; grind
    rw [diff]
    intro N
    unfold totalMass colMass
    have cols := sum_mono (f:=fun j=>IntegralRounding.sum X.rank (fun i=>SeriesInverse.mass (s*u)
      (add (CoreExtract.oldAdj (K:=K) X v) (CoreExtract.markTailAdj X v D) j i) N))
        (g:=fun j=>(a0+b)*(s*u)^D j) (fun j=>by
      have q := sum_mono (f:=fun i=>SeriesInverse.mass (s*u) (add (CoreExtract.oldAdj (K:=K) X v)
        (CoreExtract.markTailAdj X v D) j i) N)
        (g:=fun i=>SeriesInverse.mass (s*u) (CoreExtract.oldAdj (K:=K) X v j i) N+
          SeriesInverse.mass (s*u) (CoreExtract.markTailAdj (K:=K) X v D j i) N)
        (fun i=>mass_add rp _ _ _)
      rw [sum_add] at q
      exact IsPreorder.le_trans _ _ _ q (by have a:=old N j; have b:=tail N j; grind))
    rw [sum_scalar_mul] at cols
    exact IsPreorder.le_trans _ _ _ cols (OrderedRing.mul_le_mul_of_nonneg_left massD (by grind))

#print axioms SmallWitness.build

end SFTDimension.PrepaidPorts.Board

namespace SFTDimension.RichExtract
open Rectangle CoreSchedule MarkedBorder ReturnRenewal Retiming IsolateShort
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open PrepaidPorts.Board
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

variable {c h E t Nmenu m N : Nat} {o : Fin c} {f : Nat→Nat}
variable {s u M S0 x a0 b e y : K}
variable (dep : PaidReferenceScales.SmallDepths s u M a0 b e y E h N)
variable (Q : AlignedPair c o h dep.n dep.n E t E t Nmenu (2*m) f)

theorem AlignedPair.joint_small_paid (payer : Fin c) (ane : payer≠o)
    (a : Fin Q.Y.rank→Nat) (ordinary : ∀j,j.val<c→a j=0) (leD : ∀j,a j≤Q.durations j)
    (σ : Periodic.Perm (Fin Q.Y.rank)) (fixed : ∀j,j.val<c→σ.act j=j)
    (dur : ∀j,Q.durations (σ.undo j)=Q.durations j)
    (room : h≤t) (sp : 0<s) (ss : s≤1) (up : 0<u) (us : u<1)
    (mp : 0≤M) (xp : 0≤x) (ap : 0≤a0) (bp : 0≤b) (ep : 0≤e) (yp : 0≤y)
    (invBudget : M≤s^(2*(E+1))*S0) (budOld : u^(h+1)*M≤s^(2*(E+1))*a0)
    (budExit : M≤s^(E+1)*x)
    (leftMass : FullFirstMassBound Q.Y.table (Q.Y.hub o) s M)
    (rightMass : FullFirstMassBound Q.right (Q.Y.hub o) s M) :
    let D:=Q.durations
    let W:=fun j=>D j+a (σ.undo j)
    ∃ (B : Counts Q.Y.rank) (good : Good B) (finite : IsolateShort.FiniteTable B)
      (L : SmallWitness Q.Y o D W E m N (s*u) s M (1+S0) x a0 b e y)
      (R : SmallWitness (State.retable Q.Y B good finite) o D W E m N (s*u) s M (1+S0) x a0 b e y),
      (∀ j,c≤j.val→D j≤W j∧W j≤2*D j) ∧
      (∀ k,0<k→k≤Nmenu→k≤2*E+1→(f k:Int)≤L.P.table (arc (srcHub (Q.Y.hub o)) (srcHub (Q.Y.hub o)) k) ∧
        (f k:Int)≤R.P.table (arc (srcHub (Q.Y.hub o)) (srcHub (Q.Y.hub o)) k)) ∧
      (∀ i j : Fin (rank Q.Y.rank m),i≠srcHub (Q.Y.hub o)→j≠srcHub (Q.Y.hub o)→i.val<c→j.val<c→∀ k,k<h→
        L.P.table ⟨i,j,k⟩=R.P.table ⟨i,j,k⟩) ∧
      ∃ g : Conj Q.right B, ClockPreserving (Q.Y.hub o) g ∧ IntervalLocal (Q.Y.hub o) g ∧
        (∀ z : Letter Q.right,z.edge.src=z.edge.dst→∀ q : Int,
          ∃ y : Letter B,y.edge.src=σ.act z.edge.src∧y.edge.dst=σ.act z.edge.dst∧
            y.edge.extra=z.edge.extra∧y.idx=z.idx∧g.act (orbit z q)=orbit y (q+a z.edge.src)) := by
  intro D W
  have hn : h≤dep.n := by have z:=dep.n_depth; omega
  obtain ⟨B,good,finite,left,right,clr,menu,g,gk,gl,gph⟩ :=
    Q.prepare_retimed a ordinary leD σ fixed dur hn 0 (by omega)
  let Y := State.retable Q.Y B good finite
  have ret : FullFirstMassBound Y.table (Y.hub o) s M :=
    recut_mass (X:=Q.rightState) good finite gk rightMass
  let p:=Rectangle.inc Q.Y.core payer
  have pn : p≠Q.Y.hub o := fun z=>ane (RankTiling.inc_inj _ z)
  have pl : p.val<c := payer.isLt
  have r0 : 0≤s*u := OrderedRing.mul_nonneg (by grind) (by grind)
  have rs : s*u≤s := by
    have q:=OrderedRing.mul_le_mul_of_nonneg_left (show u≤1 by grind) (show 0≤s by grind)
    rw [mul_one] at q; exact q
  have r1 : s*u≤1 := IsPreorder.le_trans _ _ _ rs ss
  have inv := Q.left_mark.toMark.inventory_sum (s*u) s M S0 r0 rs sp invBudget leftMass
  have lW : sum Q.Y.rank (fun j=>(s*u)^W j)≤1+S0 :=
    IsPreorder.le_trans _ _ _ (left.toSeed.seed_inventory (X:=Q.Y) (v:=o) (s*u) r0 r1) inv
  obtain ⟨L⟩ := SmallWitness.build dep left Q.left_clear p pn pl sp ss up us mp xp ap bp ep yp lW inv budOld budExit leftMass
  obtain ⟨R⟩ := SmallWitness.build dep right clr p pn pl sp ss up us mp xp ap bp ep yp lW inv budOld budExit ret
  refine ⟨B,good,finite,L,R,fun j hj=>⟨(left.marked j hj).2.2.1,(left.marked j hj).2.2.2⟩,?_,?_,g,gk,gl,gph⟩
  · intro k kp km ke
    obtain ⟨ml,mr⟩ := Q.menu k kp km
    have kl : k-1<2*E+1 := by omega
    have bL := L.P.menu_retained (k-1) kl
    have bR := R.P.menu_retained (k-1) kl
    have q := menu (k-1)
    change Q.right ⟨Q.Y.hub o,Q.Y.hub o,k-1⟩≤Y.table ⟨Y.hub o,Y.hub o,k-1⟩ at q
    change Q.Y.table ⟨Q.Y.hub o,Q.Y.hub o,k-1⟩=(f k:Int) at ml
    change Q.right ⟨Q.Y.hub o,Q.Y.hub o,k-1⟩=(f k:Int) at mr
    change (f k:Int)≤L.P.table (RankTiling.incEdge (old_le Q.Y.rank m) ⟨Q.Y.hub o,Q.Y.hub o,k-1⟩) ∧
      (f k:Int)≤R.P.table (RankTiling.incEdge (old_le Q.Y.rank m) ⟨Q.Y.hub o,Q.Y.hub o,k-1⟩)
    change Y.table ⟨Y.hub o,Y.hub o,k-1⟩≤R.P.table (RankTiling.incEdge (old_le Q.Y.rank m) ⟨Q.Y.hub o,Q.Y.hub o,k-1⟩) at bR
    omega
  · intro i j inH jnH ic jc k kh
    let u : Fin c := ⟨i.val,ic⟩
    let v : Fin c := ⟨j.val,jc⟩
    have un : u≠o := fun z=>inH (Fin.ext (congrArg (fun z : Fin c=>z.val) z))
    have vn : v≠o := fun z=>jnH (Fin.ext (congrArg (fun z : Fin c=>z.val) z))
    have ih : Rectangle.inc Q.Y.core u≠Q.Y.hub o := fun z=>un (RankTiling.inc_inj _ z)
    have jh : Rectangle.inc Q.Y.core v≠Q.Y.hub o := fun z=>vn (RankTiling.inc_inj _ z)
    let e : Edge Q.Y.rank := RankTiling.incEdge Q.Y.core ⟨u,v,k⟩
    change L.P.table (RankTiling.incEdge (old_le Q.Y.rank m) e)=R.P.table (RankTiling.incEdge (old_le Q.Y.rank m) e)
    rw [L.P.old_nonloop e (.inl ih),R.P.old_nonloop e (.inl ih),L.P.oldInternal e ih jh,R.P.oldInternal e ih jh]
    exact (Q.left_clear ⟨u,v,k⟩ ⟨un,vn⟩ kh).trans ((clr ⟨u,v,k⟩ ⟨un,vn⟩ kh).symm)

#print axioms AlignedPair.joint_small_paid
end SFTDimension.RichExtract

namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal Rectangle CoreSchedule
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d ee : Nat} {A : Mat d d} {B : Mat ee ee}
variable {s u M a0 b e y : K}

/-- Uniform quantitative rich actual common preparation, prior to
choosing any principal phase permutation or rotations. The E
threshold does not depend on h, n, the right permutation, or
the fine degree cutoff N. The final two fields are precisely
the transported mass bounds consumed by joint_paid. -/
theorem PreparedPair.uniform_small_joint_inputs (P : PreparedPair A B)
    {c : Nat} (ha : P.r≤c) (hb : P.s≤c) (o : Fin c) (m Hmin : Nat)
    (arch : Arch K) (sp : 0<s) (ss : s≤1) (up : 0<u) (us : u<1) (mp : 0≤M)
    (ap : 0<a0) (bp : 0<b) (ep : 0<e) (yp : 0<y)
    (left : FullFirstMassBound P.C.table P.C.hub s M)
    (right : FullFirstMassBound P.D.table P.D.hub s M) :
    ∃ L, ∀ E≥L, ∃ H, Hmin≤H ∧ ∀ h≥H,
      u^(h+1)*M≤s^(2*(E+1))*a0 ∧ ∀ N, ∃ dep : PaidReferenceScales.SmallDepths s u M a0 b e y E h N,
      ∃ (Q : RichExtract.AlignedPair c o h dep.n dep.n E h E h E (2*m) P.f),
      (∃ f : RankTiling.Iso (lab P.C.table) (lab Q.Y.table), RankTiling.Keeps P.C.hub (Q.Y.hub o) f) ∧
      (∃ g : RankTiling.Iso (lab P.D.table) (lab Q.right), RankTiling.Keeps P.D.hub (Q.Y.hub o) g) ∧
      FullFirstMassBound Q.Y.table (Q.Y.hub o) s M ∧
      FullFirstMassBound Q.right (Q.Y.hub o) s M := by
  obtain ⟨L,hL⟩ := P.aligned_rich ha hb o (2*m)
  refine ⟨L,fun E lower=>?_⟩
  obtain ⟨H,hH,depth⟩ := PaidReferenceScales.choose_small_depths arch sp ss up us mp ap bp ep yp E Hmin
  refine ⟨H,hH,fun h hh=>⟨(depth h hh).1,fun N=>?_⟩⟩
  obtain ⟨dep⟩ := (depth h hh).2 N
  have hn : h≤dep.n := by have q:=dep.n_depth; omega
  obtain ⟨Q,⟨f,fk⟩,⟨g,gk⟩⟩ := hL E lower h dep.n h E hn (Nat.le_refl _)
  exact ⟨dep,Q,⟨f,fk⟩,⟨g,gk⟩,
    left.rank_transport P.C.good P.C.finite Q.Y.good Q.Y.finite f fk,
    right.rank_transport P.D.good P.D.finite Q.good Q.finite g gk⟩

#print axioms PreparedPair.uniform_small_joint_inputs
end SFTDimension.CommonHubMatching

namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal Rectangle CoreSchedule
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d ee : Nat} {A : Mat d d} {B : Mat ee ee}
variable {s u M : K}

/-- Stronger order: even the radii, mass bound, all small tolerances,
and the lower bound Hmin may be picked after the entrance threshold.
The only fixed parameters for L are the actual PreparedPair and
the common core and number of paid blocks. -/
theorem PreparedPair.uniform_after_entrance (P : PreparedPair A B)
    {c : Nat} (ha : P.r≤c) (hb : P.s≤c) (o : Fin c) (m : Nat) :
    ∃ L, ∀ E≥L, ∀ (s u M a0 b e y : K) (Hmin : Nat),
      Arch K → 0<s → s≤1 → 0<u → u<1 → 0≤M →
      0<a0 → 0<b → 0<e → 0<y →
      FullFirstMassBound P.C.table P.C.hub s M →
      FullFirstMassBound P.D.table P.D.hub s M →
      ∃ H, Hmin≤H ∧ ∀ h≥H,
      u^(h+1)*M≤s^(2*(E+1))*a0 ∧ ∀ N,
      ∃ dep : PaidReferenceScales.SmallDepths s u M a0 b e y E h N,
      ∃ (Q : RichExtract.AlignedPair c o h dep.n dep.n E h E h E (2*m) P.f),
      (∃ f : RankTiling.Iso (lab P.C.table) (lab Q.Y.table), RankTiling.Keeps P.C.hub (Q.Y.hub o) f) ∧
      (∃ g : RankTiling.Iso (lab P.D.table) (lab Q.right), RankTiling.Keeps P.D.hub (Q.Y.hub o) g) ∧
      FullFirstMassBound Q.Y.table (Q.Y.hub o) s M ∧
      FullFirstMassBound Q.right (Q.Y.hub o) s M := by
  obtain ⟨L,hL⟩ := P.aligned_rich ha hb o (2*m)
  refine ⟨L,fun E lower s u M a0 b e y Hmin arch sp ss up us mp ap bp ep yp left right=>?_⟩
  obtain ⟨H,hH,depth⟩ := PaidReferenceScales.choose_small_depths arch sp ss up us mp ap bp ep yp E Hmin
  refine ⟨H,hH,fun h hh=>⟨(depth h hh).1,fun N=>?_⟩⟩
  obtain ⟨dep⟩ := (depth h hh).2 N
  have hn : h≤dep.n := by have q:=dep.n_depth; omega
  obtain ⟨Q,⟨f,fk⟩,⟨g,gk⟩⟩ := hL E lower h dep.n h E hn (Nat.le_refl _)
  exact ⟨dep,Q,⟨f,fk⟩,⟨g,gk⟩,
    left.rank_transport P.C.good P.C.finite Q.Y.good Q.Y.finite f fk,
    right.rank_transport P.D.good P.D.finite Q.good Q.finite g gk⟩

#print axioms PreparedPair.uniform_after_entrance
end SFTDimension.CommonHubMatching
