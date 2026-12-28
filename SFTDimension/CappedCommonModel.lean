import SFTDimension.MarkedWeightPolicy
import SFTDimension.RectPhysicalCorePlan

/-! Finite common jets supplied by the actual capped-border chart.
The model is defined by the exact ordinary block, principal loops,
unit border streams, and actual scalar hub coefficient. No cross-shift
conjugacy is used. -/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {d c : Nat} {o : Fin d} {D : Fin d→Nat} {A : Counts d}

/-- The actual precision assertions needed to form the low comparison
model. Short borders are common single letters, not absent borders.
The only free entries in the jet are the ordinary square excluding
the hub, and one scalar hub entry. -/
structure CappedJet (c : Nat) (o : Fin d) (D : Fin d→Nat) (E N : Nat) (A : Counts d) : Prop where
  ordinary : ∀ j,j.val<c→D j=0
  entrance : ∀ j,j≠o→∀ k,k<N→A ⟨o,j,k⟩=(if k=E then 1 else 0)
  exit : ∀ j,j≠o→∀ k,k<N→A ⟨j,o,k⟩=(if k=E+D j then 1 else 0)
  marked : ∀ i j : Fin d,i≠o→j≠o→(c≤i.val∨c≤j.val)→∀ k,k<N→
    A ⟨i,j,k⟩=(if i=j ∧ k+1=D i then 1 else 0)

/-- Exact actual finite jet from capped preparation, with N arbitrary
and precision budget chosen later than the short-cycle extraction h. -/
theorem capped_actual_jet {c h n E t N : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
    {B : Counts X.rank} (g : CoreExtract.Mark X v D h n E t)
    (I O : Fin X.rank→Nat) (nN : N≤n) (iN : ∀j,N≤I j) (oN : ∀j,N≤O j)
    (bIn : ∀ j, Entry (X.hub v) I j→B j=(if j.extra=E then 1 else 0))
    (bOut : ∀ j, Exit (X.hub v) O j→B j=(if j.extra=E+D j.src then 1 else 0))
    (deleted : ∀ j : Edge X.rank,j.src≠X.hub v→j.dst≠X.hub v→B j=X.table j) :
    CappedJet c (X.hub v) D E N B where
  ordinary := g.ordinary
  entrance := by
    intro j ne k small; exact bIn _ ⟨rfl,ne,Nat.lt_of_lt_of_le small (iN j)⟩
  exit := by
    intro j ne k small; exact bOut _ ⟨rfl,ne,Nat.lt_of_lt_of_le small (oN j)⟩
  marked := by
    intro i j hi hj old k small
    rw [deleted _ hi hj]
    by_cases q : i=j
    · subst j
      have z : c≤i.val := old.elim id id
      have t := g.loops ⟨i,i,k⟩ z rfl (Nat.lt_of_lt_of_le small nN)
      simpa only [true_and] using t
    · rw [g.sparse ⟨i,j,k⟩ (Nat.lt_of_lt_of_le small nN) hi hj q old,if_neg (fun x=>q x.1)]

variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- Presentation of the logical actual table (analytic transpose). -/
def logicalPresentation (B : Counts d) : M K d := sub I (fun i j=>fullAdj B j i)

theorem logicalPresentation_normalized (B : Counts d) : DeepMatrix 1 (logicalPresentation (K:=K) B) := by
  intro i j k hk
  have t : k=0 := by omega
  subst k
  unfold logicalPresentation sub add neg I identity
  change (if i=j then unit K else fun _=>0) 0 + -(0:K) = _
  by_cases q : i=j <;> simp [q] <;> grind

/-- Equal profile and actual capped jets force agreement off the old
ordinary square and the hub diagonal. This is purely coefficientwise
and does not rely on the original shifts being conjugate. -/
theorem CappedJet.common_off {A B : Counts d} {E N : Nat}
    (a : CappedJet c o D E N A) (b : CappedJet c o D E N B)
    (i j : Fin d) (k : Nat) (small : k<N)
    (outside : c≤i.val ∨ c≤j.val ∨ i=o ∨ j=o) (notHub : i≠o ∨ j≠o) :
    A ⟨i,j,k⟩=B ⟨i,j,k⟩ := by
  by_cases io : i=o
  · subst i; have jo := notHub.resolve_left (by simp)
    rw [a.entrance j jo k small,b.entrance j jo k small]
  · by_cases jo : j=o
    · subst j; rw [a.exit i io k small,b.exit i io k small]
    · have m : c≤i.val∨c≤j.val := by rcases outside with x|x|x|x; exact Or.inl x; exact Or.inr x; exact False.elim (io x); exact False.elim (jo x)
      rw [a.marked i j io jo m k small,b.marked i j io jo m k small]

#print axioms capped_actual_jet
#print axioms CappedJet.common_off
end SFTDimension.MarkedBorder

namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open SeriesBlockComparison (block block_ll block_lr block_rl block_rr hubCol hubRow sum_blocks principalDelete)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {a b : Nat}

/-- Put the hub immediately after the fixed nonhub ordinary prefix. -/
def lowHub (a b : Nat) : Fin (a+(b+1)) := Fin.natAdd a (0 : Fin (b+1))
def ordinaryAdj (A : Counts (a+(b+1))) : M K a :=
  fun i j=>fullAdj A (Fin.castAdd (b+1) j) (Fin.castAdd (b+1) i)
def complement (A : Counts (a+(b+1))) : M K (b+1) :=
  fun i j=>logicalPresentation A (Fin.natAdd a i) (Fin.natAdd a j)
def lowBorder (E : Nat) : Fin a→Nat→K := fun _ n=>if n=E+1 then -1 else 0

private theorem castAdd_injective {a b : Nat} {i j : Fin a} (eq : Fin.castAdd b i=Fin.castAdd b j) : i=j := by have t := congrArg (fun z : Fin (a+b)=>z.val) eq; exact Fin.ext t
private theorem natAdd_injective {a b : Nat} {i j : Fin b} (eq : Fin.natAdd a i=Fin.natAdd a j) : i=j := by
  have t := congrArg Fin.val eq
  apply Fin.ext; change a+i.val=a+j.val at t; omega
private theorem castAdd_ne_natAdd {a b : Nat} (i : Fin a) (j : Fin b) : Fin.castAdd b i≠Fin.natAdd a j := by
  intro e; have t := congrArg Fin.val e; change i.val=a+j.val at t; have := i.isLt; omega

private theorem ordinary_ne_hub (i : Fin a) : Fin.castAdd (b+1) i≠lowHub a b :=
  castAdd_ne_natAdd i 0
private theorem complement_hub_iff (i : Fin (b+1)) : Fin.natAdd a i=lowHub a b ↔ i=0 :=
  ⟨natAdd_injective,congrArg (Fin.natAdd a)⟩

/-- The actual precision jet has exactly the common fixed ordinary
block model required by the existing finite-precision comparison. The
ordinary block and the scalar at the hub are not identified between
systems here. -/
theorem CappedJet.block_prefix {A : Counts (a+(b+1))} {D : Fin (a+(b+1))→Nat} {E N : Nat}
    (g : CappedJet (a+1) (lowHub a b) D E N A) :
    Prefix N (logicalPresentation (K:=K) A)
      (block (sub I (ordinaryAdj A)) (hubCol 0 (lowBorder E)) (hubRow 0 (lowBorder E)) (complement A)) := by
  intro i j k hk
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
  · rw [block_ll]
    unfold logicalPresentation ordinaryAdj sub add neg I identity
    by_cases q : i=j
    · subst j; simp
    · have ne : Fin.castAdd (b+1) i≠Fin.castAdd (b+1) j := fun e=>q (castAdd_injective e)
      rw [if_neg ne,if_neg q]
  · rw [block_lr]
    have ne := castAdd_ne_natAdd i j
    unfold logicalPresentation sub add neg I identity
    rw [if_neg ne]
    change (0:K)+ -(fullAdj A (Fin.natAdd a j) (Fin.castAdd (b+1) i) k)=_
    unfold hubCol lowBorder
    by_cases eq : j=0
    · subst j; rw [if_pos rfl]
      cases k with
      | zero=>change (0:K)+ -0=(if 0=E+1 then -1 else 0); simp; grind
      | succ k=>
        have q := g.entrance (Fin.castAdd (b+1) i) (ordinary_ne_hub i) k (by omega)
        change (0:K)+ -(if True then (A ⟨lowHub a b,Fin.castAdd (b+1) i,k⟩:K) else 0)=_
        rw [if_pos trivial,q]; by_cases t : k=E <;> simp [t,Ring.intCast_zero,Ring.intCast_one] <;> grind
    · rw [if_neg eq]
      cases k with
      | zero=>change (0:K)+ -0=0; grind
      | succ k=>
        have mj : a+1≤(Fin.natAdd a j).val := by
          have z : j.val≠0 := fun x=>eq (Fin.ext x); change a+1≤a+j.val; omega
        have q := g.marked (Fin.natAdd a j) (Fin.castAdd (b+1) i)
          (fun e=>eq ((complement_hub_iff j).mp e)) (ordinary_ne_hub i) (.inl mj) k (by omega)
        rw [if_neg (fun x=>ne x.1.symm)] at q
        change (0:K)+ -(if True then (A ⟨Fin.natAdd a j,Fin.castAdd (b+1) i,k⟩:K) else 0)=0
        rw [if_pos trivial,q,Ring.intCast_zero]; grind
  · rw [block_rl]
    have ne := castAdd_ne_natAdd j i
    unfold logicalPresentation sub add neg I identity
    rw [if_neg ne.symm]
    change (0:K)+ -(fullAdj A (Fin.castAdd (b+1) j) (Fin.natAdd a i) k)=_
    unfold hubRow lowBorder
    by_cases eq : i=0
    · subst i; rw [if_pos rfl]
      cases k with
      | zero=>change (0:K)+ -0=(if 0=E+1 then -1 else 0); simp; grind
      | succ k=>
        have q := g.exit (Fin.castAdd (b+1) j) (ordinary_ne_hub j) k (by omega)
        have od := g.ordinary (Fin.castAdd (b+1) j) (by change j.val<a+1; have := j.isLt; omega)
        rw [od] at q
        have q' : A ⟨Fin.castAdd (b+1) j,lowHub a b,k⟩=(if k=E then 1 else 0) := q
        change (0:K)+ -(if True then (A ⟨Fin.castAdd (b+1) j,lowHub a b,k⟩:K) else 0)=_
        rw [if_pos trivial,q']; by_cases t : k=E <;> simp [t,Ring.intCast_zero,Ring.intCast_one] <;> grind
    · rw [if_neg eq]
      cases k with
      | zero=>change (0:K)+ -0=0; grind
      | succ k=>
        have mi : a+1≤(Fin.natAdd a i).val := by
          have z : i.val≠0 := fun x=>eq (Fin.ext x); change a+1≤a+i.val; omega
        have q := g.marked (Fin.castAdd (b+1) j) (Fin.natAdd a i)
          (ordinary_ne_hub j) (fun e=>eq ((complement_hub_iff i).mp e)) (.inr mi) k (by omega)
        rw [if_neg (fun x=>ne x.1)] at q
        change (0:K)+ -(if True then (A ⟨Fin.castAdd (b+1) j,Fin.natAdd a i,k⟩:K) else 0)=0
        rw [if_pos trivial,q,Ring.intCast_zero]; grind
  · rw [block_rr]; rfl

/-- Complementary block jets agree off the actual hub diagonal. This
includes the entrance and exit streams of all extracted spectators. -/
theorem CappedJet.complement_off {A B : Counts (a+(b+1))} {D : Fin (a+(b+1))→Nat} {E N : Nat}
    (g : CappedJet (a+1) (lowHub a b) D E N A) (f : CappedJet (a+1) (lowHub a b) D E N B) :
    ∀ i j k,k<N→(i≠0∨j≠0)→complement (K:=K) A i j k=complement B i j k := by
  intro i j k small away
  unfold complement logicalPresentation sub add neg
  cases k with
  | zero=>rfl
  | succ k=>
    have out : a+1≤(Fin.natAdd a j).val ∨ a+1≤(Fin.natAdd a i).val ∨
        Fin.natAdd a j=lowHub a b ∨ Fin.natAdd a i=lowHub a b := by
      by_cases q : j=0
      · exact Or.inr (Or.inr (Or.inl ((complement_hub_iff j).mpr q)))
      · left; have z : j.val≠0 := fun x=>q (Fin.ext x); change a+1≤a+j.val; omega
    have no : Fin.natAdd a j≠lowHub a b ∨ Fin.natAdd a i≠lowHub a b := by
      rcases away with s|t
      · exact Or.inr (fun q=>s ((complement_hub_iff i).mp q))
      · exact Or.inl (fun q=>t ((complement_hub_iff j).mp q))
    have e := g.common_off f (Fin.natAdd a j) (Fin.natAdd a i) k (by omega) out no
    change I (Fin.natAdd a i) (Fin.natAdd a j) (k+1)+ -(if True then (A ⟨_,_,k⟩:K) else 0)=
      I (Fin.natAdd a i) (Fin.natAdd a j) (k+1)+ -(if True then (B ⟨_,_,k⟩:K) else 0)
    rw [if_pos trivial,if_pos trivial,e]

#print axioms CappedJet.block_prefix
#print axioms CappedJet.complement_off
end SFTDimension.MarkedBorder

namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open SeriesBlockComparison (block sum_blocks principalDelete)
open HubChart
attribute [local instance] Semiring.natCast Ring.intCast
variable {a b : Nat}

/-- The actual analytic ordinary adjacency is integral. -/
theorem ordinaryAdj_integral (A : Counts (a+(b+1))) (i j : Fin a) :
    Integral (ordinaryAdj (K:=Rat) A i j) := by
  intro k; cases k with
  | zero=>exact ⟨0,by rfl⟩
  | succ k=>exact ⟨A ⟨Fin.castAdd (b+1) j,Fin.castAdd (b+1) i,k⟩,rfl⟩

/-- The retained uniform unit entrance is integral with mass at most
one. This bound does not depend on the old rank or precision. -/
theorem lowBorder_integral (E : Nat) (i : Fin a) : Integral (lowBorder (K:=Rat) E i) := by
  intro k; by_cases q : k=E+1
  · exact ⟨-1,by simp [lowBorder,q]⟩
  · exact ⟨0,by simp [lowBorder,q]⟩

theorem lowBorder_bound {r : Rat} (rp : 0≤r) (r1 : r≤1) (E : Nat) (i : Fin a) (n : Nat) :
    mass r (lowBorder (K:=Rat) E i) n≤1 := by
  have eq : lowBorder (K:=Rat) E i=(fun k=>-(if k=E+1 then (1:Rat) else 0)) := by
    funext k; by_cases q : k=E+1 <;> simp [lowBorder,q] <;> grind
  rw [eq,RankFreeEntryDet.mass_neg]
  exact IsPreorder.le_trans _ _ _ (mass_one_monomial rp (E+1) n)
    (by simpa only [pow_zero] using StableTrackingNorm.power_antitone r rp r1 (Nat.zero_le (E+1)))

/-- For two actual capped jets with the same inventory and protected
hub, produce the exact LowModels struct rather than assuming it.
The ordinary delay/bounds and the determinant and based-word invariants
are substantive graph inputs. -/
def CappedJet.lowModels {A B : Counts (a+(b+1))} {D : Fin (a+(b+1))→Nat} {E N H : Nat}
    {s r Mass : Rat} (g : CappedJet (a+1) (lowHub a b) D E N A)
    (f : CappedJet (a+1) (lowHub a b) D E N B) (depth : 0<N)
    (rp : 0≤r) (r1 : r≤1)
    (boundA : NormBound s Mass (ordinaryAdj A)) (boundB : NormBound s Mass (ordinaryAdj B))
    (deepA : AnalyticMatrix.Delayed H (ordinaryAdj (K:=Rat) A))
    (deepB : AnalyticMatrix.Delayed H (ordinaryAdj (K:=Rat) B))
    (detEq : ∀ n,n<N→det (logicalPresentation (K:=Rat) A) n=det (logicalPresentation B) n)
    (delEq : ∀ n,n<N→det (principalDelete (d:=a+b) (logicalPresentation (K:=Rat) A) (lowHub a b)) n=
      det (principalDelete (d:=a+b) (logicalPresentation B) (lowHub a b)) n) :
    LowModels a b H N s r Mass 1 (logicalPresentation A) (logicalPresentation B) where
  A := ordinaryAdj A
  B := ordinaryAdj B
  hub := 0
  u := lowBorder E
  x := lowBorder E
  W₁ := complement A
  W₂ := complement B
  depth := depth
  boundA := boundA
  boundB := boundB
  deepA := deepA
  deepB := deepB
  intA := ordinaryAdj_integral A
  intB := ordinaryAdj_integral B
  intU := lowBorder_integral E
  boundU := lowBorder_bound rp r1 E
  normalized := logicalPresentation_normalized B
  off := g.complement_off f
  model₁ := g.block_prefix
  model₂ := f.block_prefix
  determinant := detEq
  deleted := delEq

#print axioms CappedJet.lowModels
end SFTDimension.MarkedBorder

namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeEntryDet (sum_nonneg)
open SeriesBlockComparison (sum_blocks)
attribute [local instance] Semiring.natCast Ring.intCast
variable {a b h n E t H : Nat}
variable {A B : Counts (a+(b+1))} {D : Fin (a+(b+1))→Nat}

private def mkState (A : Counts (a+(b+1))) (ga : Good A) (fa : IsolateShort.FiniteTable A) : State (a+1) :=
    ⟨a+(b+1),by omega,A,ga,fa⟩
private theorem state_hub (ga : Good A) (fa : IsolateShort.FiniteTable A) :
    (mkState A ga fa).hub (Fin.last a)=lowHub a b := rfl

/-- The actual old ordinary core has a radius-s bound independent of
extraction depth and precision. This is obtained at discount u=1,
not by a later estimate on the smaller analytic radius. -/
theorem ordinaryAdj_large_bound (ga : Good A) (fa : IsolateShort.FiniteTable A)
    (g : CoreExtract.Mark (mkState A ga fa) (Fin.last a) D h n E t)
    (clr : Cleared (Fin.last a) (mkState A ga fa) h)
    (pres : ∀j : Edge (a+(b+1)),j.src≠lowHub a b→j.dst≠lowHub a b→B j=A j)
    (s M Mass : Rat) (sp : 0<s) (s1 : s≤1) (mp : 0≤Mass)
    (budget : M≤s^(2*(E+1))*Mass)
    (ret : FirstMassBound A (lowHub a b) s M) : NormBound s Mass (ordinaryAdj B) := by
  have budget' : (1:Rat)^(h+1)*M≤s^(2*(E+1))*Mass := by rw [one_pow,Rat.one_mul]; exact budget
  have z := g.old_adj_col_bound clr s 1 M Mass sp s1 (by decide) (by decide) mp budget' ret
  rw [Rat.mul_one] at z
  intro k i
  have all := z k (Fin.castAdd (b+1) i)
  change sum (a+(b+1)) (fun j=>mass s (CoreExtract.oldAdj (K:=Rat) (mkState A ga fa) (Fin.last a) j (Fin.castAdd (b+1) i)) k)≤Mass at all
  rw [sum_blocks] at all
  have eq (j : Fin a) : CoreExtract.oldAdj (K:=Rat) (mkState A ga fa) (Fin.last a)
      (Fin.castAdd (b+1) j) (Fin.castAdd (b+1) i)=ordinaryAdj B i j := by
    funext l; cases l with
    | zero=>rfl
    | succ l=>
      have ne1 := ordinary_ne_hub (b:=b) j
      have ne2 := ordinary_ne_hub (b:=b) i
      have q : CoreExtract.OldEdge (mkState A ga fa) (Fin.last a) ⟨Fin.castAdd (b+1) j,Fin.castAdd (b+1) i,l⟩ := by
        refine ⟨⟨ne1,ne2⟩,?_,?_⟩
        · change j.val<a+1; have := j.isLt; omega
        · change i.val<a+1; have := i.isLt; omega
      change (if CoreExtract.OldEdge (mkState A ga fa) (Fin.last a) _ then (A ⟨_,_,l⟩:Rat) else 0)=
        (if True then (B ⟨_,_,l⟩:Rat) else 0)
      rw [if_pos q,if_pos trivial,pres _ ne1 ne2]
  simp only [eq] at all
  have rest := sum_nonneg (fun j : Fin (b+1)=>mass s (CoreExtract.oldAdj (K:=Rat) (mkState A ga fa) (Fin.last a)
      (Fin.natAdd a j) (Fin.castAdd (b+1) i)) k) (fun j=>mass_nonneg (show 0≤s by grind) _ _)
  exact IsPreorder.le_trans _ _ _ (by grind) all

/-- Actual ordinary clearing is preserved through the capped border
operations, because those operations fix every nonhub table entry. -/
theorem ordinaryAdj_delay (ga : Good A) (fa : IsolateShort.FiniteTable A)
    (clr : Cleared (Fin.last a) (mkState A ga fa) H)
    (pres : ∀j : Edge (a+(b+1)),j.src≠lowHub a b→j.dst≠lowHub a b→B j=A j) :
    AnalyticMatrix.Delayed H (ordinaryAdj (K:=Rat) B) := by
  intro i j k small
  cases k with
  | zero=>rfl
  | succ k=>
    have z := clr ⟨j.castSucc,i.castSucc,k⟩ ⟨by intro e; have t := congrArg Fin.val e; change j.val=a at t; have := j.isLt; omega,
      by intro e; have t := congrArg Fin.val e; change i.val=a at t; have := i.isLt; omega⟩ (by change k<H; omega)
    change A ⟨Fin.castAdd (b+1) j,Fin.castAdd (b+1) i,k⟩=0 at z
    change (if True then (B ⟨Fin.castAdd (b+1) j,Fin.castAdd (b+1) i,k⟩:Rat) else 0)=0
    rw [if_pos trivial,pres _ (ordinary_ne_hub j) (ordinary_ne_hub i),z,Ring.intCast_zero]

#print axioms ordinaryAdj_large_bound
#print axioms ordinaryAdj_delay
end SFTDimension.MarkedBorder
