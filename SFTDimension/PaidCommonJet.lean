import SFTDimension.PreparedPaidBoard

/-! Paid identity ports are sterile: they inherit the source discount
and exit duration of their payer but have no principal loop. The old
jet model must distinguish seed and principal-loop profiles. -/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast

variable {d c : Nat} {o : Fin d} {seed loops : Fin d→Nat}

structure SeparatedJet (c : Nat) (o : Fin d) (seed loops : Fin d→Nat) (E N : Nat) (A : Counts d) : Prop where
  ordinary : ∀j,j.val<c→seed j=0
  entrance : ∀ j,j≠o→∀ k,k<N→A ⟨o,j,k⟩=(if k=E then 1 else 0)
  exit : ∀ j,j≠o→∀ k,k<N→A ⟨j,o,k⟩=(if k=E+seed j then 1 else 0)
  marked : ∀ i j : Fin d,i≠o→j≠o→(c≤i.val∨c≤j.val)→∀ k,k<N→
    A ⟨i,j,k⟩=(if i=j ∧ k+1=loops i then 1 else 0)

theorem SeparatedJet.common_off {A B : Counts d} {E N : Nat}
    (a : SeparatedJet c o seed loops E N A) (b : SeparatedJet c o seed loops E N B)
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

end SFTDimension.MarkedBorder

namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
variable {c E m N : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}

def loopProfile (o : Fin d) (D : Fin d→Nat) (m : Nat) (j : Fin (rank d m)) : Nat :=
  if j.val<d then D (copyOf o j) else 0

namespace Prepared
variable (P : Prepared X v D E m N)

/-- The actual new paid grid has the entire separated common jet. -/
theorem separated_jet : SeparatedJet c (srcHub (m:=m) (X.hub v))
    (weights (X.hub v) D) (loopProfile (X.hub v) D m) E N P.table := by
  let r := rank X.rank m
  let o := X.hub v
  have oldwt (j : Fin r) (h : j.val<X.rank) : weights o D j=D ⟨j.val,h⟩ := by
    have z := old_copy (m:=m) o ⟨j.val,h⟩
    exact congrArg D z
  have oldlp (j : Fin r) (h : j.val<X.rank) : loopProfile o D m j=D ⟨j.val,h⟩ := by
    unfold loopProfile
    rw [if_pos h]
    exact oldwt j h
  have hOld (j : Fin r) (h : j.val<X.rank) (ne : j≠srcHub o) : (⟨j.val,h⟩ : Fin X.rank)≠o :=
    fun z=>ne (Fin.ext (congrArg (fun z : Fin X.rank=>z.val) z))
  refine ⟨?_,?_,?_,?_⟩
  · intro j oj
    have h : j.val<X.rank := Nat.lt_of_lt_of_le oj X.core
    rw [oldwt j h]
    exact P.oldJet.ordinary _ oj
  · intro j ne k small
    by_cases h : j.val<X.rank
    · change P.table (incEdge (old_le X.rank m) ⟨o,⟨j.val,h⟩,k⟩)=_
      rw [P.old_nonloop _ (.inr (hOld j h ne))]
      exact P.oldJet.entrance _ (hOld j h ne) _ small
    · have g : X.rank≤j.val := by omega
      rw [P.fresh_target _ g]
      simp [g]
  · intro j ne k small
    by_cases h : j.val<X.rank
    · rw [oldwt j h]
      change P.table (incEdge (old_le X.rank m) ⟨⟨j.val,h⟩,o,k⟩)=_
      rw [P.old_nonloop _ (.inl (hOld j h ne))]
      exact P.oldJet.exit _ (hOld j h ne) _ small
    · have g : X.rank≤j.val := by omega
      rw [P.fresh_source _ g]
      unfold exitTable weights
      simp [g]
  · intro i j ni nj outside k small
    by_cases hi : i.val<X.rank
    · by_cases hj : j.val<X.rank
      · have ine := hOld i hi ni
        have jne := hOld j hj nj
        have oldOut : c≤(⟨i.val,hi⟩ : Fin X.rank).val ∨ c≤(⟨j.val,hj⟩ : Fin X.rank).val := outside
        have q := P.oldJet.marked _ _ ine jne oldOut k small
        rw [oldlp i hi]
        change P.table (incEdge (old_le X.rank m) ⟨⟨i.val,hi⟩,⟨j.val,hj⟩,k⟩)=_
        rw [P.old_nonloop _ (.inl ine)]
        have e : i=j ↔ (⟨i.val,hi⟩ : Fin X.rank)=⟨j.val,hj⟩ :=
          ⟨fun z=>Fin.ext (congrArg (fun z : Fin r=>z.val) z),fun z=>Fin.ext (congrArg (fun z : Fin X.rank=>z.val) z)⟩
        by_cases s : i=j
        · simp only [s,true_and] at q ⊢
          exact q
        · simp only [s,show ¬(⟨i.val,hi⟩ : Fin X.rank)=⟨j.val,hj⟩ from fun z=>s (e.mpr z),false_and,if_false] at q ⊢
          exact q
      · have g : X.rank≤j.val := by omega
        rw [P.fresh_target _ g]
        have ne : i≠j := by intro z; rw [←z] at hj; contradiction
        simp [ni,g,ne]
    · have g : X.rank≤i.val := by omega
      rw [P.fresh_source _ g]
      unfold exitTable loopProfile
      simp [g,nj,hi]

#print axioms SeparatedJet.common_off
#print axioms separated_jet
end Prepared
end SFTDimension.PrepaidPorts.Board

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
theorem SeparatedJet.block_prefix {A : Counts (a+(b+1))} {D loops : Fin (a+(b+1))→Nat} {E N : Nat}
    (g : SeparatedJet (a+1) (lowHub a b) D loops E N A) :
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
theorem SeparatedJet.complement_off {A B : Counts (a+(b+1))} {D loops : Fin (a+(b+1))→Nat} {E N : Nat}
    (g : SeparatedJet (a+1) (lowHub a b) D loops E N A) (f : SeparatedJet (a+1) (lowHub a b) D loops E N B) :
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

#print axioms SeparatedJet.block_prefix
#print axioms SeparatedJet.complement_off
end SFTDimension.MarkedBorder
