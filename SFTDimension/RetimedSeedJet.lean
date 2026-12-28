import SFTDimension.RetimedSeedProfile
import SFTDimension.CappedCommonModel

/-! Capped jets with independently selected phase-corrected seed tags. -/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule
open ReturnPathMass hiding Path
variable {d c h n E t : Nat} {A : Counts d} {o : Fin d} {D W : Fin d→Nat}

/-- Reflected capped drainage, including a witness that does not read
across a hub interval in addition to the itinerary and diagonal action. -/
theorem capped_exit_drain_interval (good : Good A) (fin : IsolateShort.FiniteTable A)
    (L e : Fin d→Nat) (H : Nat) (bound : ∀j,L j≤H)
    (has : ∀j,j≠o→0<A ⟨j,o,e j⟩) :
    ∃ B, Retiming.Passage o A B ∧ IsolateShort.FiniteTable B ∧
      (∀ j, Exit o L j→B j=(if j.extra=e j.src then 1 else 0)) ∧
      (∀ j, ¬Exit o L j→A j≤B j) ∧
      (∀ j : Edge d,j.dst≠o→B j=A j) ∧
      (∃ f : Conj A B,Retiming.Keeps o f ∧ Retiming.IntervalLocal o f) := by
  obtain ⟨C,rt,p,hf,z,lo,fixed⟩ := capped_entry_drain (o:=o) (A:=transpose A)
    (fun j=>good j.rev) (RestrictedDrain.finite_transpose fin) L e H bound (by
      intro j ne; exact has j ne)
  let B := transpose C
  have bf := RestrictedDrain.finite_transpose hf
  obtain ⟨f,hf,lf⟩ := rt.interval o (fun _ x=>x.2.1)
  obtain ⟨m,hm⟩ := RestrictedDrain.finite_bounded fin
  obtain ⟨n,hn⟩ := RestrictedDrain.finite_bounded bf
  refine ⟨B,p.backwards (B:=B) ⟨m,hm⟩,bf,?_,?_,?_,?_⟩
  · intro j h; exact z j.rev h
  · intro j h; exact lo j.rev h
  · intro j h; exact fixed j.rev h
  · exact ⟨Retiming.backwards hm hn f,hf.backwards hm hn,lf.backwards hf hm hn⟩

/-- Actual simultaneous capped preparation of both borders of a marked
chart. Keep one uniform entrance and one duration-affine seed exit at
*every* nonhub vertex. The nonhub deletion is unchanged. The remaining
short border multiplicities vanish regardless of what the input was.
The original unit connectors are available at these exact tags. -/
theorem SeedProfile.capped_two_border (good : Good A) (fin : IsolateShort.FiniteTable A)
    (g : SeedProfile c o D W h n E t A)
    (I O : Fin d→Nat) (HI HO : Nat)
    (bi : ∀j,I j≤HI) (bo : ∀j,O j≤HO)
    (li : ∀j,E<I j) (lo : ∀j,E+W j<O j) :
    ∃ B, Retiming.Passage o A B ∧
      IsolateShort.FiniteTable B ∧ Good B ∧
      (∀ j, Entry o I j→B j=(if j.extra=E then 1 else 0)) ∧
      (∀ j, Exit o O j→B j=(if j.extra=E+W j.src then 1 else 0)) ∧
      (∀ j : Edge d,j.src≠o→j.dst≠o→B j=A j) ∧
      (∀ j,¬Entry o I j→¬Exit o O j→A j≤B j) ∧
      (∀ j,j≠o→B ⟨o,j,E⟩=1 ∧ B ⟨j,o,E+W j⟩=1) ∧
      (∃ f : Conj A B,Retiming.Keeps o f ∧ Retiming.IntervalLocal o f) := by
  obtain ⟨C,p,fc,out,lC,fixC,f,hf,lf⟩ := capped_exit_drain_interval (o:=o) good fin O
    (fun j=>E+W j) HO bo (by
      intro j ne; have x := (g.connectors j ne 0 (Nat.zero_le _)).2
      simpa only [Nat.add_zero] using x)
  obtain ⟨B,rt,k,fb,inn,lB,fixB⟩ := capped_entry_drain (o:=o) p.good fc I
    (fun _=>E) HI bi (by
      intro j ne; rw [fixC _ ne]
      have x := (g.connectors j ne 0 (Nat.zero_le _)).1
      simpa only [Nat.add_zero] using x)
  have bout : ∀ j, Exit o O j→B j=(if j.extra=E+W j.src then 1 else 0) := by
    intro j q; rw [fixB j q.2.1,out j q]
  refine ⟨B,p.trans k,fb,k.good,inn,bout,?_,?_,?_,?_⟩
  · intro j hs ht; rw [fixB j hs,fixC j ht]
  · intro j hs ht; exact Int.le_trans (lC j ht) (lB j hs)
  · intro j ne
    have e := inn ⟨o,j,E⟩ ⟨rfl,ne,li j⟩
    have f := bout ⟨j,o,E+W j⟩ ⟨rfl,ne,lo j⟩
    exact ⟨by simpa only [if_pos rfl] using e,by simpa only [if_pos rfl] using f⟩
  · obtain ⟨z,hz,lz⟩ := rt.interval o (fun _ x=>x.2.1)
    exact ⟨f.thenIso z,hf.thenIso hz,lf.thenIso hf lz⟩

#print axioms SeedProfile.capped_two_border
end SFTDimension.MarkedBorder

namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {d c : Nat} {o : Fin d} {D W : Fin d→Nat} {A : Counts d}

/-- The actual precision assertions needed to form the low comparison
model. Short borders are common single letters, not absent borders.
The only free entries in the jet are the ordinary square excluding
the hub, and one scalar hub entry. -/
structure SeedJet (c : Nat) (o : Fin d) (D W : Fin d→Nat) (E N : Nat) (A : Counts d) : Prop where
  ordinary : ∀ j,j.val<c→W j=0
  entrance : ∀ j,j≠o→∀ k,k<N→A ⟨o,j,k⟩=(if k=E then 1 else 0)
  exit : ∀ j,j≠o→∀ k,k<N→A ⟨j,o,k⟩=(if k=E+W j then 1 else 0)
  marked : ∀ i j : Fin d,i≠o→j≠o→(c≤i.val∨c≤j.val)→∀ k,k<N→
    A ⟨i,j,k⟩=(if i=j ∧ k+1=D i then 1 else 0)

/-- Exact actual finite jet from capped preparation, with N arbitrary
and precision budget chosen later than the short-cycle extraction h. -/
theorem seed_actual_jet {c h n E t N : Nat} {X : State c} {v : Fin c} {D W : Fin X.rank→Nat}
    {B : Counts X.rank} (g : SeedProfile c (X.hub v) D W h n E t X.table)
    (I O : Fin X.rank→Nat) (nN : N≤n) (iN : ∀j,N≤I j) (oN : ∀j,N≤O j)
    (bIn : ∀ j, Entry (X.hub v) I j→B j=(if j.extra=E then 1 else 0))
    (bOut : ∀ j, Exit (X.hub v) O j→B j=(if j.extra=E+W j.src then 1 else 0))
    (deleted : ∀ j : Edge X.rank,j.src≠X.hub v→j.dst≠X.hub v→B j=X.table j) :
    SeedJet c (X.hub v) D W E N B where
  ordinary := fun j q=>(g.ordinary j q).2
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

/-- Equal profile and actual capped jets force agreement off the old
ordinary square and the hub diagonal. This is purely coefficientwise
and does not rely on the original shifts being conjugate. -/
theorem SeedJet.common_off {A B : Counts d} {E N : Nat}
    (a : SeedJet c o D W E N A) (b : SeedJet c o D W E N B)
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

#print axioms seed_actual_jet
#print axioms SeedJet.common_off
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
theorem SeedJet.block_prefix {A : Counts (a+(b+1))} {D W : Fin (a+(b+1))→Nat} {E N : Nat}
    (g : SeedJet (a+1) (lowHub a b) D W E N A) :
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
theorem SeedJet.complement_off {A B : Counts (a+(b+1))} {D W : Fin (a+(b+1))→Nat} {E N : Nat}
    (g : SeedJet (a+1) (lowHub a b) D W E N A) (f : SeedJet (a+1) (lowHub a b) D W E N B) :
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

#print axioms SeedJet.block_prefix
#print axioms SeedJet.complement_off
end SFTDimension.MarkedBorder

namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open SeriesBlockComparison (block sum_blocks principalDelete)
open HubChart
attribute [local instance] Semiring.natCast Ring.intCast
variable {a b : Nat}

/-- For two actual capped jets with the same inventory and protected
hub, produce the exact LowModels struct rather than assuming it.
The ordinary delay/bounds and the determinant and based-word invariants
are substantive graph inputs. -/
def SeedJet.lowModels {A B : Counts (a+(b+1))} {D W : Fin (a+(b+1))→Nat} {E N H : Nat}
    {s r Mass : Rat} (g : SeedJet (a+1) (lowHub a b) D W E N A)
    (f : SeedJet (a+1) (lowHub a b) D W E N B) (depth : 0<N)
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

#print axioms SeedJet.lowModels
end SFTDimension.MarkedBorder

