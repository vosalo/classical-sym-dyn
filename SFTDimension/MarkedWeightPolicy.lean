import SFTDimension.WeightedRadius

/-! The retained affine seeds are compatible with the weight algebra.
The two perturbation cutoffs, supply tags and coarse extraction scale
are selected in a noncircular order. -/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {c h n E t : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- The actual seed-retaining chart, before physical hub copies are
added, satisfies WA with any weights below the principal durations and
zero weights on the ordinary core. The nonconstant seed degree is
E+D(j)+1, while analytic weight w(j)≤D(j); the supplier seed therefore
has a fixed excess E. -/
theorem capped_reference_filtered {B : Counts X.rank} (g : CoreExtract.Mark X v D h n E t)
    (hn : h≤n) (w : Fin X.rank→Nat) (oldw : ∀j,j.val<c→w j=0) (wd : ∀j,w j≤D j)
    (O : Fin X.rank→Nat) (lo : ∀j,E+D j<O j)
    (bOut : ∀ j,Exit (X.hub v) O j→B j=(if j.extra=E+D j.src then 1 else 0))
    (deleted : ∀ j : Edge X.rank,j.src≠X.hub v→j.dst≠X.hub v→B j=X.table j) :
    WA w (sub AnalyticMatrix.I (fun i j=>fullAdj (K:=K) B j i)) := by
  intro i j k small
  have ne : i≠j := fun e=>by subst i; omega
  have wh (j : Fin X.rank) : w j≤h := Nat.le_trans (wd j) (g.duration_le j)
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

/-- Select the fine marked cutoff after h, then both affine border depths
independently. The old tail constraint is intentionally not here: h is
chosen from that budget before selecting n or any chart. The target
source weights can later be any w(j)≤D(j)≤h. -/
theorem choose_scaled_depths (arch : Arch K)
    (s u M b e y : K) (sp : 0<s) (_hs : s≤1) (up : 0<u) (hu : u<1)
    (mp : 0≤M) (bp : 0<b) (ep : 0<e) (yp : 0<y)
    (E h Nmin Hmin : Nat) :
    ∃ n I₀ I₁ O₀ O₁ : Nat, h≤n ∧ Nmin≤n ∧
      u^(n+1)*M≤s^(2*(E+1)+h)*(b*(s*u)^h) ∧
      E<I₀ ∧ E<O₀ ∧ Hmin≤I₀ ∧ Hmin≤O₀ ∧ 1≤O₁ ∧
      (∀ D : Nat,u^(I₀+I₁*D+1)*M≤s^(E+D+1)*e) ∧
      (∀ D : Nat,u^(O₀+O₁*D+1)*M≤s^(E+1)*(y*(s*u)^D)) := by
  have rpos : 0<s*u := OrderedRing.mul_pos sp up
  have posPow (x : K) (xp : 0<x) (k : Nat) : 0<x^k := by
    induction k with
    | zero=>rw [pow_zero]; exact OrderedRing.zero_lt_one
    | succ k ih=>rw [pow_succ]; exact OrderedRing.mul_pos ih xp
  obtain ⟨n,ln,bn⟩ := AnalyticSpareBounds.choose_split arch (show 0≤u by grind) hu mp
    (OrderedRing.mul_pos (posPow s sp (2*(E+1)+h)) (OrderedRing.mul_pos bp (posPow (s*u) rpos h))) (max h Nmin)
  have bn' : u^(n+1)*M≤s^(2*(E+1)+h)*(b*(s*u)^h) := by
    have z := OrderedRing.mul_le_mul_of_nonneg_right
      (AnalyticSpareBounds.pow_antitone (show 0≤u by grind) (show u≤1 by grind) (Nat.le_succ n)) mp
    grind
  obtain ⟨I₀,I₁,Imin,Ipos,IN⟩ := affine_entrance_depth arch s u M e sp (by grind) hu mp ep
    (E+1) 1 (max (E+1) Hmin) 0
  obtain ⟨O₀,O₁,Omin,Opos,ON⟩ := affine_entrance_depth arch (s*u) u M (s^(E+1)*y)
    rpos (by grind) hu mp (OrderedRing.mul_pos (posPow s sp (E+1)) yp) 0 1 (max (E+1) Hmin) 1
  refine ⟨n,I₀,I₁,O₀,O₁,Nat.le_trans (Nat.le_max_left _ _) ln,Nat.le_trans (Nat.le_max_right _ _) ln,
    bn',by omega,by omega,by omega,by omega,Opos,?_,?_⟩
  · intro D; have z := IN D; simpa only [one_mul,show E+1+D=E+D+1 by omega] using z
  · intro D; have z := ON D; simp only [Nat.zero_add,Nat.one_mul] at z; grind

#print axioms capped_reference_filtered
#print axioms choose_scaled_depths
end SFTDimension.MarkedBorder

namespace SFTDimension.CoreExtract
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {c h n E t : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

private theorem append_sum (l k : List K) : (l++k).sum=l.sum+k.sum := by
  induction l with
  | nil=>simp; grind
  | cons a l ih=>simp only [List.cons_append,List.sum_cons,ih]; grind
private theorem sum_fins (d : Nat) (f : Fin d→K) : sum d f=((List.finRange d).map f).sum := by
  induction d with
  | zero=>rfl
  | succ d ih=>
    rw [IntegralRounding.sum,ih,List.finRange_succ_last,List.map_append,List.map_map,append_sum]
    rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Semiring.add_zero]
    rfl

private theorem filter_sum {α : Type} (P : α→Bool) (L : List α) (f : α→K) :
    ((L.filter P).map f).sum=(L.map fun j=>if P j then f j else 0).sum := by
  induction L with
  | nil=>rfl
  | cons a l ih=>
    cases q : P a <;> simp [q,ih] <;> grind

private theorem nd_range (m : Nat) : (List.finRange m).Nodup := by
  refine List.pairwise_iff_getElem.mpr ?_
  intro x y _ _ h e
  have := congrArg Fin.val e
  simp only [List.getElem_finRange, Fin.val_cast] at this
  omega

private theorem power_pos (s : K) (sp : 0<s) (n : Nat) : 0<s^n := by
  induction n with
  | zero => rw [pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih => rw [pow_succ]; exact OrderedRing.mul_pos ih sp

private theorem pow_mono {r s : K} (rp : 0≤r) (rs : r≤s) (k : Nat) : r^k≤s^k := by
  have sp := IsPreorder.le_trans _ _ _ rp rs
  induction k with
  | zero=>rw [pow_zero,pow_zero]; exact IsPreorder.le_refl _
  | succ k ih=>
    rw [pow_succ,pow_succ]
    exact IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_right ih rp)
      (OrderedRing.mul_le_mul_of_nonneg_left rs (power_nonneg sp k))

/-- The actual weight sum for w=D is bounded by the first-return mass,
with the hub supplying the single additional unit. The bound is fixed
before the extraction rank, the cutoff h, or the fine precision n. -/
theorem Mark.inventory_sum (g : Mark X v D h n E t) (r s M S : K)
    (rp : 0≤r) (rs : r≤s) (sp : 0<s) (budget : M≤s^(2*(E+1))*S)
    (ret : FullFirstMassBound X.table (X.hub v) s M) :
    sum X.rank (fun j=>r^D j)≤1+S := by
  let P := fun j : Fin X.rank=>decide (j≠X.hub v)
  let L := (List.finRange X.rank).filter P
  have nd : L.Nodup := (nd_range _).filter _
  have nh : ∀j∈L,j≠X.hub v := by
    intro j hj; simpa [P] using (List.mem_filter.mp hj).2
  have b := g.inventory_mass s M ret L nd nh
  have eq : ((L.map fun j=>s^D j).sum) = sum X.rank (fun j=>if j=X.hub v then 0 else s^D j) := by
    rw [show (L.map fun j=>s^D j).sum=((List.finRange X.rank).map fun j=>if P j then s^D j else 0).sum from filter_sum P _ _]
    rw [sum_fins]; apply congrArg List.sum; apply List.map_congr_left
    intro j hj; by_cases q : j=X.hub v <;> simp [P,q]
  rw [eq] at b
  have bound : sum X.rank (fun j=>if j=X.hub v then 0 else s^D j)≤S := by
    apply Classical.byContradiction
    intro ne
    have z := OrderedRing.mul_lt_mul_of_pos_left (show S<sum X.rank (fun j=>if j=X.hub v then 0 else s^D j) by grind)
      (power_pos s sp (2*(E+1)))
    grind
  have hd : D (X.hub v)=0 := g.ordinary _ v.isLt
  have e : (fun j=>s^D j)=(fun j=> (if j=X.hub v then 0 else s^D j)+(if j=X.hub v then 1 else 0)) := by
    funext j; by_cases q : j=X.hub v
    · subst j; simp [hd,pow_zero]; grind
    · simp [q]; grind
  have sb : sum X.rank (fun j=>s^D j)≤1+S := by
    rw [e,sum_add,sum_pick]; grind
  exact IsPreorder.le_trans _ _ _ (sum_mono (fun j=>pow_mono rp rs (D j))) sb

#print axioms Mark.inventory_sum
end SFTDimension.CoreExtract
