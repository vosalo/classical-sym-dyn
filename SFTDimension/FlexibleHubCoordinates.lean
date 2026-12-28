import SFTDimension.SharedHubMenuChart
import SFTDimension.PreparedPaidBoard

/-! Concrete common supplier chart with arbitrary old hub and marked
coordinates. No relabelling or preparation equality at the retained hub
row is inferred. All ports installed by the paid grid count as old
vertices, and hence receive the same entrance and seed rule. -/
namespace SFTDimension.HubChart.SharedPreparation
open Rectangle Rectangle.Positive SFTDimension.Supply
open SFTDimension.Rectangle.Retiming (FiniteTable)
open IntegralRounding (sum)
namespace Flexible
variable {n : Nat} (o : Fin n) (k : Nat)

abbrev rank := Canonical.rank n k
private theorem le_rank : n ≤ rank (n:=n) k := by unfold rank Canonical.rank; omega
abbrev hub : Fin (rank (n:=n) k) := Rectangle.inc (le_rank k) o

def L : CopyLayout (rank (n:=n) k) where
  old i := decide (i.val<n)
  project i := if i.val<n then i else hub o k
  retained := by intro i e; rw [if_pos (of_decide_eq_true e)]
  target := by intro i; split <;> simp [*, hub,Rectangle.inc,o.isLt]

def T : Twins (L o k) where
  a := Canonical.anchorA n k
  b := Canonical.anchorB n k
  distinct := by
    intro e
    have := congrArg Fin.val e
    change n+2=n+3 at this
    omega
  slots i := decide (n+4 ≤ i.val)
  new_a := by simp [L,Canonical.anchorA]
  new_b := by simp [L,Canonical.anchorB]
  new_slot := by intro i; simp [L]; omega
  no_a := by simp [Canonical.anchorA]
  no_b := by simp [Canonical.anchorB]
  common_target := by
    intro i e
    have z : n+4 ≤ i.val := of_decide_eq_true e
    simp [L,Canonical.anchorA,show ¬i.val<n by omega]; intro h; omega

def shape (m : Fin 4 → Fin n) (minj : Function.Injective m) (mne : ∀ i,m i≠o) : Shape (rank (n:=n) k) where
  L := L o k
  T := T o k
  hub := hub o k
  hub_old := by simp [L,hub,Rectangle.inc,o.isLt]
  only_hub := by intro i; simp [L]; omega
  s := Canonical.supplier n k
  r := Canonical.distributor n k
  distinct := by intro e; have := congrArg Fin.val e; change n=n+1 at this; omega
  s_new := by simp [L,Canonical.supplier]
  r_new := by simp [L,Canonical.distributor]
  s_not_slot := by simp [T,Canonical.supplier]
  r_not_slot := by simp [T,Canonical.distributor]
  s_a := by intro e; have := congrArg Fin.val e; change n=n+2 at this; omega
  s_b := by intro e; have := congrArg Fin.val e; change n=n+3 at this; omega
  r_a := by intro e; have := congrArg Fin.val e; change n+1=n+2 at this; omega
  r_b := by intro e; have := congrArg Fin.val e; change n+1=n+3 at this; omega
  marks i := Rectangle.inc (le_rank k) (m i)
  marks_inj := by intro i j e; exact minj (RankTiling.inc_inj _ e)
  marks_old := by intro i; simp [L,Rectangle.inc,(m i).isLt]
  marks_not_hub := by intro i e; exact mne i (RankTiling.inc_inj _ e)

def plan (m : Fin 4 → Fin n) (minj : Function.Injective m) (mne : ∀ i,m i≠o)
    (F : Family) (link ds ts hs : Nat)
    (entrance seed : Fin n → Nat) : Plan (rank (n:=n) k) where
  toShape := shape o k m minj mne
  F := F
  link := link
  distributorSeed := ds
  twinSeed := ts
  hubSeed := hs
  entrance := Canonical.liftTag n k entrance
  seed := Canonical.liftTag n k seed

theorem twinCount (m : Fin 4 → Fin n) (minj : Function.Injective m) (mne : ∀ i,m i≠o)
    (F : Family) (link ds ts hs : Nat) (entrance seed : Fin n → Nat) :
    (plan o k m minj mne F link ds ts hs entrance seed).twinCount = (k+2:Int) := by
  unfold Plan.twinCount
  change sum (rank (n:=n) k) (fun i =>
    if decide (i.val<n)=false ∧ i≠Canonical.supplier n k ∧ i≠Canonical.distributor n k then (1:Int) else 0) = _
  have t (i : Fin (rank (n:=n) k)) : (decide (i.val<n)=false ∧ i≠Canonical.supplier n k ∧ i≠Canonical.distributor n k) ↔ n+2≤i.val := by
    constructor
    · intro ⟨h,hs,hr⟩
      have x : ¬ i.val<n := by simpa using h
      have y : i.val≠n := fun z => hs (Fin.ext z)
      have z : i.val≠n+1 := fun z => hr (Fin.ext z)
      omega
    · intro h
      refine ⟨by simp; omega,?_,?_⟩
      · intro e; have q := congrArg Fin.val e; change i.val=n at q; omega
      · intro e; have q := congrArg Fin.val e; change i.val=n+1 at q; omega
  simp only [t]
  rw [Canonical.sum_tail]
  change ((n+4+k-(n+2):Nat):Int)=_
  omega

theorem budget_pad (m : Fin 4→Fin n) (minj : Function.Injective m) (mne : ∀ i,m i≠o)
    (F : Family) (link ds ts hs : Nat)
    (entrance seed : Fin n→Nat) {A : Counts n}
    (good : Good A) (finite : FiniteTable A)
    (loops : ∀ l, (if l+1≤F.D then (F.A (l+1):Int) else 0)+
      (if l=link then 1 else 0)+(if l=ds then 1 else 0)+(if l=ts then (k+2:Int) else 0)+
      (if l=hs then 1 else 0) ≤ A ⟨o,o,l⟩)
    (enoughEntr : ∀ j,j≠o → 0<A ⟨o,j,entrance j⟩)
    (enoughSeed : ∀ j,j≠o → 0<A ⟨j,o,seed j⟩) :
    (plan o k m minj mne F link ds ts hs entrance seed).Budget (RankTiling.pad A (rank (n:=n) k)) := by
  let P := plan o k m minj mne F link ds ts hs entrance seed
  have le : n ≤ rank (n:=n) k := le_rank _
  apply P.budget_of_menu (RankTiling.pad_good good)
  · obtain ⟨z,hz⟩ := finite
    exact ⟨z,fun x=>hz (RankTiling.untag x)⟩
  · intro j h
    change (decide (j.src.val<n)=false ∨ decide (j.dst.val<n)=false) at h
    unfold RankTiling.pad
    split
    next t => exact False.elim (h.elim (fun x=>by simp [t.1] at x) (fun x=>by simp [t.2] at x))
    next => rfl
  · intro l
    have e := twinCount o k m minj mne F link ds ts hs entrance seed
    change P.twinCount=(k+2:Int) at e
    rw [e]
    have eq : RankTiling.pad A (rank (n:=n) k) ⟨P.hub,P.hub,l⟩=A ⟨o,o,l⟩ := by exact RankTiling.pad_old A le ⟨o,o,l⟩
    rw [eq]
    exact loops l
  · intro j old ne
    change decide (j.val<n)=true at old
    have lt : j.val<n := of_decide_eq_true old
    let x : Fin n := ⟨j.val,lt⟩
    have eq : x≠o := fun h=>ne (Fin.ext (congrArg (fun z : Fin n=>z.val) h))
    have tag : P.entrance j=entrance x := by simp [P,plan,Canonical.liftTag,lt,x]
    rw [tag]
    exact Int.lt_of_lt_of_le (enoughEntr x eq) (Int.le_of_eq (RankTiling.pad_old A le _).symm)
  · intro j old ne
    change decide (j.val<n)=true at old
    have lt : j.val<n := of_decide_eq_true old
    let x : Fin n := ⟨j.val,lt⟩
    have eq : x≠o := fun h=>ne (Fin.ext (congrArg (fun z : Fin n=>z.val) h))
    have tag : P.seed j=seed x := by simp [P,plan,Canonical.liftTag,lt,x]
    rw [tag]
    exact Int.lt_of_lt_of_le (enoughSeed x eq) (Int.le_of_eq (RankTiling.pad_old A le _).symm)

theorem menu_budget (m : Fin 4→Fin n) (minj : Function.Injective m) (mne : ∀ i,m i≠o)
    (U : Family) (l : Nat) (f : Nat→Nat) {A : Counts n}
    (family : U.A=f) (separate : U.D<l)
    (link : 0<f l) (distributor : 0<f (l+1)) (twins : k+2≤f (l+2))
    (retained : 0<f (l+3)) (good : Good A) (finite : FiniteTable A)
    (menu : ∀ j,0<j→j≤l+3→(f j:Int)≤A ⟨o,o,j-1⟩)
    (entrance seed : Fin n→Nat)
    (ent : ∀ j,j≠o → 0<A ⟨o,j,entrance j⟩)
    (ex : ∀ j,j≠o → 0<A ⟨j,o,seed j⟩) :
    (plan o k m minj mne U (l-1) l (l+1) (l+2) entrance seed).Budget (RankTiling.pad A (rank (n:=n) k)) := by
  apply budget_pad o k m minj mne U (l-1) l (l+1) (l+2) entrance seed good finite _ ent ex
  intro j
  by_cases late : l+3<j+1
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega)]
    exact good _
  · have eq := menu (j+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at eq
    apply Int.le_trans _ eq
    rw [family]
    by_cases small : j+1≤U.D
    · rw [if_pos small,if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega)]
      omega
    · rw [if_neg small]
      by_cases a : j=l-1
      · have := show j+1=l by omega
        rw [if_pos a,if_neg (by omega),if_neg (by omega),if_neg (by omega),this]
        omega
      · rw [if_neg a]
        by_cases b : j=l
        · rw [if_pos b,if_neg (by omega),if_neg (by omega),b]
          omega
        · rw [if_neg b]
          by_cases c : j=l+1
          · rw [if_pos c,if_neg (by omega),c,show l+1+1=l+2 by omega]
            omega
          · rw [if_neg c]
            split
            · next e => rw [e,show l+2+1=l+3 by omega]; omega
            · omega

/-- Actual common supplier row, not just common algebraic moved D. -/
theorem common_supplier (P : Plan (rank (n:=n) k)) (A B : Counts (rank (n:=n) k)) :
    ∀ j : Edge (rank (n:=n) k),j.src=P.s→P.layout.table (P.assign A) j=P.layout.table (P.assign B) j :=
  P.layout.same P.same_sr

/-- The extra seed and exit offsets do not grow with old-board rank.
The hypothesis on weights concerns *actual old* and all appended chart
positions, not solely their projections. -/
theorem plan_seed_bound (m : Fin 4→Fin n) (minj : Function.Injective m) (mne : ∀ i,m i≠o)
    (U : Family) (l E : Nat) (D : Fin n→Nat) (w : Fin (rank (n:=n) k)→Nat)
    (old : ∀ i : Fin n,w (Rectangle.inc (le_rank k) i)=D i) :
    let P := plan o k m minj mne U (l-1) l (l+1) (l+2) (fun _=>E) (fun i=>E+D i)
    ∀ j,P.actualSeed j≤w j+max E (l+2) := by
  intro P j
  by_cases h : j.val<n
  · let i : Fin n := ⟨j.val,h⟩
    have eq : Rectangle.inc (le_rank k) i=j := rfl
    have z := old i
    rw [eq] at z
    simp only [Plan.actualSeed]
    have b : P.L.old j=true := by simp [P,plan,shape,L,h]
    rw [if_pos b]
    split
    · have he : P.hubSeed=l+2 := rfl
      rw [he]; omega
    · have he : P.seed j=E+D i := by simp [P,plan,Canonical.liftTag,h,i]
      rw [he]; omega
  · have b : P.L.old j≠true := by simp [P,plan,shape,L,h]
    unfold Plan.actualSeed
    rw [if_neg b]
    split
    · change l≤_; omega
    · change l+1≤_; omega

theorem plan_duration_bound (m : Fin 4→Fin n) (minj : Function.Injective m) (mne : ∀ i,m i≠o)
    (U : Family) (l E : Nat) (D : Fin n→Nat) :
    let P := plan o k m minj mne U (l-1) l (l+1) (l+2) (fun _=>E) (fun i=>E+D i)
    ∀ j,P.layout.duration j≤l+max E l+2 := by
  intro P j
  unfold Layout.duration Plan.layout Plan.actualExit
  dsimp only
  split
  · change l-1+l+2≤_; omega
  · have b : (P.L.project j).val<n := of_decide_eq_true (P.L.target j)
    have he : P.entrance (P.L.project j)=E := by
      change Canonical.liftTag n k (fun _=>E) (P.L.project j)=E
      simp [Canonical.liftTag,b]
    rw [he]
    change l-1+E+2≤_
    omega

#print axioms budget_pad
#print axioms menu_budget
#print axioms common_supplier
#print axioms plan_seed_bound
#print axioms plan_duration_bound
end Flexible
end SFTDimension.HubChart.SharedPreparation

namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open HubChart.SharedPreparation Supply
variable {c E m N : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
namespace Prepared
variable (P : Prepared X v D E m N)

/-- Supply chart on the actual paid board. All paid fresh vertices are
old for this chart. The loop lower menu is sufficient: the old sweep
may legitimately increase hub counts, and need not preserve equality
of a menu between two graphs. -/
theorem chart_budget (marks : Fin 4→Fin (rank X.rank m))
    (inj : Function.Injective marks) (ne : ∀i,marks i≠srcHub (m:=m) (X.hub v))
    (U : Family) (l : Nat) (f : Nat→Nat) (family : U.A=f) (separate : U.D<l)
    (link : 0<f l) (distributor : 0<f (l+1)) (twins : 7≤f (l+2))
    (retained : 0<f (l+3)) (cutoff : l+3≤2*E+1)
    (menu : ∀ j,0<j→j≤l+3→(f j:Int)≤X.table ⟨X.hub v,X.hub v,j-1⟩) :
    (Flexible.plan (srcHub (X.hub v)) 5 marks inj ne U (l-1) l (l+1) (l+2)
      (fun _=>E) (fun j=>E+weights (m:=m) (X.hub v) D j)).Budget
      (RankTiling.pad P.table (Canonical.rank (rank X.rank m) 5)) := by
  apply Flexible.menu_budget _ _ _ _ _ U l f family separate link distributor twins retained
    P.targetGood (finite_of_isolate P.targetFinite)
  · intro j pos small
    exact Int.le_trans (menu j pos small) (P.menu_retained (j-1) (by omega))
  · intro j h
    change 0<P.table ⟨srcHub (X.hub v),j,E⟩
    rw [(P.connector_exact j h).1]
    omega
  · intro j h
    change 0<P.table ⟨j,srcHub (X.hub v),E+weights (m:=m) (X.hub v) D j⟩
    rw [(P.connector_exact j h).2]
    omega

#print axioms chart_budget
end Prepared
end SFTDimension.PrepaidPorts.Board
