import SFTDimension.SharedHubPreparation
import SFTDimension.RankTiling

/-!
A concrete board with n old positions and k active spare slots uses
exactly k+4 new copies (supplier, distributor, two anchors and k
twins). The hub loop payment counts only these copies, independently
of how many extracted-cycle vertices have been added to the old graph.
-/
namespace SFTDimension.HubChart.SharedPreparation
open Rectangle Rectangle.Positive SFTDimension.Supply
open SFTDimension.Rectangle.Retiming (FiniteTable)
open IntegralRounding (sum)

namespace Canonical
variable (n k : Nat)

abbrev rank (n k : Nat) := n+4+k

def hub : Fin (rank n k) := ⟨0,by unfold rank; omega⟩
def supplier : Fin (rank n k) := ⟨n,by unfold rank; omega⟩
def distributor : Fin (rank n k) := ⟨n+1,by unfold rank; omega⟩
def anchorA : Fin (rank n k) := ⟨n+2,by unfold rank; omega⟩
def anchorB : Fin (rank n k) := ⟨n+3,by unfold rank; omega⟩

def marks (hn : 5 ≤ n) (i : Fin 4) : Fin (rank n k) := ⟨i.val+1,by
  unfold rank
  have := i.isLt
  omega⟩

def L (hn : 5 ≤ n) : CopyLayout (rank n k) where
  old i := decide (i.val<n)
  project i := if i.val<n then i else hub n k
  retained := by
    intro i e
    rw [if_pos (of_decide_eq_true e)]
  target := by
    intro i
    split
    · simp [*]
    · simp [hub]; omega

def T (hn : 5 ≤ n) : Twins (L n k hn) where
  a := anchorA n k
  b := anchorB n k
  distinct := by
    intro e
    have := congrArg Fin.val e
    change n+2=n+3 at this
    omega
  slots i := decide (n+4 ≤ i.val)
  new_a := by simp [L,anchorA]
  new_b := by simp [L,anchorB]
  new_slot := by
    intro i
    simp [L]
    omega
  no_a := by simp [anchorA]
  no_b := by simp [anchorB]
  common_target := by
    intro i e
    have z : n+4 ≤ i.val := of_decide_eq_true e
    simp [L,anchorA,show ¬i.val<n by omega]; intro h; omega

/-- Cast of Fin.val suffices for all disjointness and marked-index checks. -/
def shape (hn : 5 ≤ n) : Shape (rank n k) where
  L := L n k hn
  T := T n k hn
  hub := hub n k
  hub_old := by simp [L,hub]; omega
  only_hub := by intro i; simp [L]; omega
  s := supplier n k
  r := distributor n k
  distinct := by intro e; have := congrArg Fin.val e; change n=n+1 at this; omega
  s_new := by simp [L,supplier]
  r_new := by simp [L,distributor]
  s_not_slot := by simp [T,supplier]
  r_not_slot := by simp [T,distributor]
  s_a := by intro e; have := congrArg Fin.val e; change n=n+2 at this; omega
  s_b := by intro e; have := congrArg Fin.val e; change n=n+3 at this; omega
  r_a := by intro e; have := congrArg Fin.val e; change n+1=n+2 at this; omega
  r_b := by intro e; have := congrArg Fin.val e; change n+1=n+3 at this; omega
  marks := marks n k hn
  marks_inj := by
    intro i j e
    have he := congrArg Fin.val e
    change i.val+1=j.val+1 at he
    exact Fin.ext (by omega)
  marks_old := by intro i; simp [L,marks]; have := i.isLt; omega
  marks_not_hub := by
    intro i e
    have he := congrArg Fin.val e
    change i.val+1=0 at he
    omega

/-- Parameters on the old rank extend trivially to new coordinates. -/
def liftTag (a : Fin n → Nat) (i : Fin (rank n k)) : Nat :=
  if h : i.val<n then a ⟨i.val,h⟩ else 0

def plan (hn : 5 ≤ n) (F : Family) (link ds ts hs : Nat)
    (entrance seed : Fin n → Nat) : Plan (rank n k) where
  toShape := shape n k hn
  F := F
  link := link
  distributorSeed := ds
  twinSeed := ts
  hubSeed := hs
  entrance := liftTag n k entrance
  seed := liftTag n k seed

theorem sum_tail (m a : Nat) :
    sum m (fun i => if a ≤ i.val then (1:Int) else 0) = ((m-a : Nat):Int) := by
  induction m with
  | zero => simp [IntegralRounding.sum]
  | succ m ih =>
    rw [IntegralRounding.sum]
    change sum m (fun i => if a ≤ i.val then (1:Int) else 0) +
      (if a ≤ m then 1 else 0) = (((m+1)-a:Nat):Int)
    rw [ih]
    split <;> omega

theorem is_twin_iff (hn : 5 ≤ n) (i : Fin (rank n k)) :
    ((L n k hn).old i=false ∧ i≠supplier n k ∧ i≠distributor n k) ↔ n+2 ≤ i.val := by
  change (decide (i.val<n)=false ∧ i≠supplier n k ∧ i≠distributor n k) ↔ _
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

theorem twinCount (hn : 5 ≤ n) (F : Family) (link ds ts hs : Nat) (entrance seed : Fin n → Nat) :
    (plan n k hn F link ds ts hs entrance seed).twinCount = (k+2:Int) := by
  unfold Plan.twinCount
  change sum (rank n k) (fun i =>
    if (L n k hn).old i=false ∧ i≠supplier n k ∧ i≠distributor n k then (1:Int) else 0) = _
  simp only [is_twin_iff n k hn]
  rw [sum_tail]
  change ((n+4+k-(n+2):Nat):Int)=_
  omega

def oldHub (hn : 5 ≤ n) : Fin n := ⟨0,by omega⟩

/-- The budget can be proved on the real unpadded graph. The later
supplier splitting incurs only k+2 one-loop twin payments, regardless
of n (which may include arbitrarily many extracted cycles). -/
theorem budget_pad (hn : 5 ≤ n) (F : Family) (link ds ts hs : Nat)
    (entrance seed : Fin n → Nat) {A : Counts n}
    (good : Good A) (finite : FiniteTable A)
    (loops : ∀ l, (if l+1≤F.D then (F.A (l+1):Int) else 0)+
      (if l=link then 1 else 0)+(if l=ds then 1 else 0)+
      (if l=ts then (k+2:Int) else 0)+(if l=hs then 1 else 0) ≤ A ⟨oldHub n hn,oldHub n hn,l⟩)
    (enoughEntr : ∀ j, j≠oldHub n hn → 0<A ⟨oldHub n hn,j,entrance j⟩)
    (enoughSeed : ∀ j, j≠oldHub n hn → 0<A ⟨j,oldHub n hn,seed j⟩) :
    (plan n k hn F link ds ts hs entrance seed).Budget (RankTiling.pad A (rank n k)) := by
  let P := plan n k hn F link ds ts hs entrance seed
  have le : n ≤ rank n k := by unfold rank; omega
  apply P.budget_of_menu (RankTiling.pad_good good)
  · obtain ⟨m,hm⟩ := finite
    exact ⟨m,fun x => hm (RankTiling.untag x)⟩
  · intro j h
    change (decide (j.src.val<n)=false ∨ decide (j.dst.val<n)=false) at h
    unfold RankTiling.pad
    split
    next t =>
      exact False.elim (h.elim (fun x => by simp [t.1] at x) (fun x => by simp [t.2] at x))
    next => rfl
  · intro l
    have e := twinCount n k hn F link ds ts hs entrance seed
    change P.twinCount=(k+2:Int) at e
    rw [e]
    have eq : RankTiling.pad A (rank n k) ⟨P.hub,P.hub,l⟩ = A ⟨oldHub n hn,oldHub n hn,l⟩ := by
      exact RankTiling.pad_old A le ⟨oldHub n hn,oldHub n hn,l⟩
    rw [eq]
    exact loops l
  · intro j old ne
    change decide (j.val<n)=true at old
    have lt : j.val<n := of_decide_eq_true old
    let x : Fin n := ⟨j.val,lt⟩
    have eq : x≠oldHub n hn := fun h => ne (Fin.ext (congrArg (fun z : Fin n => z.val) h))
    have tag : P.entrance j = entrance x := by simp [P,plan,liftTag,lt,x]
    rw [tag]
    exact Int.lt_of_lt_of_le (enoughEntr x eq) (Int.le_of_eq (RankTiling.pad_old A le _).symm)
  · intro j old ne
    change decide (j.val<n)=true at old
    have lt : j.val<n := of_decide_eq_true old
    let x : Fin n := ⟨j.val,lt⟩
    have eq : x≠oldHub n hn := fun h => ne (Fin.ext (congrArg (fun z : Fin n => z.val) h))
    have tag : P.seed j = seed x := by simp [P,plan,liftTag,lt,x]
    rw [tag]
    exact Int.lt_of_lt_of_le (enoughSeed x eq) (Int.le_of_eq (RankTiling.pad_old A le _).symm)


/-- The active spare slots are actual named copies, not formal extra
identity summands. In particular k=5 leaves three trackers and two
correction coordinates simultaneously available. -/
def slot (i : Fin k) : Fin (rank n k) :=
  ⟨n+4+i.val,by unfold rank; have := i.isLt; omega⟩

theorem slot_inj : Function.Injective (slot n k) := by
  intro i j e
  have v := congrArg Fin.val e
  change n+4+i.val=n+4+j.val at v
  exact Fin.ext (by omega)

theorem is_slot (hn : 5≤n) (i : Fin k) :
    (T n k hn).slots (slot n k i)=true := by
  simp [T,slot]

theorem slot_new (hn : 5≤n) (i : Fin k) :
    (L n k hn).old (slot n k i)=false := by
  simp [L,slot]; omega

def trackerSlot (i : Fin 3) : Fin (rank n 5) :=
  slot n 5 ⟨i.val,by have := i.isLt; omega⟩

def correctionSlot (i : Fin 2) : Fin (rank n 5) :=
  slot n 5 ⟨i.val+3,by have := i.isLt; omega⟩

theorem tracker_inj : Function.Injective (trackerSlot n) := by
  intro i j e
  exact Fin.ext (congrArg (fun x : Fin 5=>x.val) (slot_inj n 5 e))

theorem correction_inj : Function.Injective (correctionSlot n) := by
  intro i j e
  have v := congrArg Fin.val (slot_inj n 5 e)
  change i.val+3=j.val+3 at v
  exact Fin.ext (by omega)

theorem tracker_correction_disjoint (i : Fin 3) (j : Fin 2) :
    trackerSlot n i≠correctionSlot n j := by
  intro e
  have v := congrArg Fin.val (slot_inj n 5 e)
  change i.val=j.val+3 at v
  have := i.isLt
  omega

theorem tracker_is_slot (hn : 5≤n) (i : Fin 3) :
    (T n 5 hn).slots (trackerSlot n i)=true := is_slot n 5 hn _

theorem correction_is_slot (hn : 5≤n) (i : Fin 2) :
    (T n 5 hn).slots (correctionSlot n i)=true := is_slot n 5 hn _

theorem seven_twin_payment (hn : 5≤n) (F : Family) (link ds ts hs : Nat)
    (entrance seed : Fin n→Nat) :
    (plan n 5 hn F link ds ts hs entrance seed).twinCount=7 := twinCount n 5 hn F link ds ts hs entrance seed

end Canonical
end SFTDimension.HubChart.SharedPreparation
