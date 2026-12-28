import SFTDimension.ComparisonPaddingCross
import SFTDimension.SignedChartRotorCriterion

/-! A genuinely disjoint common calibration table: the original
weighted board is unchanged; the appended N cycles carry an orbit of
least period 2,...,N+1 and three zero-duration dummy slots. This is
used only to read a signed invariant. -/
namespace SFTDimension.Signed.Countdown.ComparisonPadding
open LayerSymbol LayerSymbol.Poly RelativeRankDescent RelativeFiniteCover RelativeCardinality PerronAppendWord
open RelationTail RotationStage.Family IsolatedRotorExtension
variable {d : Nat}

def tailPeriod (N : Nat) (i : Fin (N+3)) : Option Nat := if i.val<N then some (i.val+2) else none

def tailTable (N : Nat) : Table (N+3) := rotorTable (tailPeriod N)

def augmented (M : Table d) (N : Nat) : Table (d+(N+3)) := tableSum M (tailTable N)

def augmentedPeriod (d N : Nat) : Fin (d+(N+3))→Option Nat :=
  Fin.addCases (fun _=>none) (tailPeriod N)

@[simp] theorem augmentedPeriod_left (N : Nat) (i : Fin d) : augmentedPeriod d N (left i)=none := by simp [augmentedPeriod]
@[simp] theorem augmentedPeriod_right (N : Nat) (i : Fin (N+3)) : augmentedPeriod d N (right i)=tailPeriod N i := by simp [augmentedPeriod]

def targetMark (N k : Nat) : Fin (N+3) := ⟨if k<N then k else N+2,by split <;> omega⟩
def spare1 (N : Nat) : Fin (N+3) := ⟨N,by omega⟩
def spare2 (N : Nat) : Fin (N+3) := ⟨N+1,by omega⟩

def augmentedMarks (d N k : Nat) : Triple (Fin (d+(N+3))) where
  a:=right (targetMark N k)
  b:=right (spare1 N)
  c:=right (spare2 N)
  ab:=by intro h; have z:=congrArg Fin.val ((right_inj _ _).mp h); simp [targetMark,spare1] at z; split at z <;> omega
  bc:=by intro h; have z:=congrArg Fin.val ((right_inj _ _).mp h); simp [spare1,spare2] at z
  ac:=by intro h; have z:=congrArg Fin.val ((right_inj _ _).mp h); simp [targetMark,spare2] at z; split at z <;> omega

def augmentedDummy (d N : Nat) : Triple (Fin (d+(N+3))) := augmentedMarks d N N

theorem tail_nonneg (N : Nat) : ∀ i j h,0≤tailTable N i j h := by intro i j h; unfold tailTable rotorTable; split <;> decide

theorem tail_bound (N : Nat) : TableBound (tailTable N) (N+1) := by
  intro i j h hh
  unfold tailTable rotorTable tailPeriod
  by_cases q:i.val<N
  · simp [q,show i.val+2≠h+1 by omega]
  · simp [q]

theorem augmented_bound (M : Table d) {D : Nat} (h : TableBound M D) (N : Nat) :
    TableBound (augmented M N) (max D (N+1)) := tableSum_bound h (tail_bound N)

theorem augmented_nonneg (M : Table d) (h : ∀ i j k,0≤M i j k) (N : Nat) :
    ∀ i j k,0≤augmented M N i j k := by
  intro i j k
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp only [augmented,tableSum_ll,tableSum_lr,tableSum_rl,tableSum_rr]
  · exact h _ _ _
  · exact Int.le_refl _
  · exact Int.le_refl _
  · exact tail_nonneg N _ _ _

theorem period_positive (d N : Nat) (i : Fin (d+(N+3))) (m : Nat) (h : augmentedPeriod d N i=some m) : 0<m := by
  cases i using Fin.addCases with
  | left i=>simp at h
  | right i=>rw [augmentedPeriod_right] at h; unfold tailPeriod at h; split at h <;> simp at h; omega

theorem markPeriod (d N k : Nat) (hk:k<N) : augmentedPeriod d N (augmentedMarks d N k).a=some (k+2) := by
  change augmentedPeriod d N (right (targetMark N k))=some (k+2)
  rw [augmentedPeriod_right]
  simp [targetMark,tailPeriod,hk]

theorem sparePeriod (d N k : Nat) : augmentedPeriod d N (augmentedMarks d N k).b=none := by
  change augmentedPeriod d N (right (spare1 N))=none
  rw [augmentedPeriod_right]
  simp [spare1,tailPeriod]

theorem dummyPeriod_a (d N : Nat) : augmentedPeriod d N (augmentedDummy d N).a=none := by
  change augmentedPeriod d N (right (targetMark N N))=none
  rw [augmentedPeriod_right]
  simp [targetMark,tailPeriod]

theorem dummyPeriod_b (d N : Nat) : augmentedPeriod d N (augmentedDummy d N).b=none := sparePeriod d N N

theorem tail_isolated (M : Table d) (N : Nat) (j : Fin (N+3)) (m : Nat)
    (pr : tailPeriod N j=if m=0 then none else some m) :
    IsolatedTable (augmented M N) (right j) m := by
  intro x y h xy
  cases x using Fin.addCases <;> cases y using Fin.addCases
  · rename_i x y
    rcases xy with q|q <;> exact False.elim (left_ne_right _ _ q)
  · rename_i x y
    simp [augmented,left_ne_right]
  · rename_i x y
    simp [augmented,right_ne_left]
  · rename_i x y
    simp only [right_inj] at xy
    simp only [augmented,tableSum_rr,tailTable,rotorTable,right_inj]
    by_cases q:x=y
    · subst y
      have e : x=j:=xy.elim id id
      subst x
      rw [pr]
      by_cases z:m=0 <;> simp [z,eq_comm]
    · simp [q]

theorem iso_mark (M : Table d) (N k : Nat) (hk:k<N) : IsolatedTable (augmented M N) (augmentedMarks d N k).a (k+2) := by
  apply tail_isolated M N (targetMark N k) (k+2)
  simp [tailPeriod,targetMark,hk]

theorem iso_spare (M : Table d) (N k : Nat) : IsolatedTable (augmented M N) (augmentedMarks d N k).b 0 := by
  apply tail_isolated M N (spare1 N) 0
  simp [tailPeriod,spare1]

theorem iso_dummy_a (M : Table d) (N : Nat) : IsolatedTable (augmented M N) (augmentedDummy d N).a 0 := by
  apply tail_isolated M N (targetMark N N) 0
  simp [tailPeriod,targetMark]

theorem iso_dummy_b (M : Table d) (N : Nat) : IsolatedTable (augmented M N) (augmentedDummy d N).b 0 := iso_spare M N N

theorem pad_rel {x y : W (Fin d)} {n : Nat} {b : Bool} (h : Rel n b x y) (a : Nat) : Rel n b (padW x a) (padW y a) := by
  induction a with
  | zero=>exact h
  | succ a ih=>exact appendW_rel ih

theorem pad_one (a : Nat) : padW (1:W (Fin d)) a=1 := by rw [padW_map]; rfl

theorem pad_rel_iff (T : Triple (Fin d)) {x : W (Fin d)} (n a : Nat) : Rel n false (padW x a) 1 ↔ Rel n false x 1 := by
  refine ⟨fun h=>pad_descend T (RotorBoardPhysical.stableFullOrder T) a (by rwa [pad_one]),fun h=>?_⟩
  simpa only [pad_one] using pad_rel h a

#print axioms iso_mark
#print axioms iso_dummy_a
#print axioms pad_rel_iff
end SFTDimension.Signed.Countdown.ComparisonPadding
