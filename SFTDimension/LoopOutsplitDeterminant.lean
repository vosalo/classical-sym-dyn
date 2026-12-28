import SFTDimension.WeightedMergeDeterminant

set_option linter.unusedSimpArgs false
namespace SFTDimension.LoopOutsplitDeterminant
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix
open Rectangle WeightedMergeDeterminant
variable {d : Nat} {A : Counts d}

theorem fresh_column (s : LoopOutsplit.Spec A) (i : Fin d) :
    present A i s.w=(if i=s.w then SeriesInverse.unit Int else fun _ => 0) := by
  funext n
  cases n with
  | zero => rw [present_zero]; split <;> rfl
  | succ n =>
    rw [present_succ,s.fresh _ (Or.inr rfl)]
    split <;> simp [SeriesInverse.unit]

theorem fresh_row (s : LoopOutsplit.Spec A) (j : Fin d) :
    present A s.w j=(if j=s.w then SeriesInverse.unit Int else fun _ => 0) := by
  funext n
  cases n with
  | zero =>
    rw [present_zero]
    by_cases h : s.w=j
    · simp [←h,SeriesInverse.unit]
    · simp [h,Ne.symm h]
  | succ n =>
    rw [present_succ,s.fresh _ (Or.inl rfl)]
    split <;> simp [SeriesInverse.unit]

/-- At the polynomial level, an outsplit is a column subtraction,
row addition, and a delayed column shear. Intermediate matrices
need not be normalized, but the end matrices are. -/
theorem chart (s : LoopOutsplit.Spec A) :
    addRow (compose (present s.table) (shear s.u s.w (fun n=> -SeriesInverse.unit Int n)))
      s.u s.w (SeriesInverse.unit Int) =
    compose (present A) (shear s.w s.u (fun n=> -mono (s.k+1) n)) := by
  funext i j n
  unfold addRow
  rw [unit_mul]
  simp only [column_entry,left_neg,unit_mul]
  rw [fresh_column s i]
  by_cases a : i=s.u
  · subst i
    by_cases b : j=s.w
    · subst j
      cases n with
      | zero => simp [present_zero,s.ne,Ne.symm s.ne]
      | succ n =>
        simp only [if_pos rfl,if_neg (Ne.symm s.ne),fresh_row,
          fresh_column,zero_left,Int.neg_zero,Int.add_zero,present_succ]
        rw [s.table_in s.ne rfl,s.table_old s.ne s.ne,s.table_out rfl,s.table_out rfl,
          s.fresh (⟨s.u,s.w,n⟩ : Edge d) (Or.inr rfl)]
        simp [LoopOutsplit.Spec.chosen,s.ne,Ne.symm s.ne]; split <;> omega
    · by_cases c : j=s.u
      · subst j
        cases n with
        | zero => simp [s.ne,Ne.symm s.ne,present_zero,SeriesInverse.comm (mono (s.k+1)),zero_left]
        | succ n =>
          simp only [if_pos rfl,if_neg s.ne,if_neg (Ne.symm s.ne),zero_left,
            Int.neg_zero,Int.add_zero,present_succ]
          rw [s.table_old s.ne s.ne,s.table_out rfl]
          simp [LoopOutsplit.Spec.chosen,s.ne,SeriesInverse.comm (mono (s.k+1)),zero_left]
          split <;> omega
      · simp only [if_pos rfl,if_neg b,if_neg c,if_neg s.ne,zero_left,Int.neg_zero,Int.add_zero]
        cases n with
        | zero => simp [present_zero,Ne.symm b,Ne.symm c]
        | succ n =>
          rw [present_succ,present_succ,present_succ,s.table_old s.ne b,s.table_out rfl]
          have e : (⟨s.u,j,n⟩ : Edge d)≠s.chosen := fun eq => c (congrArg Edge.dst eq)
          simp [e,b,c]
  · by_cases h : i=s.w
    · subst i
      simp only [if_neg a,if_pos rfl]
      simp only [if_true,mul_unit]
      by_cases b : j=s.u
      · subst j
        cases n with
        | zero => simp [present_zero,s.ne,Ne.symm s.ne,mono]
        | succ n =>
          rw [present_succ,s.table_out rfl,present_succ,s.fresh _ (Or.inl rfl)]
          simp [s.ne,mono]
      · by_cases c : j=s.w
        · subst j
          cases n with
          | zero => simp [present_zero,s.ne,Ne.symm s.ne]
          | succ n =>
            rw [present_succ,present_succ,s.table_out rfl,s.table_out rfl,present_succ,s.fresh _ (Or.inl rfl)]
            simp [s.ne,Ne.symm s.ne]; split <;> omega
        · simp only [if_neg c,if_neg b]
          cases n with
          | zero => simp [present_zero,Ne.symm c]
          | succ n =>
            rw [present_succ,present_succ,s.table_out rfl,s.fresh _ (Or.inl rfl)]
            simp [b,c]
    · simp only [if_neg a,if_neg h,zero_left,Int.neg_zero,Int.add_zero]
      by_cases b : j=s.w
      · subst j
        simp only [if_pos rfl,if_neg (Ne.symm s.ne)]
        cases n with
        | zero => simp [present_zero,h,a]
        | succ n =>
          rw [present_succ,present_succ,s.table_in h rfl,s.table_old h s.ne,present_succ,s.fresh (⟨i,s.w,n⟩ : Edge d) (Or.inr rfl)]
          simp; split <;> omega
      · simp only [if_neg b]
        by_cases c : j=s.u
        · subst j; simp only [if_pos rfl]
          cases n with
          | zero => simp [present_zero,a,SeriesInverse.comm (mono (s.k+1)),zero_left]
          | succ n =>
            rw [present_succ,present_succ,s.table_old h s.ne]
            have e : (⟨i,s.u,n⟩ : Edge d)≠s.chosen := fun eq => a (congrArg Edge.src eq)
            simp [e,SeriesInverse.comm (mono (s.k+1)),zero_left]
        · simp only [if_neg c]
          cases n with
          | zero => rw [present_zero,present_zero]
          | succ n =>
            rw [present_succ,present_succ,s.table_old h b]
            have e : (⟨i,j,n⟩ : Edge d)≠s.chosen := fun eq => a (congrArg Edge.src eq)
            simp [e]

theorem det_split (s : LoopOutsplit.Spec A) : det (present s.table)=det (present A) := by
  have eq := congrArg det (chart s)
  rw [det_addRow _ _ _ _ s.ne,
    deep_mul (present_deep s.table) (show 0<1 by omega),det_shear _ _ s.ne,mul_unit,
    deep_mul (present_deep A) (show 0<1 by omega),det_shear _ _ (Ne.symm s.ne),mul_unit] at eq
  exact eq

theorem cofactor_split (s : LoopOutsplit.Spec A) (g : Good A)
    (n : Nat) (b : Bounded (lab A) n) (o : Fin d)
    (hu : s.u≠o) (hw : s.w≠o) :
    SeriesAdjugate.adjugate (present s.table) o o=SeriesAdjugate.adjugate (present A) o o :=
  (WeightedBasedTiling.hub_cofactor_invariant
    (RankTiling.Iso.ofSame (s.split n b).iso)
    (s.preserves_hub n b o hu hw) g (s.good g) (det_split s).symm).symm

#print axioms cofactor_split
#print axioms det_split
end SFTDimension.LoopOutsplitDeterminant
