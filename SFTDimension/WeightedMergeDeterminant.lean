import SFTDimension.WeightedBasedTiling
import SFTDimension.RankFreeColumnAlgebra
import SFTDimension.RestrictedDrain

/-! Exact determinant of a legal weighted edge expansion and its
reflected operation, with no bound on rank or path length. -/
namespace SFTDimension.WeightedMergeDeterminant
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix
open Rectangle
open IntegralRounding (sum sum_zero sum_pick)
variable {d : Nat}

def present (A : Counts d) : M Int d := sub I (HubChart.adjacency A)

def mono (l : Nat) : Nat → Int := fun n => if n=l then 1 else 0

def transM (F : M Int d) : M Int d := fun i j=>F j i

theorem present_zero (A : Counts d) (i j : Fin d) : present A i j 0=(if i=j then 1 else 0) := by
  simp [present,sub,add,neg,I,identity,HubChart.adjacency]
  split <;> rfl

theorem present_succ (A : Counts d) (i j : Fin d) (n : Nat) :
    present A i j (n+1)= -A ⟨i,j,n⟩ := by
  simp [present,sub,add,neg,I,identity,HubChart.adjacency]
  split <;> simp [SeriesInverse.unit]

theorem present_deep (A : Counts d) : DeepMatrix 1 (present A) := by
  intro i j n hn
  have h : n=0 := by omega
  subst n
  rw [present_zero]
  simp [SeriesInverse.unit]

theorem present_expand (A : Counts d) (c : Edge d) :
    present (fun j=>A j+change A c j) =
      addRow (present A) c.src c.dst (mono (c.extra+1)) := by
  funext i j n
  unfold addRow
  by_cases h : i=c.src
  · subst i
    rw [if_pos rfl]
    cases n with
    | zero =>
      rw [present_zero,present_zero]
      unfold mono
      rw [HubChart.mul_monomial,if_neg (show ¬c.extra+1≤0 by omega)]
      omega
    | succ n =>
      rw [present_succ,present_succ]
      change -(A ⟨c.src,j,n⟩+change A c ⟨c.src,j,n⟩) =
        -A ⟨c.src,j,n⟩ + mul (mono (c.extra+1)) (present A c.dst j) (n+1)
      unfold mono
      rw [HubChart.mul_monomial]
      by_cases lt : c.extra<n
      · have ge : c.extra+1≤n+1 := by omega
        have nn : c ≠ (⟨c.src,j,n⟩ : Edge d) := fun e => by have e' := congrArg Edge.extra e; dsimp at e'; omega
        have q : n+1-(c.extra+1) = (n-c.extra-1)+1 := by omega
        rw [if_pos ge,q,present_succ]
        simp [change,produce,lt,nn]
        omega
      · by_cases eq : c.extra=n
        · rw [if_pos (by omega),show n+1-(c.extra+1)=0 by omega,present_zero]
          have e : c = (⟨c.src,j,n⟩ : Edge d) ↔ c.dst=j := by
            constructor
            · exact fun h => congrArg Edge.dst h
            · exact fun h => Edge.ext rfl h eq
          simp [change,produce,lt,e]
          split <;> omega
        · have nn : c ≠ (⟨c.src,j,n⟩ : Edge d) := fun e=>eq (congrArg Edge.extra e)
          rw [if_neg (by omega)]
          simp [change,produce,lt,nn]
  · rw [if_neg h]
    cases n with
    | zero => rw [present_zero,present_zero]
    | succ n =>
      rw [present_succ,present_succ]
      change -(A ⟨i,j,n⟩+change A c ⟨i,j,n⟩) = -A ⟨i,j,n⟩
      rw [untouched _ _ _ (Ne.symm h),Int.add_zero]

theorem det_row_expand (A : Counts d) (c : Edge d) (ne : c.src≠c.dst) :
    det (present (fun j=>A j+change A c j))=det (present A) := by
  rw [present_expand,det_addRow _ _ _ _ ne]

theorem present_trans (A : Counts d) : present (transpose A)=transM (present A) := by
  funext i j n
  cases n with
  | zero =>
    change present (transpose A) i j 0=present A j i 0
    rw [present_zero,present_zero]
    by_cases h : i=j
    · simp [h]
    · simp [h,Ne.symm h]
  | succ n =>
    change present (transpose A) i j (n+1)=present A j i (n+1)
    rw [present_succ,present_succ]
    rfl

theorem trans_trans (F : M Int d) : transM (transM F)=F := rfl

theorem trans_compose (F G : M Int d) :
    transM (compose F G)=compose (transM G) (transM F) := by
  funext i j n
  unfold transM compose
  apply congrArg (sum d)
  funext k
  rw [SeriesInverse.comm]

theorem trans_I : transM (I : M Int d)=I := by
  funext i j n
  unfold transM I identity
  by_cases h : i=j
  · subst j; rfl
  · rw [if_neg h,if_neg (Ne.symm h)]

theorem trans_shear (i j : Fin d) (x : Nat → Int) :
    transM (shear i j x)=shear j i x := by
  funext a b n
  unfold transM shear add sparse
  have same : (I : M Int d) b a n=I a b n :=
    congrFun (congrFun (congrFun trans_I a) b) n
  rw [same]
  simp [and_comm]

theorem shear_row (i j : Fin d) (x : Nat → Int) :
    shear i j x=addRow I i j x := by
  funext a b n
  unfold shear add sparse addRow
  by_cases h : a=i
  · subst a
    by_cases h' : b=j
    · subst b; simp [I,identity,mul_unit]
    · simp [h',I,identity,Ne.symm h',comm x,zero_left]
  · simp [h]

theorem det_shear (i j : Fin d) (ne : i≠j) (x : Nat → Int) :
    det (shear i j x)=SeriesInverse.unit Int := by
  rw [shear_row,det_addRow _ _ _ _ ne,SeriesBlockComparison.det_identity]

theorem row_shear (F : M Int d) (i j : Fin d) (x : Nat → Int) :
    addRow F i j x=compose (shear i j x) F := by
  rw [shear_row,compose_addRow,left_id]

theorem det_column_expand (A : Counts d) (c : Edge d) (ne : c.src≠c.dst) :
    det (present (transpose (fun j=>transpose A j+change (transpose A) c j)))=det (present A) := by
  rw [present_trans,present_expand,row_shear,trans_compose,present_trans,trans_trans,trans_shear]
  rw [deep_mul (present_deep A) (show 0<1 by omega),det_shear _ _ (Ne.symm ne),mul_unit]

open SeriesAdjugate

/-- Hub-safe row merge preserves the diagonal cofactor itself, not just
a numerical evaluation or determinant-normalized ratio. -/
theorem cofactor_row_expand (A : Counts d) (c : Edge d) (o : Fin d)
    (ne : c.src≠c.dst) (keep : c.dst≠o) :
    adjugate (present (fun j=>A j+change A c j)) o o =
      adjugate (present A) o o := by
  rw [present_expand]
  unfold adjugate rowDet
  by_cases src : c.src=o
  · have eq : replaceRow (addRow (present A) c.src c.dst (mono (c.extra+1))) o (basis o) =
        replaceRow (present A) o (basis o) := by
      funext i j n
      by_cases h : i=o
      · simp [replaceRow,h]
      · simp [replaceRow,h,addRow,src]
    rw [eq]
  · have eq : replaceRow (addRow (present A) c.src c.dst (mono (c.extra+1))) o (basis o) =
        addRow (replaceRow (present A) o (basis o)) c.src c.dst (mono (c.extra+1)) := by
      funext i j n
      by_cases h : i=o
      · simp [replaceRow,h,addRow,Ne.symm src]
      · simp [replaceRow,h,addRow,keep]
    rw [eq,det_addRow _ _ _ _ ne]

theorem column_entry (F : M Int d) (a b : Fin d) (x : Nat → Int) (i j : Fin d) (n : Nat) :
    compose F (shear b a x) i j n =
      if j=a then F i j n+mul x (F i b) n else F i j n := by
  have eq : compose F (shear b a x)=transM (addRow (transM F) a b x) := by
    rw [row_shear,trans_compose,trans_trans,trans_shear]
  rw [eq]
  rfl

theorem replaced_deep (A : Counts d) (o : Fin d) :
    DeepMatrix 1 (replaceRow (present A) o (basis o)) := by
  intro i j n hn
  have eq := present_deep A i j n hn
  by_cases h : i=o
  · subst i; simp [replaceRow,basis]; split <;> rfl
  · simpa [replaceRow,h] using eq

theorem column_replace_commutes (F : M Int d) (a b o : Fin d) (x : Nat → Int) (keep : b≠o) :
    replaceRow (compose F (shear b a x)) o (basis o) =
      compose (replaceRow F o (basis o)) (shear b a x) := by
  funext i j n
  by_cases h : i=o
  · subst i
    rw [column_entry]
    simp [replaceRow,basis,Ne.symm keep,SeriesInverse.comm x,zero_left]
  · simp only [replaceRow,if_neg h]
    rw [column_entry]
    rw [column_entry]
    simp [replaceRow,h]

/-- Reflection changes a left shear into a right shear. Since its source
column is not the hub, the right shear also commutes with replacing the
hub row by the hub basis row. -/
theorem cofactor_column_expand (A : Counts d) (c : Edge d) (o : Fin d)
    (ne : c.src≠c.dst) (keep : c.dst≠o) :
    adjugate (present (transpose (fun j=>transpose A j+change (transpose A) c j))) o o =
      adjugate (present A) o o := by
  rw [present_trans,present_expand,row_shear,trans_compose,present_trans,trans_trans,trans_shear]
  unfold adjugate rowDet
  rw [column_replace_commutes _ _ _ _ _ keep,deep_mul (replaced_deep A o) (show 0<1 by omega),
    det_shear _ _ (Ne.symm ne),mul_unit]

open SeriesBlockComparison

/-- Adding unused vertices gives a literal identity spectator block. -/
theorem present_pad (A : Counts d) (k : Nat) :
    present (RankTiling.pad A (d+k))=blockDiag (present A) (I : M Int k) := by
  funext i j n
  unfold blockDiag
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
  · rw [block_ll]
    cases n with
    | zero =>
      rw [present_zero,present_zero]
      by_cases h : i=j
      · simp [h]
      · simp [h,show Fin.castAdd k i ≠ Fin.castAdd k j from fun e => h (Fin.ext (congrArg (fun z : Fin (d+k) => z.val) e))]
    | succ n =>
      rw [present_succ,present_succ]
      simp [RankTiling.pad,i.isLt,j.isLt]
  · rw [block_lr]
    cases n with
    | zero => rw [present_zero,if_neg (show Fin.castAdd k i ≠ Fin.natAdd d j from fun eq => by have e := congrArg Fin.val eq; simp at e; omega)]; rfl
    | succ n =>
      rw [present_succ]
      simp [RankTiling.pad,rz]; intro h; omega
  · rw [block_rl]
    cases n with
    | zero => rw [present_zero,if_neg (Ne.symm (show Fin.castAdd k j ≠ Fin.natAdd d i from fun eq => by have e := congrArg Fin.val eq; simp at e; omega))]; rfl
    | succ n =>
      rw [present_succ]
      simp [RankTiling.pad,rz]; intro h; omega
  · rw [block_rr]
    cases n with
    | zero =>
      rw [present_zero]
      unfold I identity
      by_cases h : i=j
      · simp [h,SeriesInverse.unit]
      · simp [h,show Fin.natAdd d i ≠ Fin.natAdd d j from fun e => h (Fin.ext (by have q := congrArg Fin.val e; simp at q; omega))]
    | succ n =>
      rw [present_succ]
      have h : ¬(Fin.natAdd d i).val<d := by simp
      rw [RankTiling.pad,dif_neg (show ¬((Fin.natAdd d i).val<d ∧ (Fin.natAdd d j).val<d) from fun q => h q.1)]
      unfold I identity
      split <;> simp [SeriesInverse.unit]

theorem det_pad (A : Counts d) (k : Nat) :
    det (present (RankTiling.pad A (d+k)))=det (present A) := by
  rw [present_pad,det_blockDiag (present_deep A) (identity_deep _),det_identity,mul_unit]

theorem cofactor_pad (A : Counts d) (g : Good A) (o : Fin d) (k : Nat) :
    adjugate (present (RankTiling.pad A (d+k))) (Rectangle.inc (by omega : d≤d+k) o)
      (Rectangle.inc (by omega : d≤d+k) o)=adjugate (present A) o o := by
  exact (WeightedBasedTiling.hub_cofactor_invariant (RankTiling.padding (show d≤d+k by omega))
    (RankTiling.padding_keeps _ _) g (RankTiling.pad_good g) (det_pad A k).symm).symm

theorem route_invariant {A B : Counts d} {ok : Edge d → Prop}
    (route : RestrictedDrain.Route ok A B) (o : Fin d)
    (keep : ∀ i, ok i → i.dst≠o) :
    det (present B)=det (present A) ∧ adjugate (present B) o o=adjugate (present A) o o :=
  route.invariant (Q := fun X => det (present X)=det (present A) ∧ adjugate (present X) o o=adjugate (present A) o o) ⟨rfl,rfl⟩
    (fun X c _ hc ne _ ih =>
      ⟨(det_row_expand X c ne).trans ih.1,
        (cofactor_row_expand X c o ne (keep c hc)).trans ih.2⟩)

#print axioms route_invariant
#print axioms cofactor_pad
#print axioms det_pad
#print axioms cofactor_row_expand
#print axioms cofactor_column_expand
#print axioms det_row_expand
#print axioms det_column_expand

end SFTDimension.WeightedMergeDeterminant
