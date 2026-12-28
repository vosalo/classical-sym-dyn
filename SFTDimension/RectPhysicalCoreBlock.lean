import SFTDimension.RectPhysicalCoreScales

/-! Model profile for the common hub block. The spectator block has no
norm or support hypothesis beyond padding of the new copy slots. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open SeriesBlockComparison (Rect block sum_blocks block_ll block_lr block_rl hubCol hubRow entry_bound_of_norm)
open CoreComparisonBounds (RNorm rnorm_mono)
attribute [local instance] Semiring.natCast Ring.intCast
variable {a b : Nat}

/-- The selected ordinary coordinates are a fixed initial block. -/
def OrdinaryPrefix (a b : Nat) (i : Fin (a+b)) : Prop := ∃ j : Fin a, i=Fin.castAdd b j

section Model
variable (D : M Int a) (hub : Fin b) (u x : Fin a→Nat→Int) (W : M Int b)
variable {P : Fin (a+b)→Prop}
private abbrev model := block D (hubCol hub u) (hubRow hub x) W

theorem block_ordinary_row_support (ord : ∀ i : Fin a, P (Fin.castAdd b i))
    (hp : P (Fin.natAdd a hub)) (i : Fin a) :
    RowSupported P (row (model D hub u x W) (Fin.castAdd b i)) := by
  intro j k n ne
  refine Fin.addCases ?_ ?_ k ne
  · intro l no; exact False.elim (no (ord l))
  · intro l no
    have e : l≠hub := fun h=>no (h ▸ hp)
    simp [row,model,hubCol,e]

theorem block_ordinary_col_support (ord : ∀ i : Fin a, P (Fin.castAdd b i))
    (hp : P (Fin.natAdd a hub)) (i : Fin a) :
    ColSupported P (col (model D hub u x W) (Fin.castAdd b i)) := by
  intro k j n ne
  refine Fin.addCases ?_ ?_ k ne
  · intro l no; exact False.elim (no (ord l))
  · intro l no
    have e : l≠hub := fun h=>no (h ▸ hp)
    simp [col,model,hubRow,e]

variable {r Bd Bu Bx B : Rat}

theorem block_ordinary_row_norm (dm : NormBound r Bd (castMatrix (K:=Rat) D))
    (um : ∀ i n, mass r (castLabel (K:=Rat) (u i)) n≤Bu)
    (bound : Bd+Bu≤B) (i : Fin a) :
    RNorm r B (row (castMatrix (K:=Rat) (model D hub u x W)) (Fin.castAdd b i)) := by
  apply row_from_mass
  intro n
  unfold rowMass
  rw [sum_blocks]
  have el : ∀ j : Fin a, castMatrix (K:=Rat) (model D hub u x W) (Fin.castAdd b i) (Fin.castAdd b j)=
      castMatrix (K:=Rat) D i j := by intro j; simp [castMatrix,model]
  have er : ∀ j : Fin b, mass r (castMatrix (K:=Rat) (model D hub u x W) (Fin.castAdd b i) (Fin.natAdd a j)) n=
      if j=hub then mass r (castLabel (K:=Rat) (u i)) n else 0 := by
    intro j
    by_cases e : j=hub
    · subst j; simp [castMatrix,model,hubCol]
    · have h : castMatrix (K:=Rat) (model D hub u x W) (Fin.castAdd b i) (Fin.natAdd a j)=fun _=>0 := by
        funext k; simp [castMatrix,castLabel,model,hubCol,e,Ring.intCast_zero]
      rw [h,AnalyticMatrix.mass_zero,if_neg e]
  simp only [el,er,sum_pick]
  exact Rat.le_trans (by have a:=dm n i; have b:=um i n; grind) bound

theorem block_ordinary_col_norm (rp : 0≤r) (dm : NormBound r Bd (castMatrix (K:=Rat) D))
    (xm : ∀ i n, mass r (castLabel (K:=Rat) (x i)) n≤Bx)
    (dB : Bd≤B) (xB : Bx≤B) (B0 : 0≤B) (i : Fin a) :
    RNorm r B (col (castMatrix (K:=Rat) (model D hub u x W)) (Fin.castAdd b i)) := by
  apply column_from_entries
  intro j n
  refine Fin.addCases ?_ ?_ j
  · intro l
    have el : castMatrix (K:=Rat) (model D hub u x W) (Fin.castAdd b l) (Fin.castAdd b i)=
        castMatrix (K:=Rat) D l i := by simp [castMatrix,model]
    rw [el]
    exact Rat.le_trans (entry_bound_of_norm rp dm n l i) dB
  · intro l
    by_cases e : l=hub
    · subst l
      have el : castMatrix (K:=Rat) (model D hub u x W) (Fin.natAdd a hub) (Fin.castAdd b i)=
          castLabel (K:=Rat) (x i) := by simp [castMatrix,model,hubRow]
      rw [el]
      exact Rat.le_trans (xm i n) xB
    · have el : castMatrix (K:=Rat) (model D hub u x W) (Fin.natAdd a l) (Fin.castAdd b i)=fun _=>0 := by
        funext k; simp [castMatrix,castLabel,model,hubRow,e,Ring.intCast_zero]
      rw [el,AnalyticMatrix.mass_zero]
      exact B0

end Model

namespace ProtectedHub
variable {L : CopyLayout (a+b)} {T : Twins L} {V : M Int (a+b)}
  (H : ProtectedHub L T V)

/-- Construct the variable-rank physical model profile from the actual
common-hub block and the finitely many copied-departure conditions.
The ordinary and connector budgets do not charge W at all. -/
theorem core_profile_block (D : M Int a) (hub : Fin b) (u x : Fin a→Nat→Int)
    (W : M Int b) {P : Fin (a+b)→Prop} {r Bd Bu Bx B : Rat}
    (r0 : 0≤r) (B0 : 0≤B)
    (pad : H.Padded (model D hub u x W))
    (hubEq : Fin.natAdd a hub=H.hub)
    (ord : ∀ i : Fin a, L.old (Fin.castAdd b i)=true ∧ P (Fin.castAdd b i))
    (hubP : P H.hub) (cop : ∀ i, L.old i=false→P i)
    (marks : ∀ p : Fin 4, OrdinaryPrefix a b (H.marked p))
    (dm : NormBound r Bd (castMatrix (K:=Rat) D))
    (um : ∀ i n, mass r (castLabel (K:=Rat) (u i)) n≤Bu)
    (xm : ∀ i n, mass r (castLabel (K:=Rat) (x i)) n≤Bx)
    (bd : Bd+Bu≤B) (Bdom : Bd≤B) (BxB : Bx≤B)
    (moved : ∀ i : Fin a, RNorm r B (col (castMatrix (K:=Rat) (L.D V)) (Fin.castAdd b i)))
    (cm : NormBound r B (castMatrix (K:=Rat) (L.C : M Int (a+b))))
    (em : ∀ p q : Fin 4, col (L.D V) (H.marked p)=col (L.D V) (H.marked q)) :
    H.CoreProfile (model D hub u x W) (OrdinaryPrefix a b) P r B := by
  have po (i : Fin a) := (ord i).2
  have ph : P (Fin.natAdd a hub) := hubEq ▸ hubP
  refine ⟨pad,?_,hubP,cop,marks,?_,?_,?_,cm,em⟩
  · rintro k ⟨i,rfl⟩
    exact ⟨(ord i).1,fun e=>by have q:=congrArg Fin.val (e.trans hubEq.symm); simp at q; omega,(ord i).2⟩
  · rintro k ⟨i,rfl⟩
    exact ⟨block_ordinary_row_support D hub u x W po ph i,block_ordinary_row_norm D hub u x W dm um bd i⟩
  · rintro k ⟨i,rfl⟩
    exact ⟨block_ordinary_col_support D hub u x W po ph i,block_ordinary_col_norm D hub u x W r0 dm xm Bdom BxB B0 i⟩
  · rintro k ⟨i,rfl⟩; exact moved i

end ProtectedHub
section CopyBudget
variable {d : Nat} {L : CopyLayout d}

/-- The copy-matrix norm is bounded by the number of copies, not the
rank of the enlarged presentation. -/
theorem copy_norm_count (L : CopyLayout d) (r : Rat) :
    NormBound r (sum d (fun j=>if L.old j=false then (1:Rat) else 0))
      (castMatrix (K:=Rat) (L.C : M Int d)) := by
  intro n i
  apply sum_mono
  intro j
  by_cases e : L.old j=false ∧ i=L.project j
  · have c : castMatrix (K:=Rat) (L.C : M Int d) i j=unit Rat := by
      funext k; simp only [castMatrix,castLabel,CopyLayout.C,if_pos e,SeriesInverse.unit]; split <;> simp [Ring.intCast_zero,Ring.intCast_one]
    rw [c,if_pos e.1]
    exact AnalyticMatrix.mass_unit _ _
  · have c : castMatrix (K:=Rat) (L.C : M Int d) i j=fun _=>0 := by
      funext k; simp [castMatrix,castLabel,CopyLayout.C,e,Ring.intCast_zero]
    rw [c,AnalyticMatrix.mass_zero]
    split <;> grind

/-- A bound on each reserved departure label into an ordinary position
already bounds the selected moved column; no sum over destinations is
needed. Old rows vanish in the moved table. -/
theorem moved_column_bound (L : CopyLayout d) (V : M Int d) (i : Fin d)
    {r B : Rat} (B0 : 0≤B)
    (g : ∀ j, L.old j=false → ∀ n, mass r (castLabel (K:=Rat) (V j i)) n≤B) :
    RNorm r B (col (castMatrix (K:=Rat) (L.D V)) i) := by
  apply column_from_entries
  intro j n
  by_cases e : L.old j=false
  · change mass r (castLabel (K:=Rat) (L.D V j i)) n≤B
    rw [CopyLayout.D,if_pos e]
    exact g j e n
  · have c : castMatrix (K:=Rat) (L.D V) j i=fun _=>0 := by
      funext k; simp [castMatrix,castLabel,CopyLayout.D,e,Ring.intCast_zero]
    rw [c,AnalyticMatrix.mass_zero]
    exact B0

/-- Equality of departure labels at the ordinary marks is a condition
only on the new assigned rows. -/
theorem moved_equal (L : CopyLayout d) (V : M Int d) (i j : Fin d)
    (eq : ∀ k, L.old k=false → V k i=V k j) : col (L.D V) i=col (L.D V) j := by
  funext k a n
  by_cases e : L.old k=false
  · simp [col,CopyLayout.D,e,eq k e]
  · simp [col,CopyLayout.D,e]

end CopyBudget

private theorem finite_upper (f : Nat→Nat) (n : Nat) : ∃ k, ∀ i≤n, f i<k := by
  induction n with
  | zero =>
    refine ⟨f 0+1,?_⟩
    intro i e
    have he : i=0 := by omega
    subst i
    omega
  | succ n ih =>
    obtain ⟨k,g⟩ := ih
    refine ⟨max k (f (n+1)+1),?_⟩
    intro i le
    by_cases ne : i≤n
    · exact Nat.lt_of_lt_of_le (g i ne) (Nat.le_max_left _ _)
    · have eq : i=n+1 := by omega
      subst i
      exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _)

/-- One reserve threshold simultaneously controls every pair of board
positions in every enlarged graph with bounded local seed and exit
lengths and a fixed loop supply family. This requires neither a bound on
physical rank nor monotonicity of the threshold algorithm. -/
theorem bounded_board_threshold (F : Supply.Family) (S D : Nat) :
    ∃ h, ∀ {d : Nat} (J : Layout d) (P : Fin d→Prop), J.F=F →
      (∀ i, P i → J.seed i≤S) → (∀ i, P i → J.duration i≤D) →
      ∀ i : Edge d, P i.src → P i.dst → J.bound 1 i<h := by
  have square : ∀ n, ∃ h, ∀ s≤n, ∀ t≤D, F.threshold 1 s t<h := by
    intro n
    induction n with
    | zero =>
      obtain ⟨h,g⟩ := finite_upper (fun t=>F.threshold 1 0 t) D
      refine ⟨h,?_⟩
      intro s le t lt
      have eq : s=0 := by omega
      subst s; exact g t lt
    | succ n ih =>
      obtain ⟨h,g⟩ := ih
      obtain ⟨k,l⟩ := finite_upper (fun t=>F.threshold 1 (n+1) t) D
      refine ⟨max h k,?_⟩
      intro s ls t lt
      by_cases e : s≤n
      · exact Nat.lt_of_lt_of_le (g s e t lt) (Nat.le_max_left _ _)
      · have eq : s=n+1 := by omega
        subst s; exact Nat.lt_of_lt_of_le (l t lt) (Nat.le_max_right _ _)
  obtain ⟨h,hb⟩ := square S
  refine ⟨h,?_⟩
  intro d J P eq seed duration i hs hd
  unfold Layout.bound
  rw [eq]
  exact hb _ (seed _ hs) _ (duration _ hd)

end SFTDimension.HubChart
