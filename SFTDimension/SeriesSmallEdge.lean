import SFTDimension.SeriesBounds
import SFTDimension.SeriesPairing
import SFTDimension.SeriesSmallPair

/-!
The small-edge elimination lemma. A sufficiently small integral
matrix in determinant one and of depth 2a reduces to the identity
in at most d²+4d elementary row additions at depth a. The bound is
on the labels themselves, and holds at every truncation.
-/
namespace SFTDimension.SeriesDeterminant
open Lean.Grind Semiring Std SeriesInverse
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d a n : Nat}
  [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
  [DecidableLE K] {r b c : K} {M D : Mat K d}

theorem Sweep.roots (s : Sweep (a+a) n M D)
    (ha : 0 < a) (hr : 0 ≤ r) (p : 0 ≤ b) (t : grow n b + grow n b ≤ 1)
    (lim : grow n b ≤ c) (u : Radius r b M) (z : ∀ i j, Integral (M i j)) :
    Roots (Cheap a r (c+c)) n M D := by
  induction s generalizing b with
  | stay => exact .stay _
  | idle => exact .idle _ _
  | @root X i j ne h =>
    have g := grow_up p 1
    refine .root _ ne ⟨?_,pivot_integral (z _ _) (z _ _),?_⟩
    · exact fun m hm => pivot_delay _ h m (by omega)
    · intro l
      have := pivot_bound hr (by grind : b+b ≤ 1) u ne (h 0 (by omega)) l
      grind
  | @trans A B D m l s _ i j =>
    rw [grow_add] at t lim
    have := grow_up p m
    have g : 0 ≤ grow m b := by grind
    have := grow_up g l
    have h : grow m b + grow m b ≤ 1 := by grind
    exact (i p h (by grind) u z).trans (j g t lim (s.control (by omega) hr p h u) (s.integral z))

omit [DecidableLE K] in
theorem rate_pow (hr : 0 ≤ r) (lt : r < 1) (a : Nat) : r^a ≤ 1 := by
  induction a with
  | zero => rw [pow_zero]; exact IsPreorder.le_refl _
  | succ k ih =>
    have h := OrderedRing.mul_le_mul_of_nonneg_right ih hr
    rw [pow_succ]
    rw [one_mul] at h
    grind

theorem small_edge (ha : 0 < a) (hr : 0 < r) (lt : r < 1)
    (p : 0 ≤ b) (tiny : grow (d*d) b + grow (d*d) b ≤ 1)
    (rc : r^a ≤ c) (bc : grow (d*d) b ≤ r^a*c)
    (deep : DeepMatrix (a+a) M) (z : ∀ i j, Integral (M i j))
    (u : Radius r b M) (sl : det M = unit K) :
    Roots (Cheap a r (c+c)) (d*d+4*d) M (fun i j => if i = j then unit K else fun _ => 0) := by
  have hr' : 0 ≤ r := by grind
  have ra := IntegralRounding.power_nonneg hr' a
  have cpos : 0 ≤ c := by grind
  have cl := OrderedRing.mul_le_mul_of_nonneg_right (rate_pow hr' lt a) cpos
  rw [one_mul] at cl
  obtain ⟨D,s,diag⟩ := eliminate deep (by omega)
  have f := s.roots ha hr' p tiny (by grind : grow (d*d) b ≤ c) u z
  have sd := s.deep deep
  have iz := s.integral z
  have w := s.control (by omega) hr' p tiny u
  have g := grow_up p (d*d)
  refine f.trans (pair_down D diag (f.det_eq.trans sl) ?_)
  intro i
  have e : Integral (diff D i i) := by
    apply integral_of_plus
    rw [diff_at]
    exact iz i i
  have q := cheap_pair ha hr lt (by grind) tiny rc bc (diff_zero sd i i) e (fun n => w n i i)
  rwa [diff_at] at q


/-- The factor list, in matrix product order. -/
structure Factor (K : Type) (d : Nat) where
  target : Fin d
  source : Fin d
  ne : target ≠ source
  label : Nat → K

def identity (K : Type) [CommRing K] (d : Nat) : Mat K d :=
  fun i j => if i = j then unit K else fun _ => 0

def elementary (f : Factor K d) : Mat K d :=
  addRow (identity K d) f.target f.source f.label

def product : List (Factor K d) → Mat K d
  | [] => identity K d
  | f::l => compose (elementary f) (product l)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem identity_left (M : Mat K d) : compose (identity K d) M = M := by
  funext i j n
  unfold compose
  rw [← IntegralRounding.sum_pick i (M i j n)]
  apply congrArg (IntegralRounding.sum d)
  funext k
  by_cases h : k=i
  · subst k
    simp only [identity,if_true,unit_mul]
  simp only [identity,if_neg (Ne.symm h),zero_left,if_neg h]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem undo (M : Mat K d) (i j : Fin d) (ne : i ≠ j) (x : Nat → K) :
    addRow (addRow M i j x) i j (fun n => -x n) = M := by
  have same (b : Fin d) : addRow M i j x j b = M j b := by
    funext l; rw [addRow,if_neg (Ne.symm ne)]
  funext k b l
  rw [addRow,same,left_neg,addRow]
  split <;> grind

theorem Cheap.negate {x : Nat → K} (p : Cheap a r b x) : Cheap a r b (fun n => -x n) := by
  refine ⟨?_,?_,?_⟩
  · intro l hl
    have := p.1 l hl
    grind
  · intro l
    obtain ⟨z,g⟩ := p.2.1 l
    exact ⟨-z,by dsimp only; rw [g,Ring.intCast_neg]⟩
  · intro l
    change mass r (fun k => signed 1 (x k)) l ≤ b
    rw [mass_signed]
    exact p.2.2 _

theorem Roots.factor (p : Roots (Cheap a r b) n M D)
    {l : List (Factor K d)} (e : product l = D) (h : ∀ f ∈ l, Cheap a r b f.label) :
    ∃ t : List (Factor K d), t.length ≤ n+l.length ∧ product t = M ∧
      ∀ f ∈ t, Cheap a r b f.label := by
  induction p generalizing l with
  | stay | idle => exact ⟨l,by omega,e,h⟩
  | @root X i j ne x g =>
    let f : Factor K d := ⟨i,j,ne,fun n => -x n⟩
    refine ⟨f::l,by rw [List.length_cons]; omega,?_,?_⟩
    · rw [product,e,elementary,compose_addRow,identity_left]
      exact undo _ _ _ ne _
    intro a ha
    rcases List.mem_cons.mp ha with rfl|u
    · exact g.negate
    exact h a u
  | trans _ _ i j =>
    obtain ⟨v,u,d,w⟩ := j e h
    obtain ⟨t,z,g,f⟩ := i d w
    exact ⟨t,by omega,g,f⟩

theorem small_word (ha : 0 < a) (hr : 0 < r) (lt : r < 1)
    (p : 0 ≤ b) (tiny : grow (d*d) b + grow (d*d) b ≤ 1)
    (rc : r^a ≤ c) (bc : grow (d*d) b ≤ r^a*c)
    (deep : DeepMatrix (a+a) M) (z : ∀ i j, Integral (M i j))
    (u : Radius r b M) (sl : det M = unit K) :
    ∃ l : List (Factor K d), l.length ≤ d*d+4*d ∧ product l = M ∧
      ∀ f ∈ l, Cheap a r (c+c) f.label :=
  (small_edge ha hr lt p tiny rc bc deep z u sl).factor (l:=[]) rfl (by simp)

end SFTDimension.SeriesDeterminant
