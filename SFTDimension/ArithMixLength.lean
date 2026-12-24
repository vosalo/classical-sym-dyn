import SFTDimension.ArithMixWidth

/-!
Decision for length-k strong shift equivalence. There is no supplied
bound on intermediate dimensions or entries. At a proper intermediate
step we enumerate widths from zero through the size of the current
edge alphabet. The last width is fixed by the second endpoint.

The directed test is complete whenever the target has no unused edges.
Trying both directions therefore suffices when either endpoint has
this property, in particular whenever either endpoint is primitive.
-/
namespace SFTDimension.ArithMixLength
open ArithMixDescent ArithMixReduce ArithMixMod Bipartite

variable {d e k n : Nat} {A : Mat d d} {B : Mat e e}

def equal (A : Mat d d) (B : Mat e e) : Bool :=
  if h : d = e then decide (∀ i j, mult (h ▸ A : Mat e e) i j = mult B i j)
  else false

private theorem eq_refl (A : Mat d d) : equal A A = true := by simp [equal]

private theorem eq_steps (h : equal A B = true) : Steps A B 0 := by
  unfold equal at h
  split at h
  next p =>
    subst e
    have eq := (matrix_eq A B).mp (of_decide_eq_true h)
    subst B
    exact .refl _
  next => contradiction

def widths (A : Mat d d) (e k : Nat) : List Nat :=
  if k = 0 then [e] else List.range (size A + 1)

def scan (A : Mat d d) (r : Nat) (f : Mat r r → Bool) : Bool :=
  let xs := candidates (cap A + 1) d r
  let ys := candidates (cap A + 1) r d
  xs.any fun R => ys.any fun S =>
    decide (∀ i j, mult (R.thenM S) i j = mult A i j) && f (S.thenM R)

private theorem scan_iff {r : Nat} {f : Mat r r → Bool} : scan A r f = true ↔
    ∃ (R : Mat d r) (S : Mat r d), R ∈ candidates (cap A + 1) d r ∧
      S ∈ candidates (cap A + 1) r d ∧ R.thenM S = A ∧ f (S.thenM R) = true := by
  simp only [scan,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,matrix_eq]
  constructor
  · rintro ⟨R,a,S,b,c,q⟩
    exact ⟨R,S,a,b,c,q⟩
  · rintro ⟨R,S,a,b,c,q⟩
    exact ⟨R,a,S,b,c,q⟩

private theorem scan_yes {r : Nat} {f : Mat r r → Bool} {R : Mat d r} {S : Mat r d}
    (used : Used R S) (p : R.thenM S = A) (q : f (S.thenM R) = true) :
    scan A r f = true := by
  obtain ⟨x,y⟩ := used.bound p
  exact scan_iff.mpr ⟨R,S,mem_box x,mem_box y,p,q⟩

/-- Finite recursion with no enumeration over an unbounded type. -/
def directed : Nat → {d e : Nat} → Mat d d → Mat e e → Bool
  | 0,_,_,A,B => equal A B
  | k+1,_,e,A,B => (widths A e k).any fun r =>
      scan A r (fun C => directed k C B)

theorem sound (h : directed k A B = true) : Steps A B k := by
  induction k generalizing d with
  | zero =>
    rw [directed] at h
    exact eq_steps h
  | succ k ih =>
    rw [directed] at h
    obtain ⟨r,_,q⟩ := List.any_eq_true.mp h
    obtain ⟨R,S,_,_,p,t⟩ := scan_iff.mp q
    rw [Nat.add_comm k 1]
    exact (Steps.step R S p rfl).trans (ih t)

theorem complete_tight (h : Tight A B k) : directed k A B = true := by
  induction k generalizing d with
  | zero =>
    cases h with
    | nil => exact eq_refl _
  | succ k ih =>
    rw [directed,List.any_eq_true]
    cases h with
    | cons R S p u t =>
      by_cases nk : k = 0
      · subst k
        cases t with
        | nil =>
          exact ⟨_,by simp [widths],scan_yes u p (eq_refl _)⟩
      · obtain ⟨r,U,V,le,eq,used,tail⟩ := shrink u t nk
        rw [p] at le eq
        exact ⟨r,by simp [widths,nk]; omega,scan_yes used eq (ih tail)⟩

theorem directed_iff (hb : AllSFT.Live B) :
    directed k A B = true ↔ Steps A B k :=
  ⟨sound,fun h => complete_tight (tighten h hb)⟩

def test (k : Nat) (A : Mat d d) (B : Mat e e) : Bool :=
  directed k A B || directed k B A

theorem test_sound (h : test k A B = true) : Steps A B k := by
  rcases Bool.or_eq_true _ _ |>.mp h with yes | yes
  · exact sound yes
  · exact (sound yes).symm

theorem test_iff (live : AllSFT.Live A ∨ AllSFT.Live B) :
    test k A B = true ↔ Steps A B k := by
  refine ⟨test_sound,fun s => ?_⟩
  rw [test,Bool.or_eq_true]
  rcases live with a|b
  · exact .inr ((directed_iff a).mpr s.symm)
  · exact .inl ((directed_iff b).mpr s)

theorem primitive_iff (h : Primitive A ∨ Primitive B) :
    test k A B = true ↔ Steps A B k :=
  test_iff (h.imp Williams.EdgeNames.edge_realized Williams.EdgeNames.edge_realized)

theorem pad (s : Steps A B k) (le : k ≤ n) : Steps A B n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  induction t with
  | zero => exact s
  | succ t ih => exact (ih (Nat.le_add_right _ _)).trans (.step B (Mat.id _) rfl rfl)

theorem at_most (h : AllSFT.Live A ∨ AllSFT.Live B) :
    test n A B = true ↔ ∃ k, k ≤ n ∧ Steps A B k := by
  rw [test_iff h]
  exact ⟨fun s => ⟨_,Nat.le_refl _,s⟩,fun ⟨_,le,s⟩ => pad s le⟩

theorem accepted (h : test n A B = true) :
    Topology.Conjugate A B ∧ ∃ F : BlockIso A B, F.m = n ∧ F.n = n :=
  ⟨AllSFT.conjugate_iff.mpr (test_sound h).strong,(test_sound h).block⟩

theorem conjugate_iff (h : AllSFT.Live A ∨ AllSFT.Live B) :
    Topology.Conjugate A B ↔ ∃ n, test n A B = true := by
  constructor
  · intro c
    obtain ⟨F⟩ := Topology.block_iff.mpr c
    obtain ⟨_,s,_⟩ := AllSFT.quantitative F
    exact ⟨_,(test_iff h).mpr s⟩
  · rintro ⟨_,yes⟩
    exact (accepted yes).1

end SFTDimension.ArithMixLength
