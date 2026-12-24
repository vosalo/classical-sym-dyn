import SFTDimension.Unmarked

/-!
The endpoint condition in `Unmarked.Comparison.graph` is too restrictive.
Every allowed rectangle chain preserves the *location* of all length-one
loops. The elementary splitting of the full two-shift already violates
this invariant. This does not affect the soundness of any chain produced.
-/
namespace SFTDimension.LoopObstruction
open Rectangle Bipartite Decision Relative FiniteImage

section Invariant
variable {d : Nat} {X Y : Counts d}

/-- A loop of actual length one, based at a specified vertex. -/
def short (u : Fin d) : Edge d := ⟨u,u,0⟩

theorem change_short (X : Counts d) (i : Edge d) (h : i.src ≠ i.dst) (u : Fin d) :
    change X i (short u) = 0 := by
  have ne : i ≠ short u := by
    intro he
    subst i
    exact h rfl
  simp [change, produce, ne, show (short u).extra = 0 from rfl]

theorem sum_short (X : Counts d) (L : List (Edge d))
    (h : ∀ i ∈ L, i.src ≠ i.dst) (u : Fin d) : sum X L (short u) = 0 := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [sum,change_short X i (h i (by simp)), ih (fun j hj => h j (by simp [hj]))]
    rfl

theorem row_short (r : Row X Y) (u : Fin d) : X (short u) = Y (short u) := by
  have nl (i) (hi : i ∈ r.P ++ r.N) := r.rect i hi i hi
  rw [r.algebra, sum_short X r.P (fun i hi => nl i (by simp [hi])),
    sum_short X r.N (fun i hi => nl i (by simp [hi]))]
  simp

theorem expands_short (h : Expands X Y) (u : Fin d) : X (short u) = Y (short u) := by
  induction h with
  | done _ => rfl
  | @step X Z i _ hn _ _ ih =>
    exact Eq.trans (by simp only [change_short X i hn,Int.add_zero]) ih

/-- Transposition fixes each loop, so column operations obey the same restriction. -/
theorem chain_short (h : Chain X Y) (u : Fin d) : X (short u) = Y (short u) := by
  induction h with
  | refl _ => rfl
  | row r => exact row_short r u
  | column _ _ r => exact row_short r u
  | step p => exact expands_short p u
  | back _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

end Invariant

/-- One vertex with two loops. -/
def A := Little.full 2

def R : Mat 1 2 where
  act x _ := x 0
  add _ _ _ := rfl
  pos _ h _ := h 0

def S : Mat 2 1 where
  act x _ := x 0 + x 1
  add x y _ := by
    change (x 0 + y 0) + (x 1 + y 1) = (x 0 + x 1) + (y 0 + y 1)
    omega
  pos _ h _ := Int.add_nonneg (h 0) (h 1)

/-- The two-by-two all-ones matrix. -/
def B := S.thenM R

theorem A_entries (i j : Fin 1) : A (unitVec i) j = 2 := by
  have e : i = j := by omega
  simp [A, Little.full,unitVec,e]

theorem B_entries (i j : Fin 2) : B (unitVec i) j = 1 := by
  have e : i = 0 ∨ i = 1 := by omega
  change unitVec i 0 + unitVec i 1 = 1
  rcases e with rfl | rfl <;> simp [unitVec]

theorem primitive_A : Primitive A := by
  refine ⟨by omega,1,by omega,fun i j => ?_⟩
  change 0 < A (unitVec i) j
  rw [A_entries]
  omega

theorem primitive_B : Primitive B := by
  refine ⟨by omega,1,by omega,fun i j => ?_⟩
  change 0 < B (unitVec i) j
  rw [B_entries]
  omega

theorem factors : R.thenM S = A ∧ S.thenM R = B := by
  refine ⟨?_,rfl⟩
  apply Mat.ext
  funext x i
  have e : i = 0 := by omega
  subst i
  change x 0 + x 0 = (2 : Int) * x 0
  omega

theorem strong : Strong A B := .step R S factors.1 factors.2

theorem conjugate : Topology.Conjugate A B := Topology.of_strong strong

theorem no_chain (D : Nat) (ha : 1 ≤ D) (_hb : 2 ≤ D) :
    ¬ Chain (pad A D) (pad B D) := by
  intro p
  have z := chain_short p ⟨0,ha⟩
  simp [pad,short,mult,A_entries,B_entries] at z

/-- A feasible character cannot have the prescribed comparison object
for these two presentations, even though they are elementary equivalent. -/
theorem no_comparison {a c : Nat → Nat} (feas : Feasible a c) :
    ¬ Nonempty (Unmarked.Comparison A B a c) := by
  rintro ⟨C⟩
  obtain ⟨r,h⟩ := C.T.onto C.k C.delta
  let p := selected a c C.m C.m
  have pass : check a c C.m = true := (feasible_iff_all_checks _ _).mp feas _
  have eq : C.T.down C.m C.k (by have := C.gap; omega) C.delta =
      C.T.down C.m C.k (by have := C.gap; omega) (C.isolated p) := by
    apply C.T.compare _ C.signed (C.auxiliary p)
    intro i hi hu
    have hc : c i < i := by
      rw [C.signed r h i hi hu]
      exact r.lt _ (by omega)
    symm
    apply Eq.trans (b := Periodic.sg (Periodic.build a c (signs a c C.m)) i)
    · apply sg_congr (by omega)
      intro j hj hj'
      unfold Plan.action
      rw [if_pos ⟨hj,by omega⟩]
      rfl
    · exact Periodic.build_sg _ _ _ (signs_allowed _ _ _) hi hc
        ((check_spec _ _ _).mp pass i hi hu)
  obtain ⟨D,u,v,chain⟩ := C.graph p eq
  exact no_chain D u v chain

/-- The two corresponding hypotheses of `Unmarked.correct` cannot be
supplied together, independently of how the arithmetic list is chosen. -/
theorem no_build {χ : Iso A B → Nat → Nat} (nec : Necessity (OrbitCount.count A) χ) :
    ¬ (∀ U, Feasible (OrbitCount.count A) (χ U) →
      Nonempty (Unmarked.Comparison A B (OrbitCount.count A) (χ U))) := by
  intro build
  obtain ⟨U,p⟩ := strong_iff_path.mp strong
  have h := feasible_of_match (nec U p)
  exact no_comparison h (build U h)

end SFTDimension.LoopObstruction
