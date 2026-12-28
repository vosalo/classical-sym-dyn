import SFTDimension.RectPhysicalRoute

/-!
The actual graph coefficient ring is Int. Weighted mass estimates may
be made in any ordered field, with no change in any coefficient or
polynomial equality. This is the bridge between physical signed moves
and the analytic uniform envelope.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick)
open AnalyticSpareBounds Rectangle Rectangle.Positive
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

def castLabel (x : Nat → Int) : Nat → K := fun n => (x n : K)
def castMatrix (A : M Int d) : M K d := fun i j=>castLabel (A i j)

theorem cast_sum_int (n : Nat) (f : Fin n → Int) :
    ((IntegralRounding.sum n f : Int) : K) = IntegralRounding.sum n (fun i => (f i:K)) := by
  induction n with
  | zero => exact Ring.intCast_zero
  | succ n ih =>
    rw [IntegralRounding.sum,Ring.intCast_add,ih,IntegralRounding.sum]

theorem cast_mul (x y : Nat → Int) :
    castLabel (K:=K) (mul x y)=mul (castLabel x) (castLabel y) := by
  funext n
  unfold castLabel mul total
  rw [cast_sum_int]
  apply congrArg (IntegralRounding.sum (n+1))
  funext i; exact Ring.intCast_mul ..

theorem cast_comp (A B : M Int d) :
    castMatrix (K:=K) (A ⊙ B) = castMatrix A ⊙ castMatrix B := by
  funext i j n
  unfold castMatrix castLabel compose
  rw [cast_sum_int]
  apply congrArg (IntegralRounding.sum d)
  funext k
  exact congrFun (cast_mul (K:=K) (A i k) (B k j)) n

theorem cast_add (A B : M Int d) :
    castMatrix (K:=K) (A +ₘ B) = castMatrix A +ₘ castMatrix B := by
  funext i j n; exact Ring.intCast_add ..

theorem cast_neg (A : M Int d) :
    castMatrix (K:=K) (neg A) = neg (castMatrix A) := by
  funext i j n; exact Ring.intCast_neg ..

theorem cast_sub (A B : M Int d) :
    castMatrix (K:=K) (A -ₘ B) = castMatrix A -ₘ castMatrix B := by
  unfold sub; rw [cast_add,cast_neg]

theorem cast_I :
    castMatrix (K:=K) (I : M Int d) = I := by
  funext i j n
  unfold castMatrix castLabel I identity
  by_cases e : i=j
  · rw [if_pos e,if_pos e]
    unfold SeriesInverse.unit
    split <;> simp [Ring.intCast_zero,Ring.intCast_one]
  · rw [if_neg e,if_neg e]; exact Ring.intCast_zero

theorem cast_sparse (i j : Fin d) (x : Nat → Int) :
    castMatrix (K:=K) (sparse i j x) = sparse i j (castLabel x) := by
  funext a b n
  unfold castMatrix castLabel sparse
  split <;> simp [Ring.intCast_zero]

theorem cast_first (A : M Int d) (i p : Fin d) (x : Nat → Int) :
    castMatrix (K:=K) (firstRect A i p x) = firstRect (castMatrix A) i p (castLabel x) := by
  unfold firstRect; rw [cast_comp,cast_sparse]

theorem cast_second (A : M Int d) (p q j : Fin d) (y : Nat → Int) :
    castMatrix (K:=K) (secondRect A p q j y) = secondRect (castMatrix A) p q j (castLabel y) := by
  unfold secondRect; rw [cast_comp,cast_sub,cast_sparse,cast_sparse]

theorem cast_power (h : Nat) : castLabel (K:=K) (powerTerm Int h) = powerTerm K h := by
  funext n; unfold castLabel powerTerm; split <;> simp [Ring.intCast_zero,Ring.intCast_one]

theorem cast_atom (h : Nat) (s : Bool) :
    castLabel (K:=K) (atom (K:=Int) h s) = atom (K:=K) h s := by
  funext n; unfold castLabel atom; split <;> cases s <;>
    simp [Ring.intCast_zero,Ring.intCast_one,Ring.intCast_neg]

theorem atom_mul_power (k h : Nat) (s : Bool) (hk : h≤k) :
    mul (powerTerm Int h) (atom (K:=Int) (k-h) s) = atom k s := by
  have eq : atom (K:=Int) (k-h) s = dropTerm h (atom k s) := by
    funext n
    unfold atom dropTerm
    have e : n=k-h ↔ h+n=k := by omega
    simp [e]
  rw [eq]
  exact powerTerm_drop (fun n hn=>if_neg (by omega))

theorem polynomial_atom (k : Nat) (s : Bool) : FiniteLabel (atom (K:=Int) k s) :=
  ⟨k+1,fun n hn=>if_neg (by omega)⟩

theorem delay_atom (k h : Nat) (s : Bool) (hk : h≤k) : Delay h (atom (K:=Int) k s) :=
  fun n hn=>if_neg (by omega)

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

theorem poly_charts (v : Polynomial V) :
    Polynomial H.Pleft ∧ Polynomial H.PleftInv ∧ Polynomial H.Pright ∧ Polynomial H.PrightInv := by
  have c : Polynomial (L.C : M Int d) := by
    refine ⟨1,fun i j n hn=>?_⟩
    unfold CopyLayout.C
    split <;> simp [SeriesInverse.unit,show n≠0 by omega]
  have dd : Polynomial (L.D V) := by
    obtain ⟨N,hN⟩ := v; exact ⟨N,fun i j n hn=>by unfold CopyLayout.D; split; exact hN _ _ _ hn; rfl⟩
  have b : Polynomial (bridgeMatrix H.bridge) := polynomial_sparse _ _ (finite_power _)
  have u : Polynomial T.U := by
    refine ⟨1,fun i j n hn=>?_⟩
    unfold Twins.U; split <;> simp [SeriesInverse.unit,show n≠0 by omega]
  have vv : Polynomial T.V := by
    refine ⟨1,fun i j n hn=>?_⟩
    unfold Twins.V; split <;> simp [SeriesInverse.unit,show n≠0 by omega]
  have ss : Polynomial T.S := finite_comp (polynomial_sub I_poly u) (polynomial_add I_poly vv)
  have si : Polynomial T.Sinv := finite_comp (polynomial_sub I_poly vv) (polynomial_add I_poly u)
  exact ⟨finite_comp (finite_comp (polynomial_add I_poly b) (polynomial_sub I_poly c)) ss,
    finite_comp si (finite_comp (polynomial_add I_poly c) (polynomial_sub I_poly b)),
    finite_comp (finite_comp (polynomial_sub I_poly c) (polynomial_add I_poly dd)) ss,
    finite_comp si (finite_comp (polynomial_sub I_poly dd) (polynomial_add I_poly c))⟩

end ProtectedHub

section Norm
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {r δ : K}

theorem four_left_prefixes {F X Y : M Int d} (_rp : 0≤r) (xp : NormBound (K:=K) r δ (castMatrix X))
    (yp : NormBound (K:=K) r δ (castMatrix Y)) :
    let F1 := (I -ₘ Y) ⊙ F
    let F2 := (I -ₘ X) ⊙ F1
    let F3 := (I +ₘ Y) ⊙ F2
    ∀ A∈[F,F1,F2,F3], ∃ n≤4, Burst r δ (castMatrix F) n (castMatrix A) := by
  dsimp only
  intro A h
  have e1 : Burst r δ (castMatrix F) 1 (castMatrix ((I -ₘ Y) ⊙ F)) := by
    rw [cast_comp,cast_sub,cast_I]
    exact .left .start (norm_neg yp)
  have e2 : Burst r δ (castMatrix F) 2 (castMatrix ((I -ₘ X) ⊙ ((I -ₘ Y) ⊙ F))) := by
    rw [cast_comp,cast_sub,cast_I]
    exact .left e1 (norm_neg xp)
  have e3 : Burst r δ (castMatrix F) 3 (castMatrix ((I +ₘ Y) ⊙ ((I -ₘ X) ⊙ ((I -ₘ Y) ⊙ F)))) := by
    rw [cast_comp,cast_add,cast_I]
    exact .left e2 yp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,by omega,.start⟩
  · exact ⟨1,by omega,e1⟩
  · exact ⟨2,by omega,e2⟩
  · exact ⟨3,by omega,e3⟩

theorem four_right_prefixes {F X Y : M Int d} (_rp : 0≤r) (xp : NormBound (K:=K) r δ (castMatrix X))
    (yp : NormBound (K:=K) r δ (castMatrix Y)) :
    let F1 := F ⊙ (I +ₘ X)
    let F2 := F1 ⊙ (I +ₘ Y)
    let F3 := F2 ⊙ (I -ₘ X)
    ∀ A∈[F,F1,F2,F3], ∃ n≤4, Burst r δ (castMatrix F) n (castMatrix A) := by
  dsimp only
  intro A h
  have e1 : Burst r δ (castMatrix F) 1 (castMatrix (F ⊙ (I +ₘ X))) := by
    rw [cast_comp,cast_add,cast_I]
    exact .right .start xp
  have e2 : Burst r δ (castMatrix F) 2 (castMatrix ((F ⊙ (I +ₘ X)) ⊙ (I +ₘ Y))) := by
    rw [cast_comp,cast_add,cast_I]
    exact .right e1 yp
  have e3 : Burst r δ (castMatrix F) 3 (castMatrix (((F ⊙ (I +ₘ X)) ⊙ (I +ₘ Y)) ⊙ (I -ₘ X))) := by
    rw [cast_comp,cast_sub,cast_I]
    exact .right e2 (norm_neg xp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,by omega,.start⟩
  · exact ⟨1,by omega,e1⟩
  · exact ⟨2,by omega,e2⟩
  · exact ⟨3,by omega,e3⟩

end Norm
end SFTDimension.HubChart
