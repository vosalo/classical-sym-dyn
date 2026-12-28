import SFTDimension.ActiveBoard

/-! Any synchronized analytic trace on a smaller board supported by
a supplied injection into the active coordinates yields an exact signed
integral route in the large physical board. The field need not be Rat.
No support hypothesis on the tracker itself is needed. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open AnalyticRoots JointTracking AnalyticJointError ActiveBoard
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {a d h : Nat} {r : {x : K // 0≤x}}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

theorem cast_field_root (i j : Fin a) (ne : i≠j) (k : Nat) (s : Bool) :
  castMatrix (K:=K) (I +ₘ sparse i j (atom (K:=Int) k s)) =
    (atomUnit (r:=r) i j ne k s).f := by
  rw [cast_add,cast_I,cast_sparse,cast_atom]
  rfl

theorem cast_field_inverse (i j : Fin a) (ne : i≠j) (k : Nat) (s : Bool) :
  castMatrix (K:=K) (I +ₘ sparse i j (atom (K:=Int) k (!s))) =
    (atomUnit (r:=r) i j ne k s).g := by
  rw [cast_field_root (r:=r) i j ne]
  change shear i j (atom (K:=K) k (!s)) = shear i j (fun n=>-atom k s n)
  congr 1; funext n; unfold atom; split <;> cases s <;> grind

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

theorem embedded_logical {F G : M Int a} {E : K} {u v : Unit K a r}
    (f : Fin a → Fin d) (inj : Function.Injective f) (act : ∀ i, T.Active (f i))
    (ep : 0≤E)
    (t : Trace (castMatrix (K:=K) F) (castMatrix G) (2*h) E u v) :
    ∃ A l, H.LogicalRoute h (pad f F) (pad f A) l ∧
      castMatrix (K:=K) A = presentation (castMatrix F) u v ∧
      (∀ Z∈l, NormBound r.val E (castMatrix (K:=K) (Z -ₘ pad f G))) := by
  induction t with
  | start _ => exact ⟨F,[],.nil _,(presentation_one _).symm,fun _ e=>False.elim (List.not_mem_nil e)⟩
  | @move u v u' v' t step _ ih =>
    obtain ⟨A,l,path,e,bd⟩ := ih
    have now := t.vertex_error
    rw [←e,←cast_sub] at now
    have enow := pad_error f inj r.property ep (show NormBound r.val E
        (castMatrix (K:=K) A -ₘ castMatrix (K:=K) G) by rwa [←cast_sub])
    rw [←cast_pad f inj A,←cast_pad f inj G,←cast_sub] at enow
    cases step with
    | @left g hg =>
      obtain ⟨i,j,ne,k,late,s,rfl⟩ := hg
      let B := (I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ A
      have ne' : f i≠f j := fun z=>ne (inj z)
      have endeq : pad f B=(I +ₘ sparse (f i) (f j) (atom (K:=Int) k s)) ⊙ pad f A := by
        unfold B; rw [pad_comp f inj,pad_sparse f inj]
      refine ⟨B,l++[pad f A],path.trans H (.left (f i) (f j) (act i) (act j) ne' k (by omega) s
        (show H.LogicalRoute h _ (pad f B) [] by rw [endeq]; exact .nil _)),?_,?_⟩
      · unfold B presentation
        rw [cast_comp,cast_field_root (r:=r) i j ne,e]
        change (atomUnit (r:=r) i j ne k s).f ⊙ (u.f ⊙ (castMatrix F ⊙ v.g)) =
          ((atomUnit (r:=r) i j ne k s).f ⊙ u.f) ⊙ (castMatrix F ⊙ v.g)
        exact (mul_assocM ..).symm
      · intro Z hZ
        rcases List.mem_append.mp hZ with g|g
        · exact bd Z g
        · obtain rfl := List.mem_singleton.mp g; exact enow
    | @right g hg =>
      obtain ⟨i,j,ne,k,late,s,rfl⟩ := hg
      let B := A ⊙ (I +ₘ sparse i j (atom (K:=Int) k (!s)))
      have ne' : f i≠f j := fun z=>ne (inj z)
      have endeq : pad f B=pad f A ⊙ (I +ₘ sparse (f i) (f j) (atom (K:=Int) k (!s))) := by
        unfold B; rw [pad_comp f inj,pad_sparse f inj]
      refine ⟨B,l++[pad f A],path.trans H (.right (f i) (f j) (act i) (act j) ne' k (by omega) (!s)
        (show H.LogicalRoute h _ (pad f B) [] by rw [endeq]; exact .nil _)),?_,?_⟩
      · unfold B presentation
        rw [cast_comp,cast_field_inverse (r:=r) i j ne,e]
        change (u.f ⊙ (castMatrix F ⊙ v.g)) ⊙ (atomUnit (r:=r) i j ne k s).g =
          u.f ⊙ (castMatrix F ⊙ (v.g ⊙ (atomUnit (r:=r) i j ne k s).g))
        simp only [mul_assocM]
      · intro Z hZ
        rcases List.mem_append.mp hZ with g|g
        · exact bd Z g
        · obtain rfl := List.mem_singleton.mp g; exact enow

/-- At the endpoint the exact integral matrix is the specified target.
The error bound transfers unchanged, independently of the size of the
enlarged physical board. -/
theorem embedded_logical_endpoint {F G : M Int a} {E c : K} {u v : Unit K a r}
    (f : Fin a → Fin d) (inj : Function.Injective f) (act : ∀ i, T.Active (f i))
    (ep : 0≤E)
    (t : Trace (castMatrix (K:=K) F) (castMatrix G) (2*h) E u v)
    (target : presentation (castMatrix F) u v=castMatrix G)
    (size : NormBound r.val c (castMatrix (K:=K) (pad f G))) :
    ∃ l, H.LogicalRoute h (pad f F) (pad f G) l ∧
      (∀ Z∈l, NormBound r.val (E+c) (castMatrix (K:=K) Z)) ∧
      (∀ Z∈l, NormBound r.val E (castMatrix (K:=K) (Z -ₘ pad f G))) := by
  obtain ⟨A,l,path,e,bd⟩ := H.embedded_logical f inj act ep t
  rw [target] at e
  have eq := castMatrix_injective_field e
  rw [eq] at path
  refine ⟨l,path,?_,bd⟩
  intro Z hz
  have x := norm_add r.property (bd Z hz) size
  rw [←cast_add] at x
  have ee : (Z -ₘ pad f G) +ₘ pad f G=Z := by
    funext i j n; simp [add,sub,neg]; omega
  rw [ee] at x
  exact x

#print axioms embedded_logical
#print axioms embedded_logical_endpoint
end ProtectedHub
end SFTDimension.HubChart
