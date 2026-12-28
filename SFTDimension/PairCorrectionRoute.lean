import SFTDimension.SupportedLayerCorrection

/-! Pair-supported correction paths have a uniform error independent of
the mass of the rest of the board when the correction slots carry
identity columns. -/
namespace SFTDimension.PairCorrectionRoute
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds
open LayerSymbol.Poly LoopTracking LoopShortening
open IntegralRounding (magnitude sum sum_zero sum_pick)
open LayerSymbol LayerSymbol.Laws SupportedLayerCorrection
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] {d : Nat} {p q : Fin d}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

def InPair (p q i : Fin d) : Prop := i=p ∨ i=q

def Supported (p q : Fin d) (A : M K d) : Prop :=
  ∀ i j, ¬InPair p q i ∨ ¬InPair p q j → A i j=fun _=>0

theorem Supported.zero : Supported p q (fun _ _ _ => (0:K)) := fun _ _ _=>rfl

theorem Supported.add {A B : M K d} (a : Supported p q A) (b : Supported p q B) :
    Supported p q (A +ₘ B) := by
  intro i j out
  funext n
  unfold AnalyticMatrix.add; rw [a i j out,b i j out,add_zero]

theorem Supported.comp {A B : M K d} (a : Supported p q A) (b : Supported p q B) :
    Supported p q (A ⊙ B) := by
  intro i j out
  funext n
  unfold compose
  apply sum_zero
  intro k
  rcases out with h|h
  · rw [a i k (Or.inl h),zero_left]
  · rw [b k j (Or.inr h),SeriesInverse.comm,zero_left]

theorem supported_sparse (i j : Fin d) (hi : InPair p q i) (hj : InPair p q j) (x : Nat → K) :
    Supported p q (sparse i j x) := by
  intro l m out
  unfold sparse
  split
  · rename_i e; rcases e with ⟨rfl,rfl⟩
    exact False.elim (out.elim (fun h=>h hi) (fun h=>h hj))
  · rfl

theorem unit_product_deviation (A B : M K d) :
    (A ⊙ B) -ₘ I = ((A -ₘ I) +ₘ (B -ₘ I)) +ₘ ((A -ₘ I) ⊙ (B -ₘ I)) := by
  rw [mul_sub_left,mul_sub_right,mul_sub_right,left_id,right_id,right_id]
  funext i j n; simp only [add,sub,neg]; grind

theorem supported_deviation_comp {A B : M K d}
    (a : Supported p q (A -ₘ I)) (b : Supported p q (B -ₘ I)) :
    Supported p q ((A ⊙ B) -ₘ I) := by
  rw [unit_product_deviation]
  exact (a.add b).add (a.comp b)

/-- A perturbation confined to the identity columns of X is unchanged
by left multiplication by X, even if X has very large other entries. -/
theorem identity_columns_action {X Y : M K d} (id : ∀ i j, InPair p q j → X i j=I i j)
    (support : Supported p q Y) : X ⊙ Y=Y := by
  have e : X ⊙ Y=I ⊙ Y := by
    funext i j n
    unfold compose
    apply congrArg (sum d)
    funext k
    by_cases h : InPair p q k
    · rw [id i k h]
    · rw [support k j (Or.inl h),SeriesInverse.comm (X i k),SeriesInverse.comm (I i k),zero_left,zero_left]
  rw [e,left_id]

end SFTDimension.PairCorrectionRoute

namespace SFTDimension.PairCorrectionRoute
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds LayerSymbol.Poly LoopTracking
open SupportedLayerCorrection
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    {d l : Nat} {p q : Fin d} {r : {x : K // 0≤x}}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub

theorem atom_deviation {u : AnalyticMatrix.Unit K d r} (a : PairAtom l p q u) :
    Supported p q (u.f -ₘ I) := by
  obtain ⟨i,j,ne,k,_,ij,s,rfl⟩ := a
  change Supported p q (sub (shear i j (atom k s)) I)
  rw [shear_deviation]
  exact supported_sparse i j (ij.elim (fun e=>Or.inl e.1) (fun e=>Or.inr e.1))
    (ij.elim (fun e=>Or.inr e.2) (fun e=>Or.inl e.2)) _

theorem walk_deviation {P : AnalyticMatrix.Unit K d r → Prop} {u v : AnalyticMatrix.Unit K d r}
    (w : Walk (PairAtom l p q) P u v) (s : Supported p q (u.f -ₘ I)) :
    Supported p q (v.f -ₘ I) := by
  induction w with
  | stay _ => exact s
  | move _ a _ => exact supported_deviation_comp s (atom_deviation a)
  | trans _ _ ih ih' => exact ih' (ih s)

theorem one_deviation : Supported p q ((1:AnalyticMatrix.Unit K d r).f -ₘ I) := by
  change Supported p q ((I : M K d) -ₘ I)
  rw [sub_self]
  exact Supported.zero

theorem pair_walk_error {X : M K d} (id : ∀ i j, InPair p q j → X i j=I i j)
    {u : AnalyticMatrix.Unit K d r} {P : AnalyticMatrix.Unit K d r → Prop}
    (w : Walk (PairAtom l p q) P 1 u) :
    X ⊙ u.f -ₘ X=u.f -ₘ I := by
  calc
    _ = X ⊙ (u.f -ₘ I) := by rw [mul_sub_right,right_id]
    _ = _ := identity_columns_action id (walk_deviation w one_deviation)

#print axioms pair_walk_error
end SFTDimension.PairCorrectionRoute

namespace SFTDimension.HubChart.ProtectedHub
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds Rectangle Rectangle.Positive
open LayerSymbol.Poly LoopTracking SupportedLayerCorrection PairCorrectionRoute
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    {d l h : Nat} {p q : Fin d} {r : {x : K // 0≤x}}
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

/-- Right multiplication by the pair walk creates an actual integral
logical route, including every visited source vertex. At every vertex
the perturbation of X equals the pair-supported multiplier deviation. -/
theorem pair_logical {X : M Int d} {E : K} {u v : AnalyticMatrix.Unit K d r}
    (hp : T.Active p) (hq : T.Active q) (delay : h+h≤l)
    (id : ∀ i j, InPair p q j → castMatrix (K:=K) X i j=I i j)
    (w : Walk (PairAtom l p q) (fun u=>NormBound r.val E (u.f -ₘ I)) u v)
    (s : Supported p q (u.f -ₘ I))
    {A : M Int d} (start : castMatrix (K:=K) A=(castMatrix X) ⊙ u.f) :
    ∃ B path, H.LogicalRoute h A B path ∧
      castMatrix (K:=K) B=(castMatrix X) ⊙ v.f ∧
      (∀ Z∈path, NormBound r.val E (castMatrix (K:=K) (Z -ₘ X)) ∧
        Supported p q (castMatrix (K:=K) (Z -ₘ X))) := by
  induction w generalizing A with
  | stay _ => exact ⟨A,[],.nil _,start,fun _ e=>False.elim (List.not_mem_nil e)⟩
  | @move x y bx ay _ =>
    obtain ⟨i,j,ne,k,late,ij,sign,rfl⟩ := ay
    have hi : T.Active i := ij.elim (fun z=>z.1 ▸ hp) (fun z=>z.1 ▸ hq)
    have hj : T.Active j := ij.elim (fun z=>z.2 ▸ hq) (fun z=>z.2 ▸ hp)
    let B := A ⊙ (I +ₘ sparse i j (atom (K:=Int) k sign))
    refine ⟨B,[A],.right i j hi hj ne k (by omega) sign (.nil _),?_,?_⟩
    · unfold B
      rw [cast_comp,cast_field_root (r:=r) i j ne,start,mul_assocM]
      rfl
    · intro Z hz
      obtain rfl := List.mem_singleton.mp hz
      rw [cast_sub,start,show (castMatrix (K:=K) X ⊙ x.f) -ₘ castMatrix X =
        castMatrix (K:=K) X ⊙ (x.f -ₘ I) by rw [mul_sub_right,right_id],identity_columns_action id s]
      exact ⟨bx,s⟩
  | @trans x y z f g ih ih' =>
    obtain ⟨B,path,route,eq,bd⟩ := ih s start
    obtain ⟨C,path',route',eq',bd'⟩ := ih' (walk_deviation f s) eq
    exact ⟨C,path++path',route.trans H route',eq',fun Z hz=>
      (List.mem_append.mp hz).elim (bd Z) (bd' Z)⟩

theorem pair_logical_from_identity {X : M Int d} {δ : K} {u : AnalyticMatrix.Unit K d r}
    {j : Nat} (hp : T.Active p) (hq : T.Active q) (delay : h+h≤l)
    (id : ∀ i j, InPair p q j → castMatrix (K:=K) X i j=I i j)
    (w : Walk (PairAtom l p q) (SymBall δ j) 1 u) :
    ∃ B path, H.LogicalRoute h X B path ∧
      castMatrix (K:=K) B=(castMatrix X) ⊙ u.f ∧
      (∀ Z∈path, NormBound r.val (rad δ j) (castMatrix (K:=K) (Z -ₘ X)) ∧
        Supported p q (castMatrix (K:=K) (Z -ₘ X))) := by
  have w' := w.weaken (Q:=fun u=>NormBound r.val (rad δ j) (u.f -ₘ I)) (fun _ h=>h.1)
  exact H.pair_logical hp hq delay id w' one_deviation (right_id _).symm

#print axioms pair_logical_from_identity
end SFTDimension.HubChart.ProtectedHub
