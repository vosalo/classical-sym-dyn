import SFTDimension.StableWeightedNormal

/-! The finite low-class test can be given actual polynomial coefficient
data instead of an elementary factorization. The absolute elementary
existence theorem is needed only for termination of a verified search.
The coefficient packet has explicit finite support; there is no attempt
to extract a computational degree bound from an abstract stream law. -/
namespace SFTDimension.RelativeMatrixDecision
open Lean.Grind Semiring Std AnalyticMatrix
open LayerSymbol LayerSymbol.Poly RelativeFiniteDecision RelativeRankDescent
open StableWeightedNormal WeightedJetNormal
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

structure Packet (d : Nat) where
  degree : Nat
  coefficient : Fin d → Fin d → Fin (degree+1) → Int

variable {d n : Nat}

def Packet.entry (P : Packet d) (i j : Fin d) (k : Nat) : Int :=
  if h : k≤P.degree then P.coefficient i j ⟨k,by omega⟩ else 0

def check (P : Packet d) (x : W (Fin d)) : Bool :=
  (List.finRange d).all (fun i=>(List.finRange d).all (fun j=>
    (List.range (max P.degree (bound x)+1)).all
      (fun k=>x.act (LayerSymbol.Poly.unit j) i k == P.entry i j k)))

theorem check_iff (P : Packet d) (x : W (Fin d)) :
    check P x=true ↔ ∀ i j k, x.act (LayerSymbol.Poly.unit j) i k=P.entry i j k := by
  simp only [check,List.all_eq_true,List.mem_finRange,true_implies,List.mem_range,beq_iff_eq]
  constructor
  · intro h i j k
    by_cases q : k≤max P.degree (bound x)
    · exact h i j k (by omega)
    · rw [coeff_bounded x i j k (by omega),Packet.entry,dif_neg (by omega)]
  · intro h i j k _
    exact h i j k

/-- An elementary word with the supplied coefficients is the only
existence premise used by this terminating extraction. -/
def extract (P : Packet d) (h : ∃ x,check P x=true) : {x // check P x=true} :=
  let test := fun b=>(allWords d b).any (check P)
  have ht : ∃ b,test b=true := by
    obtain ⟨x,hx⟩ := h
    exact ⟨wordCost x,List.any_eq_true.mpr ⟨x,mem_words x _ (by omega),hx⟩⟩
  let k := least test ht 0 (by intros;omega)
  let o := (allWords d k.val).find? (check P)
  have ho : o.isSome=true := List.find?_isSome.mpr (List.any_eq_true.mp k.property)
  ⟨o.get ho,List.find?_some (Option.some_get ho).symm⟩

/-- This Boolean is an entirely finite-data algorithm once the
mathematical absolute elementarity existence proof is supplied. -/
def run (T : Triple (Fin d)) (n : Nat) (P : Packet d) (elementary : ∃ x,check P x=true) : Bool :=
  decideNormal T n (extract P elementary).val

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : {x : K // 0≤x}}

def Matches (P : Packet d) (U : AnalyticMatrix.Unit K d r) : Prop :=
  ∀ i j k,U.f i j k=(P.entry i j k:K)

theorem check_unit (P : Packet d) {U : AnalyticMatrix.Unit K d r}
    (m : Matches P U) (x : W (Fin d)) :
    check P x=true ↔ OrderedWordEndpoint.readW r x=U := by
  constructor
  · intro h
    apply AnalyticMatrix.Unit.ext
    funext i j k
    rw [WeightedNormalCertificate.readW_coeff,m]
    exact congrArg (fun z : Int=>(z:K)) ((check_iff _ _).mp h i j k)
  · intro e
    apply (check_iff _ _).mpr
    intro i j k
    apply int_cast_faithful (K:=K)
    rw [←WeightedNormalCertificate.readW_coeff (r:=r),e,m]

theorem elementary_of_unit (P : Packet d) {U : AnalyticMatrix.Unit K d r}
    (m : Matches P U) (e : ∃ x : W (Fin d),OrderedWordEndpoint.readW r x=U) :
    ∃ x,check P x=true := by
  obtain ⟨x,h⟩ := e
  exact ⟨x,(check_unit P m x).mpr h⟩

theorem extract_unit (P : Packet d) {U : AnalyticMatrix.Unit K d r}
    (m : Matches P U) (e : ∃ x,check P x=true) :
    OrderedWordEndpoint.readW r (extract P e).val=U :=
  (check_unit P m _).mp (extract P e).property

/-- Correctness of actual finite matrix input, not just of a supplied
word: stable normality is the Boolean result under StableFullOrder,
with any proof that an ordinary word exists at this fixed rank. -/
theorem run_iff_stable (T : Triple (Fin d)) (n : Nat) (P : Packet d)
    {U : AnalyticMatrix.Unit K d r} (m : Matches P U)
    (e : ∃ x,check P x=true) (order : StableFullOrder T n) :
    run T n P e=true ↔ Stable n U := by
  unfold run
  rw [stable_decideNormal_iff (r:=r) T order,extract_unit P m e]

theorem run_sound (T : Triple (Fin d)) (n : Nat) (P : Packet d)
    {U : AnalyticMatrix.Unit K d r} (m : Matches P U) (e : ∃ x,check P x=true) :
    run T n P e=true → Stable n U := by
  intro h
  exact ⟨0,(extract P e).val,decideNormal_sound T n _ h,extract_unit P m e⟩

/-- All input needed from the finite low-class test for the fixed-board
generation theorem, with a proof of absolute elementarity used solely as
the termination premise of word extraction. -/
theorem run_to_input (T : Triple (Fin d)) (n : Nat) (P : Packet d)
    {U : AnalyticMatrix.Unit K d r} (m : Matches P U) (e : ∃ x,check P x=true)
    (accepted : run T n P e=true) :
    Stable n U ∧ ∃ x : W (Fin d), OrderedWordEndpoint.readW r x=U :=
  ⟨run_sound T n P m e accepted, (extract P e).val, extract_unit P m e⟩

#print axioms extract_unit
#print axioms run_to_input
#print axioms run_iff_stable
#print axioms run_sound
end SFTDimension.RelativeMatrixDecision
