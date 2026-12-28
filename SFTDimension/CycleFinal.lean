import SFTDimension.CycleFinite

/-! Any finite set of periodic points, with no restriction on the
number of nonperiodic orbits or the chain of recurrent components. -/
namespace SFTDimension.CycleFire
open Bipartite LocalCost
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def test (A : Mat d d) (B : Mat e e) : Bool :=
  let n := fact (max d e)
  match prepare n A, prepare n B with
  | some a, some b => run n a.val.core b.val.core
  | _,_ => false

theorem test_true_iff (A : Mat d d) (B : Mat e e) :
    test A B = true ↔ FinitePeriodic A ∧ FinitePeriodic B ∧ Strong A B := by
  rw [←guard (Nat.le_max_left d e),←guard (Nat.le_max_right d e)]
  unfold test
  dsimp only
  cases a : prepare (fact (max d e)) A with
  | none => simp
  | some x =>
    cases b : prepare (fact (max d e)) B with
    | none => simp
    | some y =>
      have s := x.val.chain
      have t := y.val.chain
      simp only [Option.isSome_some,true_and]
      rw [run_iff (fact_pos _) x.val.good y.val.good,AllSFT.conjugate_iff]
      exact ⟨fun p => s.symm.trans (p.trans t),fun p => s.trans (p.trans t.symm)⟩

theorem test_iff (h : FinitePeriodic A ∨ FinitePeriodic B) :
    test A B = true ↔ Topology.Conjugate A B := by
  rw [test_true_iff,AllSFT.conjugate_iff]
  refine ⟨fun p => p.2.2,fun p => ?_⟩
  obtain ⟨U,_⟩ := strong_iff_path.mp p
  exact ⟨h.elim id (pull U),h.elim (pull U.flip) id,p⟩

theorem matrix_iff (M : RawMatrixDecision.Rect d d) (N : RawMatrixDecision.Rect e e)
    (h : FinitePeriodic (Signed.matrix M) ∨ FinitePeriodic (Signed.matrix N)) :
    test (Signed.matrix M) (Signed.matrix N) = true ↔ RawMatrixDecision.SSE M N :=
  (test_iff h).trans RawMatrixDecision.conjugate_iff

theorem every_path (h : FinitePeriodic A ∨ FinitePeriodic B) (U : Iso A B) : Path A B U.act := by
  let x := ((prepare _ A).get ((guard (Nat.le_max_left d e) A).mpr (h.elim id (pull U)))).val
  let y := ((prepare _ B).get ((guard (Nat.le_max_right d e) B).mpr (h.elim (pull U.flip) id))).val
  exact LoopTransfer.transfer_path x.chain y.chain (paths (fact_pos _) x.good y.good) U

theorem every_map (h : FinitePeriodic A ∨ FinitePeriodic B) (U : Iso A B) :
    ∃ F : BlockIso A B, PlaqueAction.canonical F = U.act :=
  (PreparedActualExistence.realizes_iff_path U).mpr (every_path h U)

theorem paired (h : FinitePeriodic A ∨ FinitePeriodic B)
    {R : Mat d e} {S : Mat e d} {k l : Nat} (p : SE A B R S (k+l)) :
    ∃ N, ∀ i j, N ≤ i → N ≤ j →
      PairedProduct A B (R.thenM (B.pow i)) (S.thenM (A.pow j)) (k+l+i+j) :=
  (PairedProduct.eventual p).mp (every_path h p.iso)

theorem shift_iff (h : FinitePeriodic A ∨ FinitePeriodic B) :
    Strong A B ↔ ∃ R S k, SE A B R S k := by
  constructor
  · intro p
    obtain ⟨U,prod⟩ := p.product
    exact ⟨U,BridgeProducts.shift_equivalence prod⟩
  · rintro ⟨R,S,k,p⟩
    have s : SE A B R S (0+k) := by simpa using p
    exact strong_iff_path.mpr ⟨s.iso,every_path h s.iso⟩

open WanderReturn Components ClockTrace
def splitCheck (A : Mat d d) (B : Mat e e) :=
  Combine.reduce fast (part A true) (part B true) && test (part A false) (part B false)

theorem split_correct (h : FinitePeriodic (part A false) ∨ FinitePeriodic (part B false)) :
    splitCheck A B = true ↔ Topology.Conjugate A B := by
  rw [splitCheck, Bool.and_eq_true, nonwandering (.inl (antichain_iff.mpr isolated_nonwandering)),
    test_iff h, split_iff (A:=A) (B:=B)]
  exact ⟨fun ⟨a,b⟩ t => by cases t; exact b; exact a, fun f => ⟨f true,f false⟩⟩

def finiteTest (A : Mat d d) := (prepare (fact d) A).isSome

def classify (A : Mat d d) (B : Mat e e) : Option Bool :=
  if finiteTest (part A false) || finiteTest (part B false)
  then some (splitCheck A B) else general A B

theorem classify_spec (A : Mat d d) (B : Mat e e) :
    match classify A B with
    | some v => v = true ↔ Topology.Conjugate A B
    | none => Nonempty (Matching A B) ∧ ¬ Antichain A ∧ ¬ Antichain B ∧
        ¬ FinitePeriodic (part A false) ∧ ¬ FinitePeriodic (part B false) := by
  unfold classify finiteTest
  by_cases h : ((prepare (fact d) (part A false)).isSome ||
      (prepare (fact e) (part B false)).isSome) = true
  · rw [if_pos h]
    rw [Bool.or_eq_true,guard (Nat.le_refl d),guard (Nat.le_refl e)] at h
    exact split_correct h
  · rw [if_neg h]
    rw [Bool.or_eq_true,guard (Nat.le_refl d),guard (Nat.le_refl e)] at h
    have g := general_spec A B
    cases t : general A B <;> rw [t] at g
    · exact ⟨g.1,g.2.1,g.2.2,fun a => h (.inl a),fun b => h (.inr b)⟩
    · exact g

#print axioms matrix_iff
#print axioms every_map
#print axioms paired
#print axioms shift_iff
#print axioms classify_spec
end SFTDimension.CycleFire
