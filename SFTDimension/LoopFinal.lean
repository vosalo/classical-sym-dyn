import SFTDimension.LoopDecision
import SFTDimension.LoopFixed
import SFTDimension.LoopNormal
import SFTDimension.LoopTopo
import SFTDimension.DefectExtension
import SFTDimension.SignedTrace
import SFTDimension.PairedProduct

/-! Decision and marked realization with no moving periodic points.
Either endpoint suffices. No liveness or upper triangular input is assumed. -/
namespace SFTDimension.LoopTransfer
open VertexRelabel Bipartite WanderExtra
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem read_back (q : Names d e) (B : Mat e e) (i j : Fin d) :
    mult (back q B) i j = mult B (q.sigma i) (q.sigma j) := by
  have eq : duplication q (unitVec i) = unitVec (q.sigma i) := by
    funext t
    have u : i = q.rho t ↔ q.sigma i = t :=
      ⟨fun h => by rw [h,q.right],fun h => by rw [←h,q.left]⟩
    simp [duplication,unitVec,u]
  change (B (duplication q (unitVec i)) (q.sigma j)).toNat = _
  rw [eq]
  rfl

def sortedGraph (A : Mat d d) := back (topoNames A) A

def reduceFixed (A : Mat d d) (a : Thin (sortedGraph A)) : Reduced A :=
  let t := reduceThin _ a
  ⟨t.rank,t.core,t.factor.thenM (duplication (topoNames A)),t.tri,
    t.chain.append (backProd _ A)⟩

theorem recognize_iff (A : Mat d d) : Thin (sortedGraph A) ↔ PeriodicFixed A := by
  constructor
  · intro a
    let t := reduceFixed A a
    exact (fixed_of_tri t.tri).pull t.chain.strong.symm
  · intro a
    unfold Thin sortedGraph
    simp only [read_back]
    exact topo_ok a

def test (A : Mat d d) (B : Mat e e) :=
  if a : Thin (sortedGraph A) then
    if b : Thin (sortedGraph B) then run (reduceFixed A a).core (reduceFixed B b).core
    else false
  else false

theorem test_true_iff (A : Mat d d) (B : Mat e e) :
    test A B = true ↔ PeriodicFixed A ∧ PeriodicFixed B ∧ Strong A B := by
  rw [←recognize_iff,←recognize_iff,test]
  split
  next a =>
    split
    next b =>
      let x := reduceFixed A a
      let y := reduceFixed B b
      have s := x.chain.strong
      have t := y.chain.strong
      rw [run_iff x.tri y.tri,AllSFT.conjugate_iff]
      exact ⟨fun p => ⟨a,b,s.symm.trans (p.trans t)⟩,
        fun ⟨_,_,p⟩ => s.trans (p.trans t.symm)⟩
    next b => simp [b]
  next a => simp [a]

theorem test_iff (h : PeriodicFixed A ∨ PeriodicFixed B) :
    test A B = true ↔ Topology.Conjugate A B := by
  rw [test_true_iff,AllSFT.conjugate_iff]
  exact ⟨fun p => p.2.2, fun p =>
    ⟨h.elim id (fun b => b.pull p),h.elim (fun a => a.pull p.symm) id,p⟩⟩

theorem matrix_iff (M : RawMatrixDecision.Rect d d) (N : RawMatrixDecision.Rect e e)
    (h : PeriodicFixed (Signed.matrix M) ∨ PeriodicFixed (Signed.matrix N)) :
    test (Signed.matrix M) (Signed.matrix N) = true ↔ RawMatrixDecision.SSE M N :=
  (test_iff h).trans RawMatrixDecision.conjugate_iff

theorem iso_pull (U : Iso A B) (b : PeriodicFixed B) : PeriodicFixed A := by
  rintro x ⟨n,hn,eq⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases least : ∀ k : Nat, 0 < k → k < n → x.shift k ≠ x
    · have p : 0 < OrbitCount.count A n := OrbitCount.positive_iff.mpr ⟨x,hn,eq,least⟩
      rw [Signed.same_counts U] at p
      obtain ⟨y,hp,hq,hmin⟩ := OrbitCount.positive_iff.mp p
      have one : n = 1 := by
        apply Classical.byContradiction
        intro hn'
        exact hmin 1 (by decide) (by omega) (by simpa using b y ⟨n,hp,hq⟩)
      simpa [one] using eq
    · exact Classical.byContradiction fun ne =>
        least (fun k hk lt ek => ne (ih k lt hk ek))

theorem every_path (h : PeriodicFixed A ∨ PeriodicFixed B) (U : Iso A B) : Path A B U.act := by
  let x := reduceFixed A ((recognize_iff A).mpr (h.elim id (iso_pull U)))
  let y := reduceFixed B ((recognize_iff B).mpr (h.elim (iso_pull U.flip) id))
  exact transfer_path x.chain.strong y.chain.strong (all_path x.tri y.tri) U

theorem every_map (h : PeriodicFixed A ∨ PeriodicFixed B) (U : Iso A B) :
    ∃ F : BlockIso A B, PlaqueAction.canonical F = U.act :=
  (PreparedActualExistence.realizes_iff_path U).mpr (every_path h U)

theorem paired (h : PeriodicFixed A ∨ PeriodicFixed B)
    {R : Mat d e} {S : Mat e d} {k l : Nat} (p : SE A B R S (k+l)) :
    ∃ N, ∀ i j, N ≤ i → N ≤ j →
      PairedProduct A B (R.thenM (B.pow i)) (S.thenM (A.pow j)) (k+l+i+j) :=
  (PairedProduct.eventual p).mp (every_path h p.iso)

theorem shift_iff (h : PeriodicFixed A ∨ PeriodicFixed B) :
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

theorem split_correct (h : PeriodicFixed (part A false) ∨ PeriodicFixed (part B false)) :
    splitCheck A B = true ↔ Topology.Conjugate A B := by
  rw [splitCheck, Bool.and_eq_true, nonwandering (.inl (antichain_iff.mpr isolated_nonwandering)),
    test_iff h, split_iff (A:=A) (B:=B)]
  exact ⟨fun ⟨a,b⟩ t => by cases t; exact b; exact a, fun f => ⟨f true,f false⟩⟩

def classify (A : Mat d d) (B : Mat e e) : Option Bool :=
  if Thin (sortedGraph (part A false)) ∨ Thin (sortedGraph (part B false))
  then some (splitCheck A B) else Defect.classify A B

theorem classify_spec (A : Mat d d) (B : Mat e e) :
    match classify A B with
    | some v => v = true ↔ Topology.Conjugate A B
    | none => Nonempty (Matching A B) ∧ ¬ Antichain A ∧ ¬ Antichain B ∧
        ¬ FiniteOrbits (part A false) ∧ ¬ FiniteOrbits (part B false) ∧
        ¬ PeriodicFixed (part A false) ∧ ¬ PeriodicFixed (part B false) := by
  unfold classify
  by_cases h : Thin (sortedGraph (part A false)) ∨ Thin (sortedGraph (part B false))
  · rw [if_pos h]
    rw [recognize_iff,recognize_iff] at h
    exact split_correct h
  · rw [if_neg h]
    rw [recognize_iff,recognize_iff] at h
    have g := Defect.classify_spec A B
    cases t : Defect.classify A B <;> rw [t] at g
    · exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2,fun a => h (.inl a),fun b => h (.inr b)⟩
    · exact g

#print axioms matrix_iff
#print axioms every_map
#print axioms paired
#print axioms shift_iff
#print axioms classify_spec
end SFTDimension.LoopTransfer
