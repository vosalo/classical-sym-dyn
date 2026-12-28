import SFTDimension.ClockReader

/-! A closed primitive-input program. Its termination needs no atlas
theorem. The unproved atlas bound occurs only on the completeness side. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open Signed Signed.Effective TerminalReadout FilteredRadical
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CornerCoordinateEvaluation
variable {n d e m r : Nat} {C : ZMat n n} {X : Mat d d} {Y : Mat e e}

def collect {R V G : Type} [Ring R] [DecidableEq V] (L : LoopGraph R V G) (q : V)
    (test : L.T q → Data X Y → Bool) (lift : ∀ v, ∃ t, test v t=true) :
    FilteredDecision.Packet X Y :=
  if p : q ∈ L.visited then
    let x := L.chosen q ((L.visited_iff q).mp p)
    let read := fun g => (obtainData (test (L.act x g)) (lift _)).val
    some (read 1,(FilteredOrbit.alphabet L.loops).attach.map
      (fun g=>TerminalReadout.delta (read g.val) (read 1)))
  else none

def mass (a : ZMat m m) := ((List.finRange m).map fun i=>
  ((List.finRange m).map fun j=>(a.entry i j).natAbs).sum).sum

def weight (p : Node m r) := mass p.1 + ((List.finRange r).map fun i=>mass (p.2 i)).sum

def atlasBound (p q : Node m r) := height m (2+weight p+weight q)

namespace Summand
variable (P : Summand C (integral X)) (Q : Summand C (integral Y))
local notation "M" => End.integralMap C
variable {p q : Node m (count (End.integralMap C))}
    (L : Frame (End.integralMap C) P.ideal.e p) (J : Frame (End.integralMap C) Q.ideal.e q)

def sample (px : Primitive X) (py : Primitive Y) : FilteredDecision.Packet X Y :=
  collect (L.graph (atlasBound p q)) q
    (fun v t => decide ((P.readData Q t).pair.x=(P.termLabel Q L J v).pair.x ∨
      (P.readData Q t).pair.x= -(P.termLabel Q L J v).pair.x))
    (fun v=>by simpa only [decide_eq_true_eq] using P.positive_lift Q px py (P.termLabel Q L J v))

theorem sample_ok (px : Primitive X) (py : Primitive Y)
    (h : L.Covers (atlasBound p q) q) : CosetLag.Coverage (P.sample Q L J px py) := by
  exact (P.reader Q L J _ px py h).coverage

def bundle (j : Nat) (eq : P.ideal.rank=j) :
    Σ w : Node j (count M), Frame M P.ideal.e w := by
  subst j
  exact ⟨_,P.chart⟩

def ready (eq : Q.ideal.rank=P.ideal.rank) :=
  let a := P.bundle _ rfl
  let b := Q.bundle _ eq
  a.2.Covers (atlasBound a.1 b.1) b.1

def packet (px : Primitive X) (py : Primitive Y) : FilteredDecision.Packet X Y :=
  if eq : Q.ideal.rank=P.ideal.rank then
    P.sample Q (P.bundle _ rfl).2 (Q.bundle _ eq).2 px py
  else none

theorem coverage (px : Primitive X) (py : Primitive Y)
    (h : ∀ eq, P.ready Q eq) : CosetLag.Coverage (P.packet Q px py) := by
  unfold packet
  split
  next eq => exact P.sample_ok Q _ _ px py (h eq)
  next ne =>
    rintro ⟨u⟩
    obtain ⟨t,_⟩ := Data.covers u
    exact ne (P.rank_eq Q (Transport.ofData t).se).symm

end Summand

def sourceSide (X : Mat d d) (Y : Mat e e) := fst (integral X) (integral Y)
def targetSide (X : Mat d d) (Y : Mat e e) := snd (integral X) (integral Y)

def Atlas (X : Mat d d) (Y : Mat e e) := ∀ eq, (sourceSide X Y).ready (targetSide X Y) eq

def algorithm (X : Mat d d) (Y : Mat e e) (px : Primitive X) (py : Primitive Y) : Bool :=
  Effective.bounded X Y (CosetLag.budget ((sourceSide X Y).packet (targetSide X Y) px py))

theorem compatible (px : Primitive X) (py : Primitive Y) (h : Atlas X Y) :
    algorithm X Y px py=true ↔ ∃ U : Iso X Y, Compatible U :=
  CosetLag.packet_iff px py ((sourceSide X Y).coverage (targetSide X Y) px py h)

open Std AnalyticMatrix PerronRawFactors PreparedActualExistence
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem conjugacy (arch : Arch K) (compact : ConeAttainment K) (factorization : FiniteFactorization K)
    (px : Primitive X) (py : Primitive Y) (h : Atlas X Y) :
    algorithm X Y px py=true ↔ Topology.Conjugate X Y := by
  rw [compatible px py h]
  constructor
  · rintro ⟨U,hU⟩
    exact AllSFT.conjugate_iff.mpr (strong_iff_path.mpr
      ⟨U,(marked_classical arch compact factorization px py U).mpr hU⟩)
  · intro c
    obtain ⟨U,u⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp c)
    exact ⟨U,path_compatible (U:=U) u⟩

theorem true_compatible (px : Primitive X) (py : Primitive Y)
    (h : algorithm X Y px py=true) : ∃ U : Iso X Y, Compatible U :=
  (LagModulus.eventual px py).mp ⟨_,h⟩

theorem sound (arch : Arch K) (compact : ConeAttainment K) (factorization : FiniteFactorization K)
    (px : Primitive X) (py : Primitive Y) (h : algorithm X Y px py=true) :
    Topology.Conjugate X Y := by
  obtain ⟨U,hu⟩ := true_compatible px py h
  exact AllSFT.conjugate_iff.mpr (strong_iff_path.mpr
    ⟨U,(marked_classical arch compact factorization px py U).mpr hu⟩)

theorem complete (px : Primitive X) (py : Primitive Y) (h : Atlas X Y)
    (t : Topology.Conjugate X Y) : algorithm X Y px py=true := by
  obtain ⟨U,u⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp t)
  exact (compatible px py h).mpr ⟨U,path_compatible (U:=U) u⟩

def run (X : Mat d d) (Y : Mat e e) : Option Bool :=
  if x : isPrimitive X=true then
    if y : isPrimitive Y=true then some (algorithm X Y (isPrimitive_iff.mp x) (isPrimitive_iff.mp y))
    else none
  else none

theorem run_on (px : Primitive X) (py : Primitive Y) :
    run X Y=some (algorithm X Y px py) := by
  rw [run,dif_pos (isPrimitive_iff.mpr px),dif_pos (isPrimitive_iff.mpr py)]

def AllAtlases := ∀ {i j : Nat} (A : Mat i i) (B : Mat j j), Primitive A → Primitive B → Atlas A B

def rows (h : AllAtlases) : CosetLag.Source where
  make A B x y := (sourceSide A B).packet (targetSide A B) x y
  exactRows A B x y := (sourceSide A B).coverage (targetSide A B) x y (h A B x y)

def limit (h : AllAtlases) : LagModulus.Limit := (rows h).limit

end SFTDimension.ClockTrace
