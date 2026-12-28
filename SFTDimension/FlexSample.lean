import SFTDimension.FlexOrbit
import SFTDimension.FlexExact

/-! A finite transversal for every finite observation preserved by
precomposition. The bound does not require the observation to be computable. -/
namespace SFTDimension.ClockTrace.Flex
open Lean.Grind Semiring TerminalReadout OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout FilteredRadical
open OrderGraph.CornerCoordinateEvaluation
variable {n m : Nat} {T : Setup n} {a b : RingQ T} {K : Type}

abbrev Map (T : Setup n) (a b : RingQ T) := LocalPair (ordinary T) (timeUnit T) a b

def StableKey (key : Map T a b → K) :=
  ∀ x y v w : Map T a b, key v=key w →
    ∀ r s : Map T a b, r.pair.x=v.pair.x*y.pair.y*x.pair.x →
      s.pair.x=w.pair.x*y.pair.y*x.pair.x → key r=key s

namespace Frame
variable {p q : Node m (count T)} (L : Frame T a p) (J : Frame T b q)
local notation "E" => End.encoding m

def label (u : Arrow E p q) : Map T a b :=
  CornerCoordinateEvaluation.decode L J (marksSpan T) (time_central T) u

theorem triple (s t w : Arrow E p q) :
    (L.label J ((s.comp t.flip).comp w)).pair.x=
    (L.label J w).pair.x*(L.label J t).pair.y*(L.label J s).pair.x := by
  unfold label
  rw [decode_comp L L _ _ J,decode_comp L J _ _ L,mul_assoc]
  rfl

theorem triple_action (d : Nat) (v : Arrow E p q) (g y : U (SourceRing p)) :
    ((show Arrow E p q from (L.graph d).act v g).comp v.flip).comp
      (show Arrow E p q from (L.graph d).act v y) =
      (show Arrow E p q from (L.graph d).act v (y*g)) := by
  apply Arrow.ext
  refine Eq.trans ?_ ((graphCoordinates (unitModel p) L.unit rfl L.commute d q).splice_label v y g)
  exact (mul_assoc _ _ _).symm

def sample (k : Nat) := (terminal (L.graph (atlasBound p q)) q k).map (L.label J)

theorem sample_cover (states : List K) (key : Map T a b → K)
    (all : ∀ i, key i ∈ states) (stable : StableKey key) (c : Map T a b) :
    ∃ w ∈ L.sample J states.length, key c=key w := by
  let d := atlasBound p q
  let M := L.graph d
  let u := encode L J (time_central T) c
  have act (v w : Arrow E p q) (g : U (SourceRing p)) :
      (L.label J (M.act w g)).pair.x =
        (L.label J w).pair.x*(L.label J v).pair.y*(L.label J (M.act v g)).pair.x := by
    have e := L.triple_action d v g (M.diff v w)
    change ((show Arrow E p q from M.act v g).comp v.flip).comp
      (show Arrow E p q from M.act v (M.diff v w)) = M.act v (M.diff v w*g) at e
    rw [←M.mul,M.apply_diff] at e
    rw [←e,L.triple]
  obtain ⟨w,m,h⟩ := terminal_cover M q states (fun i=>key (L.label J i)) (fun _=>all _)
    (fun x y eq g => stable (L.label J (M.act x g)) (L.label J x) _ _ eq _ _
      (act x x g) (act x y g)) u (L.exact_coverage q u)
  have e : L.label J u=c := roundPair L J (marksSpan T) (time_central T) c
  exact ⟨_,List.mem_map.mpr ⟨w,m,rfl⟩,(congrArg key e.symm).trans h⟩
end Frame

namespace Ideal
variable (D E : Ideal T) (ht : (ordinary T).mem (time T))

def bundle (j : Nat) (eq : D.rank=j) (h : (ordinary T).mem (time T)) :
    Σ w : Node j (count T), Frame T D.e w := by
  subst j
  exact ⟨_,D.chart h⟩

def samples (h : (ordinary T).mem (time T)) (k : Nat) : List (Map T D.e E.e) :=
  if eq : E.rank=D.rank then
    (D.bundle _ rfl h).2.sample (E.bundle _ eq h).2 k
  else []

theorem samples_cover (h : (ordinary T).mem (time T)) (states : List K)
    (key : Map T D.e E.e → K) (all : ∀ i, key i ∈ states) (stable : StableKey key)
    (c : Map T D.e E.e) : ∃ w ∈ D.samples E h states.length, key c=key w := by
  unfold samples
  rw [dif_pos (D.same_rank E c.pair).symm]
  exact Frame.sample_cover _ _ states key all stable c

def existsTest (h : (ordinary T).mem (time T)) (k : Nat) (test : Map T D.e E.e → Bool) :=
  (D.samples E h k).any test

theorem existsTest_iff (h : (ordinary T).mem (time T)) (states : List K)
    (key : Map T D.e E.e → K) (all : ∀ i, key i ∈ states) (stable : StableKey key)
    (test : Map T D.e E.e → Bool) (respects : ∀ x y, key x=key y → test x=test y) :
    D.existsTest E h states.length test = true ↔ ∃ x, test x=true := by
  rw [existsTest,List.any_eq_true]
  constructor
  · exact fun ⟨w,_,v⟩=>⟨w,v⟩
  · rintro ⟨x,v⟩
    obtain ⟨w,m,e⟩ := D.samples_cover E h states key all stable x
    exact ⟨w,m,(respects _ _ e).symm.trans v⟩

#print axioms samples_cover
#print axioms existsTest_iff
end Ideal
end SFTDimension.ClockTrace.Flex
