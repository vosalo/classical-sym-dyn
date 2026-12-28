import SFTDimension.SignedExactEndpoint
import SFTDimension.WeightedJetDescent
import SFTDimension.ArchFloor

/-! In the actual polynomial-word model a relative normal certificate
at depth 2a-1 produces an exact monomial word delayed by a. This does
not assume any lower bound on the cyclic layer orders, so it can also
be used to prove those lower bounds by signed periodic calibration. -/
namespace SFTDimension.Signed.Countdown
open LayerSymbol LayerSymbol.Poly DelaySort
open WeightedJetDescent WeightedNormalEndpoint
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
attribute [local instance] Semiring.natCast Ring.intCast

theorem rat_arch : Arch Rat := by
  apply ArchFloor.arch_of_unbounded
  intro x
  let n:=x.floor.natAbs+1
  refine ⟨n,?_⟩
  apply (Rat.floor_lt_iff).mp
  change x.floor < (n:Int)
  dsimp [n]
  omega

private def halfRadius : {x : Rat // 0≤x} := ⟨1/2,by grind⟩

theorem normal_delayed {d a N : Nat} (T : Triple (Fin d)) (ha : 0<a)
    (depth : 2*a≤N+1) (w : W (Fin d)) (normal : Rel N false w 1) :
    ∃ z : W (Fin d),Delayed a z ∧ ∀ x,z.act x=w.act x := by
  have near : ColumnNear a (fun _=>0) w := by
    intro j i n hn
    change n<2*a+0 at hn
    exact agree normal (LayerSymbol.Poly.unit j) i n (by omega)
  have small : halfRadius.val^a≤(1:Rat)/2 := by
    have := AnalyticSpareBounds.pow_antitone halfRadius.property (show halfRadius.val≤1 by unfold halfRadius; grind) (show 1≤a by omega)
    simpa [halfRadius] using this
  have gen : Generated a (fun _=>0) (OrderedWordEndpoint.readW halfRadius w) :=
    generated_at_depth (q:=a) T rfl rfl rfl rat_arch ha (fun _=>Nat.le_refl _)
      (by unfold halfRadius; grind : 0<halfRadius.val) (by unfold halfRadius; grind : halfRadius.val≤1)
      small (by grind) w depth normal near
  obtain ⟨z,lz,eq⟩:=generated_word gen
  refine ⟨z,lz,fun x=>?_⟩
  have e := OrderedWordEndpoint.readW_action (r:=halfRadius) z (fun _=>x)
  have f := OrderedWordEndpoint.readW_action (r:=halfRadius) w (fun _=>x)
  rw [eq,f] at e
  funext i n
  exact Rat.intCast_inj.mp ((congrFun (congrFun (congrFun e i) i) n).symm)

#print axioms normal_delayed
end SFTDimension.Signed.Countdown
