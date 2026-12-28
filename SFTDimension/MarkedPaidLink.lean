import SFTDimension.MarkedConcreteLinks
import SFTDimension.MarkedPaidGridCuts
import SFTDimension.PaidPortIdentity

/-! The actual paid entrance with its column chart.
Uses the old cut witnesses; fresh slots are identity relations. -/
namespace SFTDimension.MarkedPaidLink
open PrepaidPorts.Board Rectangle MergeRouteAction WeightedTableDet
open HubPaddingSupply RankTiling CoreSchedule UnitPhase PrivateUnit
open Whitehead PresentationModel WeightedPresentation MarkedQuotientPadding
open MarkedQuotientComposition MarkedQuotientCharts MarkedConcreteLinks
open FreePolynomialMatrix PlaqueAction
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open HubChart
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
local infixl:70 " ⊙ " => SeriesDeterminant.compose
variable {c E m N : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
variable (p : Prepared X v D E m N)
local notation "n" => rank X.rank m
local notation "A" => RankTiling.pad p.old n
local notation "B" => p.table
local notation "P" => sub I (Xblock (m:=m) (X.hub v) E D)
local notation "Pinv" => add I (Xblock (m:=m) (X.hub v) E D)
local notation "Qinv" => sub I (Yblock (m:=m) (X.hub v) E)
local notation "Q" => add I (Yblock (m:=m) (X.hub v) E)

theorem weighted_logical_int {a : Nat} {R : Counts a} (U : Data (lab R)) (h : Good R) :
    read (weighted U).F=MarkedBorder.logicalPresentation (K:=Int) R := by
  rw [weighted_read_int U h]
  funext i j k
  have t := congrFun (congrFun (congrFun (transpose_I (d:=a)) i) j) k
  change I j i k=I i j k at t
  change I j i k + -(adjacency R j i k)=I i j k + -(MarkedBorder.fullAdj (K:=Int) R j i k)
  rw [t]
  cases k with
  | zero => rfl
  | succ k =>
    change _ = _ + - (if True then (R ⟨j,i,k⟩ : Int) else 0)
    rw [if_pos trivial]
    rfl

/-- The wrapper retains the exact admission route selected by grid_action.
Polynomial/inverse evidence is supplied by the paid nilpotent chart
identities; the square is the full table_sandwich, not a local jet. -/
theorem paid_link (S : Data (lab A)) (T : Data (lab B))
    (J : Data (lab p.grid.exitTable))
    (polyP : Polynomial P) (polyInv : Polynomial Pinv) (polyQ : Polynomial Q)
    (left : Pinv⊙P=I) (right : P⊙Pinv=I) (qright : Qinv⊙Q=I)
    (cover : ∀ i : Fin n,i.val<X.rank→∃ (x : Point S.graph) (a : Letter A),
      starts (toSeq S.V S.N x) 0 a ∧ a.edge.src=i) :
    ∃ ℓ : Link (quotientMap S) (quotientMap T),read ℓ.auto.f=P ∧ read ℓ.auto.g=Pinv := by
  let U:=unitLift P Pinv polyP polyInv left right
  let R:=applyMatrix Q polyQ
  have ok : Good A := RankTiling.pad_good p.oldGood
  obtain ⟨f,_,action⟩:=MarkedPaidGridCuts.grid_action p.grid ok T J S
  have ex : U.f.comp (weighted S).F=(weighted T).F.comp R := by
    apply read_inj
    rw [read_comp,read_comp,unitLift_read_f,read_apply,weighted_logical_int S ok,
      weighted_logical_int T p.targetGood,p.table_sandwich,mul_assocM,qright,right_id]
    rfl
  have carry : Carries (quotientMap S) (quotientMap T)
      (dimHom (S.act T f.flip) (S.act_morphism T f.flip)) U.f := by
    apply from_active_relation (fun i=>i.val<X.rank) ex
    · intro i old
      have g : U.f (gen i)=gen i := by
        apply of_column
        intro j k
        rw [unitLift_read_f]
        rw [gen_coeff]
        unfold sub add neg Xblock
        by_cases q : j=i <;> by_cases k0 : k=0 <;>
          simp [I,identity,SeriesInverse.unit,q,k0,show ¬X.rank≤i.val by omega]
      change quotientMap T (U.f (gen i))=S.act T f.flip (quotientMap S (gen i))
      rw [g,show quotientMap T (gen i)=T.gen 0 i from quotient_origin T i,
        show quotientMap S (gen i)=S.gen 0 i from quotient_origin S i]
      exact (action i 0 (fun h => (show ¬X.rank≤i.val by omega) ((p.gridFresh i).mp h)) (cover i old)).symm
    · intro i bad
      apply inactive_of_int_col
      intro j k
      rw [weighted_logical_int S ok]
      unfold MarkedBorder.logicalPresentation
      have z : MarkedBorder.fullAdj (K:=Int) A i j k=0 := by
        cases k with
        | zero => rfl
        | succ k =>
          change (if True then (A ⟨i,j,k⟩ : Int) else 0)=0
          simp [RankTiling.pad,bad]
      simp [sub,add,neg,z]
  exact ⟨⟨S.block T f.flip,U,carry⟩,unitLift_read_f P Pinv polyP polyInv left right,unitLift_read_g P Pinv polyP polyInv left right⟩

#print axioms paid_link
end
end SFTDimension.MarkedPaidLink
