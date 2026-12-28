import SFTDimension.SeedScaledRectangle

/-! Compile each exact deep monomial shear into four protected physical
rectangles with an envelope independent of the route length or rank.
All polynomial prefix error estimates are simultaneous: weighted delay
and individual seed-scaled mass. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick power_nonneg)
open Rectangle Rectangle.Positive RankFreeCapNorm RankFreeDiscountNorm
open RankFreeEntryDet RankFreeReferenceAdjugate AnalyticSpareBounds
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {r b c e δ : K} {w : Fin d→Nat}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

theorem four_left_scaled_prefixes {F X Y : M Int d}
    (xl : SourceDelayed w h X) (yl : SourceDelayed w h Y)
    (xp : Discount r δ w (sc X)) (yp : Discount r δ w (sc Y)) :
    let F1 := (I -ₘ Y) ⊙ F
    let F2 := (I -ₘ X) ⊙ F1
    let F3 := (I +ₘ Y) ⊙ F2
    ∀ A∈[F,F1,F2,F3], ∃ n≤4, SourceScaledBurst w h r δ F n A := by
  dsimp only
  intro A hA
  have e1 : SourceScaledBurst w h r δ F 1 ((I -ₘ Y) ⊙ F) := by
    unfold sub
    apply SourceScaledBurst.left .start yl.neg
    rw [sc_neg]; exact yp.neg
  have e2 : SourceScaledBurst w h r δ F 2 ((I -ₘ X) ⊙ ((I -ₘ Y) ⊙ F)) := by
    unfold sub
    apply SourceScaledBurst.left e1 xl.neg
    rw [sc_neg]; exact xp.neg
  have e3 : SourceScaledBurst w h r δ F 3 ((I +ₘ Y) ⊙ ((I -ₘ X) ⊙ ((I -ₘ Y) ⊙ F))) :=
    .left e2 yl yp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl|rfl|rfl|rfl
  · exact ⟨0,by omega,.start⟩
  · exact ⟨1,by omega,e1⟩
  · exact ⟨2,by omega,e2⟩
  · exact ⟨3,by omega,e3⟩

theorem four_right_scaled_prefixes {F X Y : M Int d}
    (xl : SourceDelayed w h X) (yl : SourceDelayed w h Y)
    (xp : Discount r δ w (sc X)) (yp : Discount r δ w (sc Y)) :
    let F1 := F ⊙ (I +ₘ X)
    let F2 := F1 ⊙ (I +ₘ Y)
    let F3 := F2 ⊙ (I -ₘ X)
    ∀ A∈[F,F1,F2,F3], ∃ n≤4, SourceScaledBurst w h r δ F n A := by
  dsimp only
  intro A hA
  have e1 : SourceScaledBurst w h r δ F 1 (F ⊙ (I +ₘ X)) := .right .start xl xp
  have e2 : SourceScaledBurst w h r δ F 2 ((F ⊙ (I +ₘ X)) ⊙ (I +ₘ Y)) := .right e1 yl yp
  have e3 : SourceScaledBurst w h r δ F 3 (((F ⊙ (I +ₘ X)) ⊙ (I +ₘ Y)) ⊙ (I -ₘ X)) := by
    unfold sub
    apply SourceScaledBurst.right e2 xl.neg
    rw [sc_neg]; exact xp.neg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl|rfl|rfl|rfl
  · exact ⟨0,by omega,.start⟩
  · exact ⟨1,by omega,e1⟩
  · exact ⟨2,by omega,e2⟩
  · exact ⟨3,by omega,e3⟩

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

/-- Actual fixed reference and chart bounds for the compiler. These
are hypotheses, not a claim that arbitrary input matrices admit such
a reference. -/
structure ScaledFrame (H : ProtectedHub L T V) (w : Fin d→Nat)
    (r b c : K) (F : M Int d) : Prop where
  chart : H.ScaledChartMass r b w
  hub : w H.hub=0
  new : ∀i,L.old i=false→w i=0
  marks : ∀p,w (H.marked p)=0
  filter : SourceFiltered w F
  norm : NormBound r c (sc (H.frame F))
  weight : RightWeightBound r c (fun j=>r^w j) (sc (H.frame F))

def scaledEnvelope (_H : ProtectedHub L T V) (r b c e : K) (w : Fin d→Nat) (h : Nat) :=
  advanceN c (weightSum r w) ((b+b)*r^h) (b*e*b) 4

theorem scaled_prefix_near {A F Z : M Int d} {n : Nat}
    (data : H.ScaledFrame w r b c F)
    (rp : 0≤r) (bp : 0≤b) (cp : 0≤c) (ep : 0≤e)
    (p : SourceScaledNear w h r e F A) (hn : n≤4)
    (path : SourceScaledBurst w h r ((b+b)*r^h) (H.frame A) n Z) :
    SourceScaledNear w h r (H.scaledEnvelope r b c e w h) (H.frame F) Z := by
  have dp : 0≤(b+b)*r^h := OrderedRing.mul_nonneg (by grind) (power_nonneg rp _)
  have ep' : 0≤b*e*b := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg bp ep) bp
  have near := path.near rp cp dp ep'
    (H.frame_scaled_near rp bp ep data.chart data.hub data.new p)
    (H.frame_filtered data.hub data.new data.filter) data.norm data.weight
  exact near.mono rp (advanceN_mono rp cp dp ep' hn)

theorem lift_left_scaled {A F : M Int d}
    (data : H.ScaledFrame w r b c F)
    (rp : 0≤r) (r1 : r≤1) (bp : 0≤b) (cp : 0≤c) (ep : 0≤e)
    (v : Polynomial V)
    (near : SourceScaledNear w h r e F A)
    (i j : Fin d) (hi : T.Active i) (hj : T.Active j) (ne : i≠j)
    (k : Nat) (late : h+h+w i≤k) (s : Bool) :
    ∃ t, MatrixRoute H.bridge.src h (H.frame A)
        (H.frame ((I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ A)) t ∧
      t.length=4 ∧
      ∀ Z∈t, SourceScaledNear w h r (H.scaledEnvelope r b c e w h) (H.frame F) Z := by
  let x := powerTerm Int (h+w i)
  let y := atom (K:=Int) (k-(h+w i)) s
  obtain ⟨X,Y,xr,yr,xs,ys,eq,p,q,_,ex,ey⟩ := H.left_root i j hi hj ne x y
  have pchart := H.poly_charts v
  have xp : Polynomial X := by rw [ex]; exact firstRect_poly pchart.1 _ _ (finite_power _)
  have yp : Polynomial Y := by rw [ey]; exact secondRect_poly pchart.2.1 _ _ _ (polynomial_atom _ _)
  have scf := H.filtered_charts w data.hub data.new
  have halves := scaled_halves (h:=h) rp r1 bp data.chart.left data.chart.leftInv
    scf.1 i j (H.marked p) (H.marked q) (data.marks p) (data.marks q) k late s
  change SourceDelayed w h (firstRect H.Pleft i (H.marked p) x) ∧
      SourceDelayed w h (secondRect H.PleftInv (H.marked p) (H.marked q) j y) ∧
      Discount r ((b+b)*r^h) w (sc (firstRect H.Pleft i (H.marked p) x)) ∧
      Discount r ((b+b)*r^h) w (sc (secondRect H.PleftInv (H.marked p) (H.marked q) j y)) at halves
  rw [←ex,←ey] at halves
  let Z := H.frame A
  let Z1 := (I -ₘ Y) ⊙ Z
  let Z2 := (I -ₘ X) ⊙ Z1
  let Z3 := (I +ₘ Y) ⊙ Z2
  have path := four_left_path Z X Y H.bridge.src xr yr xp yp halves.1.unweighted halves.2.1.unweighted xs ys
  change MatrixRoute H.bridge.src h Z ((I +ₘ X) ⊙ Z3) [Z,Z1,Z2,Z3] at path
  have fin : (I +ₘ X) ⊙ Z3 =
      H.frame ((I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ A) := by
    unfold Z3 Z2 Z1 Z
    simp only [←mul_assocM]
    rw [eq,atom_mul_power k (h+w i) s (by omega),←H.frame_left]
  rw [fin] at path
  refine ⟨_,path,rfl,?_⟩
  intro W hw
  obtain ⟨n,hn,burst⟩ := four_left_scaled_prefixes halves.1 halves.2.1 halves.2.2.1 halves.2.2.2 W hw
  exact H.scaled_prefix_near data rp bp cp ep near hn burst

theorem lift_right_scaled {A F : M Int d}
    (data : H.ScaledFrame w r b c F)
    (rp : 0≤r) (r1 : r≤1) (bp : 0≤b) (cp : 0≤c) (ep : 0≤e)
    (v : Polynomial V)
    (supplier : SupplierRow H.bridge.src H.physical (H.frame A))
    (sameS : ∀ p q : Fin 4, V H.bridge.src (H.marked p) = V H.bridge.src (H.marked q))
    (sameR : ∀ p q : Fin 4, V H.bridge.dst (H.marked p) = V H.bridge.dst (H.marked q))
    (near : SourceScaledNear w h r e F A)
    (i j : Fin d) (hi : T.Active i) (hj : T.Active j) (ne : i≠j)
    (k : Nat) (late : h+h+w i≤k) (s : Bool) :
    ∃ t, MatrixRoute H.bridge.src h (H.frame A)
        (H.frame (A ⊙ (I +ₘ sparse i j (atom (K:=Int) k s)))) t ∧
      t.length=4 ∧
      ∀ Z∈t, SourceScaledNear w h r (H.scaledEnvelope r b c e w h) (H.frame F) Z := by
  let x := powerTerm Int (h+w i)
  let y := atom (K:=Int) (k-(h+w i)) s
  obtain ⟨X,Y,xr,yr,xs,ys,eq,p,q,_,ex,ey⟩ := H.right_root i j hi hj ne x y sameS sameR
  have pchart := H.poly_charts v
  have xp : Polynomial X := by rw [ex]; exact firstRect_poly pchart.2.2.1 _ _ (finite_power _)
  have yp : Polynomial Y := by rw [ey]; exact secondRect_poly pchart.2.2.2 _ _ _ (polynomial_atom _ _)
  have scf := H.filtered_charts w data.hub data.new
  have halves := scaled_halves (h:=h) rp r1 bp data.chart.right data.chart.rightInv
    scf.2.2.1 i j (H.marked p) (H.marked q) (data.marks p) (data.marks q) k late s
  change SourceDelayed w h (firstRect H.Pright i (H.marked p) x) ∧
      SourceDelayed w h (secondRect H.PrightInv (H.marked p) (H.marked q) j y) ∧
      Discount r ((b+b)*r^h) w (sc (firstRect H.Pright i (H.marked p) x)) ∧
      Discount r ((b+b)*r^h) w (sc (secondRect H.PrightInv (H.marked p) (H.marked q) j y)) at halves
  rw [←ex,←ey] at halves
  let Z := H.frame A
  let Z1 := Z ⊙ (I +ₘ X)
  let Z2 := Z1 ⊙ (I +ₘ Y)
  let Z3 := Z2 ⊙ (I -ₘ X)
  have path := four_right_path Z X Y H.bridge.src xr yr xp yp halves.1.unweighted halves.2.1.unweighted
    (right_protect_transfer supplier xs) (right_protect_transfer supplier ys)
  change MatrixRoute H.bridge.src h Z (Z3 ⊙ (I -ₘ Y)) [Z,Z1,Z2,Z3] at path
  have fin : Z3 ⊙ (I -ₘ Y) =
      H.frame (A ⊙ (I +ₘ sparse i j (atom (K:=Int) k s))) := by
    unfold Z3 Z2 Z1 Z
    rw [mul_assocM (H.frame A) (I +ₘ X),mul_assocM (H.frame A),mul_assocM (H.frame A)]
    rw [eq,atom_mul_power k (h+w i) s (by omega),←H.frame_right]
  rw [fin] at path
  refine ⟨_,path,rfl,?_⟩
  intro W hw
  obtain ⟨n,hn,burst⟩ := four_right_scaled_prefixes halves.1 halves.2.1 halves.2.2.1 halves.2.2.2 W hw
  exact H.scaled_prefix_near data rp bp cp ep near hn burst

/-- A logical monomial route with source-weighted depth. The marked
physical vertices are used only by the compiler, not required as
logical active coordinates. -/
inductive ScaledLogicalRoute (H : ProtectedHub L T V) (w : Fin d→Nat) (h : Nat) :
    M Int d → M Int d → List (M Int d) → Prop where
  | nil (A) : ScaledLogicalRoute H w h A A []
  | left {A B l} (i j : Fin d) (hi : T.Active i) (hj : T.Active j) (ne : i≠j)
      (k : Nat) (late : h+h+w i≤k) (s : Bool)
      (rest : ScaledLogicalRoute H w h ((I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ A) B l) :
      ScaledLogicalRoute H w h A B (A::l)
  | right {A B l} (i j : Fin d) (hi : T.Active i) (hj : T.Active j) (ne : i≠j)
      (k : Nat) (late : h+h+w i≤k) (s : Bool)
      (rest : ScaledLogicalRoute H w h (A ⊙ (I +ₘ sparse i j (atom (K:=Int) k s))) B l) :
      ScaledLogicalRoute H w h A B (A::l)

theorem lift_scaled_route {A B F : M Int d} {l : List (M Int d)}
    (route : H.ScaledLogicalRoute w h A B l)
    (data : H.ScaledFrame w r b c F)
    (rp : 0≤r) (r1 : r≤1) (bp : 0≤b) (cp : 0≤c) (ep : 0≤e)
    (v : Polynomial V)
    (supplier : SupplierRow H.bridge.src H.physical (H.frame A))
    (sameS : ∀ p q : Fin 4, V H.bridge.src (H.marked p) = V H.bridge.src (H.marked q))
    (sameR : ∀ p q : Fin 4, V H.bridge.dst (H.marked p) = V H.bridge.dst (H.marked q))
    (near : ∀Z∈l,SourceScaledNear w h r e F Z) :
    ∃ t, MatrixRoute H.bridge.src h (H.frame A) (H.frame B) t ∧ t.length=4*l.length ∧
      ∀ Z∈t, SourceScaledNear w h r (H.scaledEnvelope r b c e w h) (H.frame F) Z := by
  induction route with
  | nil => exact ⟨[],.nil _,rfl,fun _ e=>False.elim (List.not_mem_nil e)⟩
  | left i j hi hj ne k late s _ ih =>
    obtain ⟨t,path,et,bt⟩ := H.lift_left_scaled data rp r1 bp cp ep v
      (near _ List.mem_cons_self) i j hi hj ne k late s
    obtain ⟨u,last,eu,bu⟩ := ih (supplier.trans path.same)
      (fun Z hz=>near Z (List.mem_cons_of_mem _ hz))
    exact ⟨t++u,path.trans last,by rw [List.length_append,et,eu,List.length_cons]; omega,
      fun Z hz=>(List.mem_append.mp hz).elim (bt Z) (bu Z)⟩
  | right i j hi hj ne k late s _ ih =>
    obtain ⟨t,path,et,bt⟩ := H.lift_right_scaled data rp r1 bp cp ep v supplier sameS sameR
      (near _ List.mem_cons_self) i j hi hj ne k late s
    obtain ⟨u,last,eu,bu⟩ := ih (supplier.trans path.same)
      (fun Z hz=>near Z (List.mem_cons_of_mem _ hz))
    exact ⟨t++u,path.trans last,by rw [List.length_append,et,eu,List.length_cons]; omega,
      fun Z hz=>(List.mem_append.mp hz).elim (bt Z) (bu Z)⟩

#print axioms lift_scaled_route
end ProtectedHub
end SFTDimension.HubChart
