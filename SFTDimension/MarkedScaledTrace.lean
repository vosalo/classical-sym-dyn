import SFTDimension.MarkedRouteProduct
import SFTDimension.SeedScaledTrace

/-! 
Retain the actual scaled root factorization and its chronological
right matrix product. Copies the quantitative arguments from
SeedScaledPhysicalRoute and SeedScaledTrace without changing bounds.
-/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick power_nonneg)
open Rectangle Rectangle.Positive RankFreeCapNorm RankFreeDiscountNorm
open RankFreeEntryDet RankFreeReferenceAdjugate AnalyticSpareBounds MarkedRouteProduct
open AnalyticRoots JointTracking AnalyticJointError ActiveBoard WeightedNormalEndpoint
open AsymmetricGridRounding
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {r b c e δ : K} {w : Fin d→Nat}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

theorem lift_left_scaled_tracked {A F : M Int d}
    (data : H.ScaledFrame w r b c F)
    (rp : 0≤r) (r1 : r≤1) (bp : 0≤b) (cp : 0≤c) (ep : 0≤e)
    (v : Polynomial V)
    (near : SourceScaledNear w h r e F A)
    (i j : Fin d) (hi : T.Active i) (hj : T.Active j) (ne : i≠j)
    (k : Nat) (late : h+h+w i≤k) (s : Bool) :
    ∃ t v, RightTracked H.bridge.src h (H.frame A)
        (H.frame ((I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ A)) t v ∧
      products v=I ∧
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
  have path := four_left_tracked Z X Y H.bridge.src xr yr xp yp halves.1.unweighted halves.2.1.unweighted xs ys
  change RightTracked H.bridge.src h Z ((I +ₘ X) ⊙ Z3) [Z,Z1,Z2,Z3]
    [fun _=>0,fun _=>0,fun _=>0,fun _=>0] at path
  have fin : (I +ₘ X) ⊙ Z3 =
      H.frame ((I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ A) := by
    unfold Z3 Z2 Z1 Z
    simp only [←mul_assocM]
    rw [eq,atom_mul_power k (h+w i) s (by omega),←H.frame_left]
  rw [fin] at path
  refine ⟨_,_,path,leftFour_product,rfl,?_⟩
  intro W hw
  obtain ⟨n,hn,burst⟩ := four_left_scaled_prefixes halves.1 halves.2.1 halves.2.2.1 halves.2.2.2 W hw
  exact H.scaled_prefix_near data rp bp cp ep near hn burst

theorem lift_right_scaled_tracked {A F : M Int d}
    (data : H.ScaledFrame w r b c F) (hh : 0<h)
    (rp : 0≤r) (r1 : r≤1) (bp : 0≤b) (cp : 0≤c) (ep : 0≤e)
    (v : Polynomial V)
    (supplier : SupplierRow H.bridge.src H.physical (H.frame A))
    (sameS : ∀ p q : Fin 4, V H.bridge.src (H.marked p) = V H.bridge.src (H.marked q))
    (sameR : ∀ p q : Fin 4, V H.bridge.dst (H.marked p) = V H.bridge.dst (H.marked q))
    (near : SourceScaledNear w h r e F A)
    (i j : Fin d) (hi : T.Active i) (hj : T.Active j) (ne : i≠j)
    (k : Nat) (late : h+h+w i≤k) (s : Bool) :
    ∃ t v, RightTracked H.bridge.src h (H.frame A)
        (H.frame (A ⊙ (I +ₘ sparse i j (atom (K:=Int) k s)))) t v ∧
      products v=transposeM (H.Pright ⊙ (I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ H.PrightInv) ∧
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
  have path := four_right_tracked Z X Y H.bridge.src xr yr xp yp halves.1.unweighted halves.2.1.unweighted
    (right_protect_transfer supplier xs) (right_protect_transfer supplier ys)
  change RightTracked H.bridge.src h Z (Z3 ⊙ (I -ₘ Y)) [Z,Z1,Z2,Z3]
    (rightFourCoeffs X Y) at path
  have fin : Z3 ⊙ (I -ₘ Y) =
      H.frame (A ⊙ (I +ₘ sparse i j (atom (K:=Int) k s))) := by
    unfold Z3 Z2 Z1 Z
    rw [mul_assocM (H.frame A) (I +ₘ X),mul_assocM (H.frame A),mul_assocM (H.frame A)]
    rw [eq,atom_mul_power k (h+w i) s (by omega),←H.frame_right]
  rw [fin] at path
  have prod : products (rightFourCoeffs X Y)=transposeM
      (H.Pright ⊙ (I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ H.PrightInv) := by
    rw [rightFour_product X Y
      (fun i j=>halves.1.unweighted i j 0 hh)
      (fun i j=>halves.2.1.unweighted i j 0 hh)]
    rw [eq,atom_mul_power k (h+w i) s (by omega)]
    rw [mul_add_right,mul_add_left,right_id,H.inverse.2.2.1]
  refine ⟨_,_,path,prod,rfl,?_⟩
  intro W hw
  obtain ⟨n,hn,burst⟩ := four_right_scaled_prefixes halves.1 halves.2.1 halves.2.2.1 halves.2.2.2 W hw
  exact H.scaled_prefix_near data rp bp cp ep near hn burst

/-- Product is the chronological ROW right product in logical
physical coordinates. Indexed by actual atom data rather than inferred
from two endpoint presentations. -/
inductive ScaledLogicalMarked (H : ProtectedHub L T V) (w : Fin d→Nat) (h : Nat) :
    M Int d → M Int d → List (M Int d) → M Int d → Prop where
  | nil (A) : ScaledLogicalMarked H w h A A [] I
  | left {A B l R} (i j : Fin d) (hi : T.Active i) (hj : T.Active j) (ne : i≠j)
      (k : Nat) (late : h+h+w i≤k) (s : Bool)
      (rest : ScaledLogicalMarked H w h ((I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ A) B l R) :
      ScaledLogicalMarked H w h A B (A::l) R
  | right {A B l R} (i j : Fin d) (hi : T.Active i) (hj : T.Active j) (ne : i≠j)
      (k : Nat) (late : h+h+w i≤k) (s : Bool)
      (rest : ScaledLogicalMarked H w h (A ⊙ (I +ₘ sparse i j (atom (K:=Int) k s))) B l R) :
      ScaledLogicalMarked H w h A B (A::l) ((I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ R)

theorem ScaledLogicalMarked.trans {A B C : M Int d} {l t : List (M Int d)}
    {R S : M Int d} (p : H.ScaledLogicalMarked w h A B l R)
    (q : H.ScaledLogicalMarked w h B C t S) :
    H.ScaledLogicalMarked w h A C (l++t) (R⊙S) := by
  induction p with
  | nil => rw [left_id]; exact q
  | left i j hi hj ne k late s _ ih =>
    exact .left i j hi hj ne k late s (ih q)
  | right i j hi hj ne k late s _ ih =>
    rw [mul_assocM]
    exact .right i j hi hj ne k late s (ih q)

theorem chart_word_mul (P Q R S : M Int d) (h : Q⊙P=I) :
    (P⊙R⊙Q) ⊙ (P⊙S⊙Q)=P⊙(R⊙S)⊙Q := by
  simp only [mul_assocM]
  rw [←mul_assocM Q P,h,left_id]

/-- Every retained logical right product becomes the prescribed chart
conjugate of that product. Notice the transpose at the final free
column-coordinate readout. -/
theorem lift_scaled_marked_route {A B F : M Int d}
    {l : List (M Int d)} {R : M Int d}
    (route : H.ScaledLogicalMarked w h A B l R)
    (data : H.ScaledFrame w r b c F) (hh : 0<h)
    (rp : 0≤r) (r1 : r≤1) (bp : 0≤b) (cp : 0≤c) (ep : 0≤e)
    (v : Polynomial V)
    (supplier : SupplierRow H.bridge.src H.physical (H.frame A))
    (sameS : ∀ p q : Fin 4, V H.bridge.src (H.marked p) = V H.bridge.src (H.marked q))
    (sameR : ∀ p q : Fin 4, V H.bridge.dst (H.marked p) = V H.bridge.dst (H.marked q))
    (near : ∀Z∈l,SourceScaledNear w h r e F Z) :
    ∃ t coeff, RightTracked H.bridge.src h (H.frame A) (H.frame B) t coeff ∧
      products coeff=transposeM (H.Pright⊙R⊙H.PrightInv) ∧ t.length=4*l.length ∧
      ∀ Z∈t, SourceScaledNear w h r (H.scaledEnvelope r b c e w h) (H.frame F) Z := by
  induction route with
  | nil =>
    refine ⟨[],[],.nil _,?_,rfl,fun _ e=>False.elim (List.not_mem_nil e)⟩
    change I=transposeM (H.Pright⊙I⊙H.PrightInv)
    rw [right_id,H.inverse.2.2.1,transpose_I]
  | left i j hi hj ne k late s _ ih =>
    obtain ⟨t,c,path,hc,et,bt⟩ := H.lift_left_scaled_tracked data rp r1 bp cp ep v
      (near _ List.mem_cons_self) i j hi hj ne k late s
    obtain ⟨u,d,last,hd,eu,bu⟩ := ih (supplier.trans path.forget.same)
      (fun Z hz=>near Z (List.mem_cons_of_mem _ hz))
    refine ⟨t++u,c++d,tracked_trans path last,?_,
      by rw [List.length_append,et,eu,List.length_cons]; omega,
      fun Z hz=>(List.mem_append.mp hz).elim (bt Z) (bu Z)⟩
    rw [products_append,hc,right_id,hd]
  | right i j hi hj ne k late s _ ih =>
    obtain ⟨t,c,path,hc,et,bt⟩ := H.lift_right_scaled_tracked data hh rp r1 bp cp ep v
      supplier sameS sameR (near _ List.mem_cons_self) i j hi hj ne k late s
    obtain ⟨u,d,last,hd,eu,bu⟩ := ih (supplier.trans path.forget.same)
      (fun Z hz=>near Z (List.mem_cons_of_mem _ hz))
    refine ⟨t++u,c++d,tracked_trans path last,?_,
      by rw [List.length_append,et,eu,List.length_cons]; omega,
      fun Z hz=>(List.mem_append.mp hz).elim (bt Z) (bu Z)⟩
    rw [products_append,hc,hd,←transpose_comp,chart_word_mul _ _ _ _ H.inverse.2.2.2]

end ProtectedHub
end SFTDimension.HubChart

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open AnalyticRoots JointTracking AnalyticJointError ActiveBoard WeightedNormalEndpoint
open RankFreeCapNorm RankFreeDiscountNorm AsymmetricGridRounding Rectangle Rectangle.Positive
open IntegralRounding (power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {a d h : Nat} {r : {x : K // 0≤x}} {w : Fin d→Nat}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

/-- Retain an integral U0 implementing the analytic left unit before
padding. Reflection reverses order. In the logical physical route
every analytic left update becomes a right step; every analytic right
update contributes identity to the tracked right product. -/
theorem embedded_scaled_marked {F G : M Int a} {E : K} {u v : Unit K a r}
    (f : Fin a → Fin d) (inj : Function.Injective f) (act : ∀ i, T.Active (f i))
    (ep : 0≤E)
    (t : ScaledAnalyticTrace (castMatrix (K:=K) F) (castMatrix G) (fun j=>w (f j)) h E u v) :
    ∃ A l U0, H.ScaledLogicalMarked w h (reflectedPad f F) (reflectedPad f A) l
        (reflectedPad f U0) ∧
      castMatrix (K:=K) A = presentation (castMatrix F) u v ∧
      castMatrix (K:=K) U0 = u.f ∧
      (∀ Z∈l, SourceScaledNear w h r.val E (reflectedPad f G) Z) := by
  induction t with
  | start _ _ =>
    refine ⟨F,[],I,?_,(presentation_one _).symm,?_,
      fun _ e=>False.elim (List.not_mem_nil e)⟩
    · unfold reflectedPad
      rw [pad_I]
      change H.ScaledLogicalMarked w h _ _ [] (transposeM I)
      rw [transpose_I]
      exact .nil _
    · rw [cast_I]
      rfl
  | @move u v u' v' t step _ _ ih =>
    obtain ⟨A,l,U0,path,e,mark,bd⟩ := ih
    obtain ⟨now,ncap⟩ := t.vertex
    rw [←e,←cast_sub] at now ncap
    have enow := reflectedPad_near (r:=r) f inj ep now ncap
    cases step with
    | @left g hg =>
      obtain ⟨i,j,ne,k,late,s,rfl⟩ := hg
      let g0 : M Int a := I +ₘ sparse i j (atom (K:=Int) k s)
      let B := g0 ⊙ A
      have ne' : f i≠f j := fun z=>ne (inj z)
      have endeq : reflectedPad f B=reflectedPad f A ⊙ (I +ₘ sparse (f j) (f i) (atom (K:=Int) k s)) := by
        unfold B g0
        rw [reflectedPad_comp f inj,reflectedPad_sparse f inj]
      have one : H.ScaledLogicalMarked w h (reflectedPad f A) (reflectedPad f B)
          [reflectedPad f A] ((I +ₘ sparse (f j) (f i) (atom (K:=Int) k s))⊙I) :=
        .right (f j) (f i) (act j) (act i) (Ne.symm ne') k (by omega) s
          (show H.ScaledLogicalMarked w h _ (reflectedPad f B) [] I by rw [endeq]; exact .nil _)
      have composed := ScaledLogicalMarked.trans H path one
      rw [right_id,←reflectedPad_sparse f inj,←reflectedPad_comp f inj] at composed
      refine ⟨B,l++[reflectedPad f A],g0⊙U0,composed,?_,?_,?_⟩
      · unfold B g0 presentation
        rw [cast_comp,cast_field_root (r:=r) i j ne,e]
        change (atomUnit (r:=r) i j ne k s).f ⊙ (u.f ⊙ (castMatrix F ⊙ v.g)) =
          ((atomUnit (r:=r) i j ne k s).f ⊙ u.f) ⊙ (castMatrix F ⊙ v.g)
        exact (mul_assocM ..).symm
      · unfold g0
        rw [cast_comp,cast_field_root (r:=r) i j ne,mark]
        rfl
      · intro Z hZ
        rcases List.mem_append.mp hZ with g|g
        · exact bd Z g
        · obtain rfl := List.mem_singleton.mp g; exact enow
    | @right g hg =>
      obtain ⟨i,j,ne,k,late,s,rfl⟩ := hg
      let B := A ⊙ (I +ₘ sparse i j (atom (K:=Int) k (!s)))
      have ne' : f i≠f j := fun z=>ne (inj z)
      have endeq : reflectedPad f B=(I +ₘ sparse (f j) (f i) (atom (K:=Int) k (!s))) ⊙ reflectedPad f A := by
        unfold B; rw [reflectedPad_comp f inj,reflectedPad_sparse f inj]
      have one : H.ScaledLogicalMarked w h (reflectedPad f A) (reflectedPad f B)
          [reflectedPad f A] I :=
        .left (f j) (f i) (act j) (act i) (Ne.symm ne') k (by omega) (!s)
          (show H.ScaledLogicalMarked w h _ (reflectedPad f B) [] I by rw [endeq]; exact .nil _)
      have composed := ScaledLogicalMarked.trans H path one
      rw [right_id] at composed
      refine ⟨B,l++[reflectedPad f A],U0,composed,?_,mark,?_⟩
      · unfold B presentation
        rw [cast_comp,cast_field_inverse (r:=r) i j ne,e]
        change (u.f ⊙ (castMatrix F ⊙ v.g)) ⊙ (atomUnit (r:=r) i j ne k s).g =
          u.f ⊙ (castMatrix F ⊙ (v.g ⊙ (atomUnit (r:=r) i j ne k s).g))
        simp only [mul_assocM]
      · intro Z hZ
        rcases List.mem_append.mp hZ with g|g
        · exact bd Z g
        · obtain rfl := List.mem_singleton.mp g; exact enow

theorem embedded_scaled_marked_endpoint {F G : M Int a} {E : K} {u v : Unit K a r}
    (f : Fin a→Fin d) (inj : Function.Injective f) (act : ∀ i,T.Active (f i))
    (ep : 0≤E)
    (t : ScaledAnalyticTrace (castMatrix (K:=K) F) (castMatrix G) (fun j=>w (f j)) h E u v)
    (target : presentation (castMatrix F) u v=castMatrix G) :
    ∃ l U0,H.ScaledLogicalMarked w h (reflectedPad f F) (reflectedPad f G) l
        (reflectedPad f U0) ∧ castMatrix (K:=K) U0=u.f ∧
        ∀Z∈l,SourceScaledNear w h r.val (E+E) (reflectedPad f F) Z := by
  obtain ⟨A,l,U0,path,e,mark,bd⟩ := H.embedded_scaled_marked f inj act ep t
  rw [target] at e
  have eq := castMatrix_injective_field e
  rw [eq] at path
  obtain ⟨dl,dc⟩ := t.initial
  rw [←cast_sub] at dl dc
  have p := reflectedPad_near (r:=r) f inj ep dl dc
  exact ⟨l,U0,path,mark,fun Z hz=>(bd Z hz).rebase r.property p⟩

#print axioms lift_right_scaled_tracked
#print axioms lift_scaled_marked_route
#print axioms embedded_scaled_marked_endpoint
end ProtectedHub
end SFTDimension.HubChart
