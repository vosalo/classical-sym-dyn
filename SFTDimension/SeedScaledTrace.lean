import SFTDimension.SeedScaledCompletion
import SFTDimension.WeightedNormalEndpoint
import SFTDimension.RectEmbeddedTrace

/-! A weighted analytic trace compiles into actual signed graph
coordinates. Analytic weights are column weights, so reflection
reverses the side of every atom. The analytic right multiplier is
inverted on presentations and hence also reverses its sign. -/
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

/-- All visited vertices, including the endpoint, have the same
specified weighted delay and cap. -/
inductive ScaledAnalyticTrace (F G : M K a) (w : Fin a→Nat) (h : Nat) (E : K) :
    Unit K a r → Unit K a r → Prop where
  | start : WM (fun _=>0) w h (F -ₘ G) → Discount r.val E w (F -ₘ G) →
      ScaledAnalyticTrace F G w h E 1 1
  | move {u v u' v'} : ScaledAnalyticTrace F G w h E u v →
      Atom (WeightedAtom (h+h) w) u v u' v' →
      WM (fun _=>0) w h (presentation F u' v' -ₘ G) →
      Discount r.val E w (presentation F u' v' -ₘ G) →
      ScaledAnalyticTrace F G w h E u' v'

theorem ScaledAnalyticTrace.vertex {F G : M K a} {w : Fin a→Nat} {E : K} {u v : Unit K a r}
    (t : ScaledAnalyticTrace F G w h E u v) :
    WM (fun _=>0) w h (presentation F u v -ₘ G) ∧ Discount r.val E w (presentation F u v -ₘ G) := by
  cases t with
  | start l c => rw [presentation_one]; exact ⟨l,c⟩
  | move _ _ l c => exact ⟨l,c⟩

theorem ScaledAnalyticTrace.initial {F G : M K a} {w : Fin a→Nat} {E : K} {u v : Unit K a r}
    (t : ScaledAnalyticTrace F G w h E u v) :
    WM (fun _=>0) w h (F -ₘ G) ∧ Discount r.val E w (F -ₘ G) := by
  induction t with
  | start l c => exact ⟨l,c⟩
  | move _ _ _ _ ih => exact ih

theorem SourceScaledNear.rebase {A B Z : M Int d} {e c : K}
    (rp : 0≤r.val) (p : SourceScaledNear w h r.val e B Z)
    (q : SourceScaledNear w h r.val c B A) :
    SourceScaledNear w h r.val (e+c) A Z := by
  have eq : Z -ₘ A=(Z -ₘ B) +ₘ neg (A -ₘ B) := by
    funext i j n; simp only [add,sub,neg]; omega
  constructor
  · rw [eq]; exact p.delayed.add q.delayed.neg
  · rw [eq,sc_add,sc_neg]
    exact p.discount.add rp q.discount.neg

def reflectedPad (f : Fin a→Fin d) (A : M Int a) : M Int d := transM (pad f A)

theorem reflectedPad_comp (f : Fin a→Fin d) (inj : Function.Injective f) (A B : M Int a) :
    reflectedPad f (A ⊙ B)=reflectedPad f B ⊙ reflectedPad f A := by
  unfold reflectedPad; rw [pad_comp f inj,transM_comp]

theorem reflectedPad_sparse (f : Fin a→Fin d) (inj : Function.Injective f)
    (i j : Fin a) (x : Nat→Int) :
    reflectedPad f (I +ₘ sparse i j x)=I +ₘ sparse (f j) (f i) x := by
  unfold reflectedPad
  rw [pad_sparse f inj]
  funext u v n
  unfold transM add I identity sparse
  by_cases q : u=v
  · subst v; simp [and_comm]
  · rw [if_neg q,if_neg (Ne.symm q)]
    by_cases p : v=f i ∧ u=f j
    · simp [p]
    · have p' : ¬(u=f j ∧ v=f i) := fun z=>p ⟨z.2,z.1⟩
      simp [p,p']

theorem sc_reflectedPad (f : Fin a→Fin d) (A B : M Int a) :
    sc (K:=K) (reflectedPad f A -ₘ reflectedPad f B)=castMatrix (K:=K) (pad f A -ₘ pad f B) := rfl

theorem pad_sub_inside (f : Fin a→Fin d) (inj : Function.Injective f)
    (A B : M Int a) (i j : Fin a) :
    (pad f A -ₘ pad f B) (f i) (f j)=(A -ₘ B) i j := by
  funext n
  unfold sub add neg
  rw [pad_inside f inj,pad_inside f inj]

theorem pad_sub_outside (f : Fin a→Fin d) (A B : M Int a) (i j : Fin d)
    (out : (¬∃ k,f k=i) ∨ (¬∃ k,f k=j)) :
    (pad f A -ₘ pad f B) i j=fun _=>0 := by
  funext n; unfold sub add neg
  rw [pad_outside f A _ _ out,pad_outside f B _ _ out]
  omega

theorem reflectedPad_near (f : Fin a→Fin d) (inj : Function.Injective f)
    {A B : M Int a} {E : K} (ep : 0≤E)
    (late : WM (fun _=>0) (fun j=>w (f j)) h (castMatrix (K:=K) (A -ₘ B)))
    (cap : Discount r.val E (fun j=>w (f j)) (castMatrix (K:=K) (A -ₘ B))) :
    SourceScaledNear w h r.val E (reflectedPad f B) (reflectedPad f A) := by
  classical
  constructor
  · intro i j n hn
    change (pad f A -ₘ pad f B) i j n=0
    by_cases hi : ∃ k,f k=i
    · obtain ⟨i,rfl⟩ := hi
      by_cases hj : ∃ k,f k=j
      · obtain ⟨j,rfl⟩ := hj
        rw [pad_sub_inside f inj]
        have t := late i j n hn
        change ((sub A B i j n:Int):K)=0 at t
        have z : ((sub A B i j n:Int):K)=((0:Int):K) := by rw [t,Ring.intCast_zero]
        have eq := OrderedRing.le_of_intCast_le_intCast _ _ (show ((sub A B i j n:Int):K)≤((0:Int):K) by rw [z]; exact IsPreorder.le_refl _)
        have eq' := OrderedRing.le_of_intCast_le_intCast _ _ (show ((0:Int):K)≤((sub A B i j n:Int):K) by rw [z]; exact IsPreorder.le_refl _)
        exact Int.le_antisymm eq eq'
      · rw [pad_sub_outside f A B _ _ (Or.inr hj)]
    · rw [pad_sub_outside f A B _ _ (Or.inl hi)]
  · rw [sc_reflectedPad]
    intro n i j
    by_cases hi : ∃ k,f k=i
    · obtain ⟨i,rfl⟩ := hi
      by_cases hj : ∃ k,f k=j
      · obtain ⟨j,rfl⟩ := hj
        have eq : castMatrix (K:=K) (pad f A -ₘ pad f B) (f i) (f j)=
            castMatrix (K:=K) (A -ₘ B) i j := by
          funext n; unfold castMatrix castLabel
          rw [pad_sub_inside f inj]
        rw [eq]; exact cap n i j
      · have eq : castMatrix (K:=K) (pad f A -ₘ pad f B) (f i) j=fun _=>0 := by
          funext n; unfold castMatrix castLabel
          rw [pad_sub_outside f A B _ _ (Or.inr hj),Ring.intCast_zero]
        rw [eq,SeriesDeterminant.mass_zero]
        exact OrderedRing.mul_nonneg ep (power_nonneg r.property _)
    · have eq : castMatrix (K:=K) (pad f A -ₘ pad f B) i j=fun _=>0 := by
        funext n; unfold castMatrix castLabel
        rw [pad_sub_outside f A B _ _ (Or.inl hi),Ring.intCast_zero]
      rw [eq,SeriesDeterminant.mass_zero]
      exact OrderedRing.mul_nonneg ep (power_nonneg r.property _)

#print axioms reflectedPad_near
namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

theorem ScaledLogicalRoute.trans {A B C : M Int d} {l t : List (M Int d)}
    (p : H.ScaledLogicalRoute w h A B l) (q : H.ScaledLogicalRoute w h B C t) :
    H.ScaledLogicalRoute w h A C (l++t) := by
  induction p with
  | nil => exact q
  | left i j hi hj ne k late s _ ih => exact .left i j hi hj ne k late s (ih q)
  | right i j hi hj ne k late s _ ih => exact .right i j hi hj ne k late s (ih q)

theorem embedded_scaled_logical {F G : M Int a} {E : K} {u v : Unit K a r}
    (f : Fin a → Fin d) (inj : Function.Injective f) (act : ∀ i, T.Active (f i))
    (ep : 0≤E)
    (t : ScaledAnalyticTrace (castMatrix (K:=K) F) (castMatrix G) (fun j=>w (f j)) h E u v) :
    ∃ A l, H.ScaledLogicalRoute w h (reflectedPad f F) (reflectedPad f A) l ∧
      castMatrix (K:=K) A = presentation (castMatrix F) u v ∧
      (∀ Z∈l, SourceScaledNear w h r.val E (reflectedPad f G) Z) := by
  induction t with
  | start _ _ => exact ⟨F,[],.nil _,(presentation_one _).symm,fun _ e=>False.elim (List.not_mem_nil e)⟩
  | @move u v u' v' t step _ _ ih =>
    obtain ⟨A,l,path,e,bd⟩ := ih
    obtain ⟨now,ncap⟩ := t.vertex
    rw [←e,←cast_sub] at now ncap
    have enow := reflectedPad_near (r:=r) f inj ep now ncap
    cases step with
    | @left g hg =>
      obtain ⟨i,j,ne,k,late,s,rfl⟩ := hg
      let B := (I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ A
      have ne' : f i≠f j := fun z=>ne (inj z)
      have endeq : reflectedPad f B=reflectedPad f A ⊙ (I +ₘ sparse (f j) (f i) (atom (K:=Int) k s)) := by
        unfold B; rw [reflectedPad_comp f inj,reflectedPad_sparse f inj]
      refine ⟨B,l++[reflectedPad f A],path.trans H (.right (f j) (f i) (act j) (act i) (Ne.symm ne') k (by omega) s
        (show H.ScaledLogicalRoute w h _ (reflectedPad f B) [] by rw [endeq]; exact .nil _)),?_,?_⟩
      · unfold B presentation
        rw [cast_comp,cast_field_root (r:=r) i j ne,e]
        change (atomUnit (r:=r) i j ne k s).f ⊙ (u.f ⊙ (castMatrix F ⊙ v.g)) =
          ((atomUnit (r:=r) i j ne k s).f ⊙ u.f) ⊙ (castMatrix F ⊙ v.g)
        exact (mul_assocM ..).symm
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
      refine ⟨B,l++[reflectedPad f A],path.trans H (.left (f j) (f i) (act j) (act i) (Ne.symm ne') k (by omega) (!s)
        (show H.ScaledLogicalRoute w h _ (reflectedPad f B) [] by rw [endeq]; exact .nil _)),?_,?_⟩
      · unfold B presentation
        rw [cast_comp,cast_field_inverse (r:=r) i j ne,e]
        change (u.f ⊙ (castMatrix F ⊙ v.g)) ⊙ (atomUnit (r:=r) i j ne k s).g =
          u.f ⊙ (castMatrix F ⊙ (v.g ⊙ (atomUnit (r:=r) i j ne k s).g))
        simp only [mul_assocM]
      · intro Z hZ
        rcases List.mem_append.mp hZ with g|g
        · exact bd Z g
        · obtain rfl := List.mem_singleton.mp g; exact enow

/-- The target reference may differ from the entrance. The two
discounted errors add when rebasing the path to its actual entrance. -/
theorem embedded_scaled_endpoint {F G : M Int a} {E : K} {u v : Unit K a r}
    (f : Fin a→Fin d) (inj : Function.Injective f) (act : ∀ i,T.Active (f i))
    (ep : 0≤E)
    (t : ScaledAnalyticTrace (castMatrix (K:=K) F) (castMatrix G) (fun j=>w (f j)) h E u v)
    (target : presentation (castMatrix F) u v=castMatrix G) :
    ∃ l,H.ScaledLogicalRoute w h (reflectedPad f F) (reflectedPad f G) l ∧
        ∀Z∈l,SourceScaledNear w h r.val (E+E) (reflectedPad f F) Z := by
  obtain ⟨A,l,path,e,bd⟩ := H.embedded_scaled_logical f inj act ep t
  rw [target] at e
  have eq := castMatrix_injective_field e
  rw [eq] at path
  obtain ⟨dl,dc⟩ := t.initial
  rw [←cast_sub] at dl dc
  have p := reflectedPad_near (r:=r) f inj ep dl dc
  exact ⟨l,path,fun Z hz=>(bd Z hz).rebase r.property p⟩

/-- Composition of the analytic-to-integral adapter and the shifted
physical compiler. No SFT time rescaling is involved. -/
theorem scaled_analytic_conjugate (J : Layout d) {R Q : Counts d}
    {i j C : Nat} {U : Mat i i} {W : Mat j j} {ui : i≤d} {wj : j≤d}
    {F G : M Int a} {b c E : K} {u v : Unit K a r}
    (f : Fin a→Fin d) (inj : Function.Injective f) (act : ∀ i,T.Active (f i))
    (radius : r.val=supplyFieldWeight (K:=K) J)
    (src : Move (Rectangle.unit U ui) (lab (J.old R)))
    (dst : Move (Rectangle.unit W wj) (lab (J.old Q)))
    (res : J.Reserves R) (q : J.Reserves Q)
    (hs : H.bridge.src=J.s)
    (start : H.frame (reflectedPad f F)=sub I (adjacency (J.table R)))
    (finish : H.frame (reflectedPad f G)=sub I (adjacency (J.table Q)))
    (t : ScaledAnalyticTrace (castMatrix (K:=K) F) (castMatrix G) (fun j=>w (f j)) (h+C) E u v)
    (target : presentation (castMatrix F) u v=castMatrix G)
    (data : H.ScaledFrame w (supplyFieldWeight (K:=K) J) b c (reflectedPad f F))
    (bp : 0≤b) (cp : 0≤c) (ep : 0≤E)
    (poly : Polynomial V)
    (supplier : SupplierRow H.bridge.src H.physical (H.frame (reflectedPad f F)))
    (sameS : ∀ p q : Fin 4,V H.bridge.src (H.marked p)=V H.bridge.src (H.marked q))
    (sameR : ∀ p q : Fin 4,V H.bridge.dst (H.marked p)=V H.bridge.dst (H.marked q))
    (offset : ∀i,J.seed i≤w i+C)
    (localBound : ∀j,J.F.threshold 1 0 (J.duration j)<h)
    (hh : 0<h)
    (budget : H.scaledEnvelope (supplyFieldWeight (K:=K) J) b c (E+E) w (h+C)≤(supplyFieldWeight (K:=K) J)^C) :
    Topology.Conjugate U W := by
  obtain ⟨l,path,near⟩ := H.embedded_scaled_endpoint f inj act ep t target
  rw [radius] at near
  exact H.scaled_compile_conjugate J src dst res q hs start finish path data
    bp cp (by grind) poly supplier sameS sameR near offset localBound hh budget

#print axioms embedded_scaled_logical
#print axioms scaled_analytic_conjugate
end ProtectedHub
end SFTDimension.HubChart
