import SFTDimension.RectPhysicalLocalClose
import SFTDimension.CoreComparisonResidual

/-!
A finite signed rectangle word can be controlled by a bounded-size model
even when the full physical board grows. We estimate the model only in
the directions actually used by the word, and keep both the model error
and the higher-precision tail separate. No sum of the signed label masses
over *all possible graph edges* is required.
-/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
attribute [local instance] Semiring.natCast Ring.intCast
variable {d h N : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

section Support
variable {K : Type} [CommRing K] (P : Fin d → Prop)

theorem board_zero : BoardSupported P (Z : M K d) := fun _ _ _ _=>rfl

theorem board_add {A B : M K d} (a : BoardSupported P A) (b : BoardSupported P B) :
    BoardSupported P (A +ₘ B) := by
  intro i j n e; simp [add,a _ _ _ e,b _ _ _ e,add_zero]

theorem board_neg {A : M K d} (a : BoardSupported P A) : BoardSupported P (neg A) := by
  intro i j n e; simp [neg,a _ _ _ e,AddCommGroup.neg_zero]

theorem board_mul {A B : M K d} (a : BoardSupported P A) (b : BoardSupported P B) :
    BoardSupported P (A ⊙ B) := by
  intro i j n e
  apply sum_zero
  intro k
  rcases e with ei|ej
  · have eq : A i k = fun _=>0 := funext (fun n=>a _ _ n (Or.inl ei))
    rw [eq,zero_left]
  · have eq : B k j = fun _=>0 := funext (fun n=>b _ _ n (Or.inr ej))
    rw [eq,SeriesInverse.comm,zero_left]

end Support
section Algebra
variable {K : Type} [CommRing K]
theorem delay_add {A B : M K d} (a : SeriesDeterminant.Delayed h A) (b : SeriesDeterminant.Delayed h B) :
    SeriesDeterminant.Delayed h (A +ₘ B) := by
  intro i j n e; simp [add,a _ _ _ e,b _ _ _ e,add_zero]
theorem delay_negM {A : M K d} (a : SeriesDeterminant.Delayed h A) : SeriesDeterminant.Delayed h (neg A) := by
  intro i j n e; simp [neg,a _ _ _ e,AddCommGroup.neg_zero]
theorem add_sub_split' (A B C : M K d) : (A +ₘ B) -ₘ C = (A -ₘ C) +ₘ B := by
  funext i j n; simp [add,sub,neg]; grind
theorem reconstruct (A B : M K d) : A = B +ₘ (A -ₘ B) := by
  funext i j n; simp [add,sub,neg]; grind
theorem left_error_update (F G Y : M K d) :
    ((I +ₘ Y) ⊙ G) -ₘ F = ((G -ₘ F) +ₘ (Y ⊙ F)) +ₘ (Y ⊙ (G -ₘ F)) := by
  rw [mul_add_left,left_id,add_sub_split']
  conv => lhs; rhs; rw [reconstruct G F,mul_add_right]
  funext i j n; simp [add]; grind
theorem right_error_update (F G Y : M K d) :
    (G ⊙ (I +ₘ Y)) -ₘ F = ((G -ₘ F) +ₘ (F ⊙ Y)) +ₘ ((G -ₘ F) ⊙ Y) := by
  rw [mul_add_right,right_id,add_sub_split']
  conv => lhs; rhs; rw [reconstruct G F,mul_add_left]
  funext i j n; simp [add]; grind
end Algebra

structure PhysicalFactor (d : Nat) where
  left : Bool
  Y : M Int d

namespace PhysicalFactor
variable (f : PhysicalFactor d)

def act (A : M Int d) : M Int d :=
  if f.left then (I +ₘ f.Y) ⊙ A else A ⊙ (I +ₘ f.Y)
def inc (A : M Int d) : M Int d :=
  if f.left then f.Y ⊙ A else A ⊙ f.Y

theorem act_eq (A : M Int d) : f.act A = A +ₘ f.inc A := by
  unfold act inc
  split
  · rw [mul_add_left,left_id]
  · rw [mul_add_right,right_id]

theorem inc_add (A B : M Int d) : f.inc (A +ₘ B) = f.inc A +ₘ f.inc B := by
  unfold inc; split
  · rw [mul_add_right]
  · rw [mul_add_left]

theorem inc_sub (A B : M Int d) : f.inc (A -ₘ B) = f.inc A -ₘ f.inc B := by
  unfold inc; split
  · rw [mul_sub_right]
  · rw [mul_sub_left]

theorem action_sub (A B : M Int d) : f.act A -ₘ f.act B = f.act (A -ₘ B) := by
  unfold act; split
  · rw [mul_sub_right]
  · rw [mul_sub_left]

theorem error_update (F G : M Int d) :
    f.act G -ₘ F = ((G -ₘ F)+ₘ f.inc F)+ₘ f.inc (G -ₘ F) := by
  unfold act inc; split
  · exact left_error_update _ _ _
  · exact right_error_update _ _ _

structure Good (F : M Int d) (P : Fin d → Prop) (h : Nat) (r δ q : Rat) : Prop where
  rect : Rectangular f.Y
  poly : Polynomial f.Y
  delay : SeriesDeterminant.Delayed h f.Y
  supportY : BoardSupported P f.Y
  supportInc : BoardSupported P (f.inc F)
  sizeY : NormBound r δ (castMatrix (K:=Rat) f.Y)
  sizeInc : NormBound r (δ*q) (castMatrix (K:=Rat) (f.inc F))

def Protect (s : Fin d) (A : M Int d) : Prop :=
  if f.left then (∀ j, f.Y s j = fun _=>0) else (∀ j, (A ⊙ f.Y) s j=fun _=>0)

theorem protect_transfer {s : Fin d} {A B : M Int d}
    (same : SupplierRow s A B) (p : f.Protect s A) : f.Protect s B := by
  unfold Protect at *
  by_cases hh : f.left=true
  · simp only [hh,if_true] at p ⊢; exact p
  · simp only [hh] at p ⊢; exact right_protect_transfer same p

theorem step {F A : M Int d} {P : Fin d → Prop} {r δ q : Rat} {s : Fin d}
    (g : f.Good F P h r δ q) (p : f.Protect s A) : MatrixStep s h A (f.act A) := by
  unfold act
  unfold Protect at p
  by_cases hh : f.left=true
  · simp only [hh,if_true] at p ⊢; exact .left g.rect g.poly g.delay p
  · simp only [hh] at p ⊢; exact .right g.rect g.poly g.delay p

theorem inc_delay (A : M Int d) (dY : SeriesDeterminant.Delayed h f.Y) : SeriesDeterminant.Delayed h (f.inc A) := by
  unfold inc
  split
  · exact delayed_comp_left dY _
  · exact delayed_comp_right dY _

theorem inc_supported {P : Fin d → Prop} {A : M Int d}
    (y : BoardSupported P f.Y) (a : BoardSupported P A) : BoardSupported P (f.inc A) := by
  unfold inc; split
  · exact board_mul P y a
  · exact board_mul P a y

theorem inc_norm {A : M Int d} {r e δ : Rat}
    (rp : 0≤r) (ep : 0≤e) (dp : 0≤δ)
    (y : NormBound r δ (castMatrix (K:=Rat) f.Y))
    (a : NormBound r e (castMatrix (K:=Rat) A)) :
    NormBound r (δ*e) (castMatrix (K:=Rat) (f.inc A)) := by
  unfold inc; split
  · rw [cast_comp]; exact norm_mul rp ep y a
  · rw [cast_comp,Rat.mul_comm]; exact norm_mul rp dp a y

theorem act_norm {A : M Int d} {r e δ : Rat}
    (rp : 0≤r) (ep : 0≤e) (dp : 0≤δ)
    (y : NormBound r δ (castMatrix (K:=Rat) f.Y))
    (a : NormBound r e (castMatrix (K:=Rat) A)) :
    NormBound r ((1+δ)*e) (castMatrix (K:=Rat) (f.act A)) := by
  rw [f.act_eq,cast_add]
  have z := norm_add rp a (f.inc_norm rp ep dp y a)
  exact norm_mono z (by grind)

end PhysicalFactor

/-- All prefix states (except the final state), with the same word used
on either the true physical graph or its simplified model. -/
def factorSources (w : List (PhysicalFactor d)) (A : M Int d) : List (M Int d) :=
  match w with
  | [] => []
  | f::l => A :: factorSources l (f.act A)
def factorEnd (w : List (PhysicalFactor d)) (A : M Int d) : M Int d :=
  match w with
  | [] => A
  | f::l => factorEnd l (f.act A)

theorem factorSources_len (w : List (PhysicalFactor d)) (A : M Int d) :
    (factorSources w A).length=w.length := by
  induction w generalizing A with
  | nil => rfl
  | cons _ l ih => simp [factorSources,ih]

theorem factorRoute {w : List (PhysicalFactor d)} {A F : M Int d} {s : Fin d} {P : Fin d → Prop}
    {r δ q : Rat} (good : ∀ f∈w, f.Good F P h r δ q)
    (protect : ∀ f∈w, f.Protect s A) :
    MatrixRoute s h A (factorEnd w A) (factorSources w A) := by
  induction w generalizing A with
  | nil => exact .nil _
  | cons f l ih =>
    have step := f.step (good f List.mem_cons_self) (protect f List.mem_cons_self)
    exact .cons step (ih (fun g hg=>good g (List.mem_cons_of_mem _ hg))
      (fun g hg=>g.protect_transfer step.same (protect g (List.mem_cons_of_mem _ hg))))

/-- State invariant with counted number of steps. -/
structure ModelInvariant (A F : M Int d) (P : Fin d → Prop) (h N : Nat)
    (r δ q b : Rat) (k : Nat) (B C : M Int d) : Prop where
  support : BoardSupported P (C -ₘ F)
  early : SeriesDeterminant.Delayed h (C -ₘ F)
  mass : NormBound r (rad δ k*q) (castMatrix (K:=Rat) (C -ₘ F))
  tailLate : SeriesDeterminant.Delayed N (B -ₘ C)
  tailMass : NormBound r ((1+δ)^k*b) (castMatrix (K:=Rat) (B -ₘ C))

namespace ModelInvariant
variable {A F B C : M Int d} {P : Fin d → Prop} {r δ q b : Rat} {k : Nat}

theorem advance (v : ModelInvariant A F P h N r δ q b k B C)
    (rp : 0≤r) (dp : 0≤δ) (qp : 0≤q) (bp : 0≤b)
    (f : PhysicalFactor d) (g : f.Good F P h r δ q) :
    ModelInvariant A F P h N r δ q b (k+1) (f.act B) (f.act C) := by
  have e := f.error_update F C
  have eq := f.action_sub B C
  have q0 : 0≤rad δ k*q := Rat.mul_nonneg (rad_nonneg dp _) qp
  have nb : 0≤((1+δ)^k*b) := Rat.mul_nonneg (Rat.pow_nonneg (by grind)) bp
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [e]; exact board_add P (board_add P v.support g.supportInc) (f.inc_supported g.supportY v.support)
  · rw [e]; exact delay_add (delay_add v.early (f.inc_delay F g.delay)) (f.inc_delay _ g.delay)
  · rw [e,cast_add,cast_add]
    have z := norm_add rp (norm_add rp v.mass g.sizeInc) (f.inc_norm rp q0 dp g.sizeY v.mass)
    have ee : rad δ (k+1)*q = rad δ k*q + δ*q + δ*(rad δ k*q) := by
      rw [rad_add,show rad δ 1=δ by unfold rad; rw [pow_one]; grind]
      grind
    rw [ee]; exact z
  · rw [eq,f.act_eq]
    refine delay_add v.tailLate ?_
    unfold PhysicalFactor.inc
    split
    · exact delayed_comp_right v.tailLate _
    · exact delayed_comp_left v.tailLate _
  · rw [eq]
    have z := f.act_norm rp nb dp g.sizeY v.tailMass
    exact norm_mono z (by rw [pow_succ]; grind)

theorem init (late : SeriesDeterminant.Delayed N (A -ₘ F))
    (big : NormBound r b (castMatrix (K:=Rat) (A -ₘ F))) :
    ModelInvariant A F P h N r δ q b 0 A F := by
  refine ⟨?_,?_,?_,late,?_⟩
  · rw [sub_self]; exact board_zero P
  · rw [sub_self]; exact fun _ _ _ _=>rfl
  · rw [sub_self,show rad δ 0*q=0 by unfold rad; rw [pow_zero]; grind]
    have eq : castMatrix (K:=Rat) (Z : M Int d) = Z := by
      funext i j n; unfold castMatrix castLabel Z; simp [Ring.intCast_zero]
    change NormBound r 0 (castMatrix (K:=Rat) (Z : M Int d))
    rw [eq]; exact norm_zero r
  · simp only [pow_zero,one_mul]; exact big

end ModelInvariant

theorem modelInvariant_on_sources {w : List (PhysicalFactor d)} {A F B C : M Int d}
    {P : Fin d → Prop} {r δ q b : Rat} {k : Nat}
    (rp : 0≤r) (dp : 0≤δ) (qp : 0≤q) (bp : 0≤b)
    (good : ∀ f∈w, f.Good F P h r δ q)
    (inv : ModelInvariant A F P h N r δ q b k B C) :
    ∀ B'∈factorSources w B ++ [factorEnd w B],
      ∃ (C' : M Int d) (j : Nat), j≤k+w.length ∧ ModelInvariant A F P h N r δ q b j B' C' := by
  induction w generalizing B C k with
  | nil =>
    intro B' mem; simp [factorSources,factorEnd] at mem
    subst B'; exact ⟨C,k,by simp,inv⟩
  | cons f l ih =>
    intro B' mem
    simp only [factorSources,factorEnd,List.cons_append,List.mem_cons] at mem
    rcases mem with rfl|mem
    · exact ⟨C,k,by omega,inv⟩
    · obtain ⟨C',j,jb,jinv⟩ := ih (fun g hg=>good g (List.mem_cons_of_mem _ hg))
        (inv.advance rp dp qp bp f (good f List.mem_cons_self)) B' mem
      exact ⟨C',j,by simp only [List.length_cons]; omega,jinv⟩

/-- Uniform local model estimate for an entire *finite* rectangle word.
The error at any prefix is exactly supported model error plus delayed
tail; hence different reserve onset thresholds can be used for them.
The bound uses the supplied count M, not the spectator board rank. -/
theorem local_word_bound {w : List (PhysicalFactor d)} {A F : M Int d}
    {P : Fin d → Prop} {r δ q b : Rat} {m : Nat}
    (rp : 0≤r) (dp : 0≤δ) (qp : 0≤q) (bp : 0≤b) (len : w.length≤m)
    (good : ∀ f∈w, f.Good F P h r δ q)
    (late : SeriesDeterminant.Delayed N (A -ₘ F))
    (big : NormBound r b (castMatrix (K:=Rat) (A -ₘ F))) :
    ∀ B∈factorSources w A ++ [factorEnd w A],
      ∃ E T : M Int d, B -ₘ A = E +ₘ T ∧
        BoardSupported P E ∧ SeriesDeterminant.Delayed h E ∧ SeriesDeterminant.Delayed N T ∧
        NormBound r (rad δ m*q + ((1+δ)^m*b+b)) (castMatrix (K:=Rat) (B -ₘ A)) := by
  intro B mem
  obtain ⟨C,j,hj,v⟩ := modelInvariant_on_sources rp dp qp bp good
    (ModelInvariant.init (P:=P) (h:=h) (δ:=δ) (q:=q) late big) B mem
  refine ⟨C -ₘ F,(B -ₘ C) -ₘ (A -ₘ F),?_,v.support,v.early,?_,?_⟩
  · funext i j n; simp [sub,add,neg]; omega
  · exact delay_add v.tailLate (delay_negM late)
  · have jj : j≤m := by omega
    have e := norm_mono v.mass (Rat.mul_le_mul_of_nonneg_right (rad_mono dp jj) qp)
    have hpow := CoreComparisonResidual.pow_length_mono (K:=Rat) (by grind : 1≤(1+δ)) jj
    have t := norm_mono v.tailMass (Rat.mul_le_mul_of_nonneg_right hpow bp)
    have z := norm_sub rp t big
    have eq : B -ₘ A = (C -ₘ F) +ₘ ((B -ₘ C) -ₘ (A -ₘ F)) := by
      funext i j n; simp [sub,add,neg]; omega
    rw [eq,cast_add,cast_sub]
    rw [←cast_sub] at z
    rw [cast_sub] at e
    exact norm_add rp e z

/-- Source-prefixed positive comparison using the actual layout.
This is the low-precision counterpart of protected high tracking: low
thresholds need hold only for a supplied board P. -/
theorem local_word_route (J : Layout d) {R : Counts d} {F : M Int d}
    {P : Fin d → Prop} {δ q b : Rat} {m : Nat} {w : List (PhysicalFactor d)}
    (dp : 0≤δ) (qp : 0≤q) (bp : 0≤b) (len : w.length≤m)
    (good : ∀ f∈w, f.Good F P h (supplyWeight J) δ q)
    (protect : ∀ f∈w, f.Protect J.s (I -ₘ adjacency (J.table R)))
    (tailDelay : SeriesDeterminant.Delayed N ((I -ₘ adjacency (J.table R)) -ₘ F))
    (tailMass : NormBound (supplyWeight J) b
      (castMatrix (K:=Rat) ((I -ₘ adjacency (J.table R)) -ₘ F)))
    (low : ∀ i : Edge d, P i.src → P i.dst → J.bound 1 i < h)
    (high : ∀ i : Edge d, J.bound 1 i < N)
    (budget : rad δ m*q + ((1+δ)^m*b+b)≤1) :
    let A := I -ₘ adjacency (J.table R)
    MatrixRoute J.s h A (factorEnd w A) (factorSources w A) ∧
    ∀ Z∈factorSources w A ++ [factorEnd w A], J.Close R (read_presentation Z) := by
  intro A
  refine ⟨factorRoute good protect,?_⟩
  intro Z mem
  obtain ⟨E,T,eq,es,eh,tn,nb⟩ := local_word_bound
    (Rat.le_of_lt (supplyWeight_pos J)) dp qp bp len good tailDelay tailMass Z mem
  exact close_of_model_tail J P h N eq es eh tn low high (norm_mono nb budget)

end SFTDimension.HubChart
