import SFTDimension.RectPhysicalPairBurst

/-! Compile an arbitrary-length pair correction by resetting the model
error at the entrance to each four-factor physical burst. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare AnalyticRoots
open IntegralRounding (magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open LayerSymbol.Poly LoopTracking SupportedLayerCorrection PairCorrectionRoute
attribute [local instance] Semiring.natCast Ring.intCast
variable {d h N l : Nat}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

private theorem signed_atom_mass {r : Rat} (rp : 0≤r) (k : Nat) (negative : Bool) (n : Nat) :
    mass r (castLabel (K:=Rat) (atom (K:=Int) k negative)) n≤r^k := by
  rw [cast_atom]
  have eq : (atom (K:=Rat) k negative) = fun l => if negative then -powerTerm Rat k l else powerTerm Rat k l := by
    funext l; unfold atom powerTerm; split <;> cases negative <;> simp <;> grind
  rw [eq]
  cases negative
  · simpa only [Bool.false_eq_true,if_false] using powerTerm_mass rp (K:=Rat) k n
  · have e : weight r (fun l => -powerTerm Rat k l)=weight r (powerTerm Rat k) := by
      funext k; unfold weight; rw [mag_neg]
    change total n (weight r (fun l => -powerTerm Rat k l))≤_
    rw [e]; exact powerTerm_mass rp _ _

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)
variable {F X : M Int d} {Ord P : Fin d→Prop} {p q : Fin d} {B u e t b : Rat}

/-- The given pair walk supplies its own uniform entrance errors. Each
actual physical burst obeys the local board threshold, independent of
word length, spectator rank and full distributor norm. -/
theorem pair_physical_aux (J : Layout d) {R : Counts d}
    (profile : H.CoreProfile F Ord P (supplyWeight J) B)
    (hp : T.slots p=true) (hq : T.slots q=true) (ne : p≠q)
    (polyV : Polynomial V) (B2 : 2≤B) (up : 0≤u) (ep : 0≤e) (tp : 0≤t)
    (splitMass : (supplyWeight J)^h≤u) (delay : h+h≤l)
    (tailDelay : SeriesDeterminant.Delayed N (H.frame X -ₘ H.frame F))
    (tailMass : NormBound (supplyWeight J) t (castMatrix (K:=Rat) (H.frame X -ₘ H.frame F)))
    (refDelay : SeriesDeterminant.Delayed N ((I -ₘ adjacency (J.table R)) -ₘ H.frame F))
    (refMass : NormBound (supplyWeight J) b (castMatrix (K:=Rat) ((I -ₘ adjacency (J.table R)) -ₘ H.frame F)))
    (low : ∀ i : Edge d, P i.src → P i.dst → J.bound 1 i<h)
    (high : ∀ i : Edge d, J.bound 1 i<N)
    (budget : rad (coreDelta B u) 4*(B+16*e)+((1+coreDelta B u)^4*t+t)+(16*e+t+b)≤1)
    (id : ∀ i j, InPair p q j → castMatrix (K:=Rat) X i j=I i j)
    {x y : AnalyticMatrix.Unit Rat d ⟨supplyWeight J,Rat.le_of_lt (supplyWeight_pos J)⟩}
    (w : Walk (PairAtom l p q) (fun u=>NormBound (supplyWeight J) e (u.f -ₘ I)) x y)
    (support : Supported p q (x.f -ₘ I)) {A : M Int d}
    (start : castMatrix (K:=Rat) A=castMatrix X ⊙ x.f)
    (lateA : SeriesDeterminant.Delayed h (A -ₘ X))
    (same : SupplierRow H.bridge.src H.physical (H.frame A)) :
    ∃ (C : M Int d) (path : List (M Int d)),
      MatrixRoute H.bridge.src h (H.frame A) (H.frame C) path ∧
      castMatrix (K:=Rat) C=castMatrix X ⊙ y.f ∧
      SeriesDeterminant.Delayed h (C -ₘ X) ∧
      ∀ Z∈path, J.Close R (read_presentation Z) := by
  have rp : 0≤supplyWeight J := Rat.le_of_lt (supplyWeight_pos J)
  have r1 : supplyWeight J≤1 := Rat.le_of_lt (supplyWeight_lt J)
  let r : {x : Rat//0≤x} := ⟨supplyWeight J,rp⟩
  induction w generalizing A with
  | stay _ => exact ⟨A,[],.nil _,start,lateA,fun _ e=>False.elim (List.not_mem_nil e)⟩
  | @move x y bx ay _ =>
    obtain ⟨i,j,ij,k,kl,pk,s,rfl⟩ := ay
    have hi : T.slots i=true := pk.elim (fun z=>z.1 ▸ hp) (fun z=>z.1 ▸ hq)
    have hj : T.slots j=true := pk.elim (fun z=>z.2 ▸ hq) (fun z=>z.2 ▸ hp)
    let xlab := powerTerm Int h
    let ylab := atom (K:=Int) (k-h) s
    have mx : ∀ n, mass (supplyWeight J) (castLabel (K:=Rat) xlab) n≤u := by
      intro n
      rw [show castLabel (K:=Rat) xlab=powerTerm Rat h by exact cast_power _]
      exact Rat.le_trans (powerTerm_mass rp _ _) splitMass
    have my : ∀ n, mass (supplyWeight J) (castLabel (K:=Rat) ylab) n≤u := by
      intro n
      exact Rat.le_trans (signed_atom_mass rp _ _ _) (Rat.le_trans (pow_antitone rp r1 (by omega)) splitMass)
    obtain ⟨v,len,good,prot,endEq⟩ := H.pair_right_good profile rp B2 up polyV hi hj ij
      (finite_power _) (polynomial_atom _ _) (powerTerm_delay Int _) (delay_atom _ _ _ (by omega)) mx my
    have labelEq : mul xlab ylab=atom (K:=Int) k s := atom_mul_power k h s (by omega)
    let C := A ⊙ (I +ₘ sparse i j (atom (K:=Int) k s))
    have route : MatrixRoute H.bridge.src h (H.frame A) (H.frame C) (factorSources v (H.frame A)) := by
      have g := factorRoute good (fun f mf=>f.protect_transfer same (prot f mf))
      rw [endEq,labelEq] at g
      exact g
    have eEq : castMatrix (K:=Rat) (A -ₘ X)=x.f -ₘ I := by
      rw [cast_sub,start,←show castMatrix (K:=Rat) X ⊙ (x.f -ₘ I)=
        (castMatrix X ⊙ x.f) -ₘ castMatrix X by rw [mul_sub_right,right_id],identity_columns_action id support]
    have frameErr := H.pair_frame_diff rp ep ne hp hq profile.copies X A
      (by rw [eEq]; exact support) (by rw [eEq]; exact bx)
    have fdelay : SeriesDeterminant.Delayed h (H.frame A -ₘ H.frame X) := by
      rw [←H.frame_sub]; exact delayed_comp_left (delayed_comp_right lateA _) _
    have entrance : H.frame A -ₘ H.frame F =
        (H.frame A -ₘ H.frame X) +ₘ (H.frame X -ₘ H.frame F) := by
      funext i j n; simp [sub,add,neg]; omega
    have close := local_burst_close J (coreDelta_nonneg (by grind : 0≤B) up)
      (by grind : 0≤B) (Rat.mul_nonneg (by grind : (0:Rat)≤16) ep) tp (by omega : v.length≤4)
      good entrance frameErr.1 fdelay frameErr.2 tailDelay tailMass refDelay refMass low high budget
    refine ⟨C,factorSources v (H.frame A),route,?_,?_,?_⟩
    · unfold C
      rw [cast_comp,cast_field_root (r:=r) i j ij,start,mul_assocM]
      rfl
    · have dd : SeriesDeterminant.Delayed h (sparse i j (atom (K:=Int) k s)) :=
        delayed_sparse (delay_atom _ _ _ (by omega)) _ _
      have g := late_right (A:=A) dd
      intro i j n hn
      have a := g i j n hn
      have b := lateA i j n hn
      change (C i j n + -X i j n)=0
      simp [sub,add,neg] at b
      exact by change A i j n=C i j n at a; omega
    · intro Z hZ; exact close Z (List.mem_append.mpr (Or.inl hZ))
  | @trans x y z f g ih ih' =>
    obtain ⟨C,path,route,eq,late,cl⟩ := ih support start lateA same
    obtain ⟨D,path',route',eq',late',cl'⟩ := ih' (walk_deviation f support) eq late (same.trans route.same)
    exact ⟨D,path++path',route.trans route',eq',late',fun Z hz=>(List.mem_append.mp hz).elim (cl Z) (cl' Z)⟩

set_option maxHeartbeats 500000 in
/-- Actual physical realization of the supported correction walk. The
error envelope depends only on the fixed core profile, the two selected
twin slots, and the high-cutoff true tails. It never uses the full norm
of the distributor or the length of the analytic walk. -/
theorem pair_physical_from_identity (J : Layout d) {R : Counts d}
    (profile : H.CoreProfile F Ord P (supplyWeight J) B)
    (hp : T.slots p=true) (hq : T.slots q=true) (ne : p≠q)
    (polyV : Polynomial V) (B2 : 2≤B) (up : 0≤u) (tp : 0≤t)
    (splitMass : (supplyWeight J)^h≤u) (delay : h+h≤l)
    (tailDelay : SeriesDeterminant.Delayed N (H.frame X -ₘ H.frame F))
    (tailMass : NormBound (supplyWeight J) t (castMatrix (K:=Rat) (H.frame X -ₘ H.frame F)))
    (refDelay : SeriesDeterminant.Delayed N ((I -ₘ adjacency (J.table R)) -ₘ H.frame F))
    (refMass : NormBound (supplyWeight J) b (castMatrix (K:=Rat) ((I -ₘ adjacency (J.table R)) -ₘ H.frame F)))
    (low : ∀ i : Edge d, P i.src → P i.dst → J.bound 1 i<h)
    (high : ∀ i : Edge d, J.bound 1 i<N)
    {δ : Rat} {j : Nat} (δ0 : 0≤δ)
    (budget : rad (coreDelta B u) 4*(B+16*rad δ j)+((1+coreDelta B u)^4*t+t)+
      (16*rad δ j+t+b)≤1)
    (id : ∀ i j, InPair p q j → castMatrix (K:=Rat) X i j=I i j)
    {y : AnalyticMatrix.Unit Rat d ⟨supplyWeight J,Rat.le_of_lt (supplyWeight_pos J)⟩}
    (w : Walk (PairAtom l p q) (SymBall δ j) 1 y)
    (same : SupplierRow H.bridge.src H.physical (H.frame X)) :
    ∃ (C : M Int d) (path : List (M Int d)),
      MatrixRoute H.bridge.src h (H.frame X) (H.frame C) path ∧
      castMatrix (K:=Rat) C=castMatrix X ⊙ y.f ∧
      SeriesDeterminant.Delayed h (C -ₘ X) ∧
      ∀ Z∈path, J.Close R (read_presentation Z) := by
  let r : {x : Rat//0≤x} := ⟨supplyWeight J,Rat.le_of_lt (supplyWeight_pos J)⟩
  have w' : Walk (PairAtom (r:=r) l p q) (fun u=>NormBound (supplyWeight J) (rad δ j) (u.f -ₘ I)) 1 y :=
    w.weaken (fun _ g=>g.1)
  have supp : Supported p q ((1 : AnalyticMatrix.Unit Rat d r).f -ₘ I) := one_deviation
  have st : castMatrix (K:=Rat) X = castMatrix X ⊙ (1 : AnalyticMatrix.Unit Rat d r).f := (right_id _).symm
  have de : SeriesDeterminant.Delayed h (X -ₘ X) := by rw [sub_self]; exact fun _ _ _ _=>rfl
  exact H.pair_physical_aux (x:=(1:AnalyticMatrix.Unit Rat d r)) (y:=y) (A:=X)
    (e:=rad δ j) J profile hp hq ne polyV B2 up (rad_nonneg δ0 j) tp splitMass delay tailDelay tailMass
    refDelay refMass low high budget id w' supp st de same

end ProtectedHub
end SFTDimension.HubChart
