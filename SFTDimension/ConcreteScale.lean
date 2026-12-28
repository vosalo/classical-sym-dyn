import SFTDimension.AnalyticRounding
import SFTDimension.AnalyticRoots
import SFTDimension.RoundedMesh

/-! A rounding scale on actual rational series matrices. The algebraic
and metric assumptions of Scale are replaced by explicit scalar
inequalities. No claim is made here that the inequalities at both
scales of the final tracking argument have already been coordinated. -/
namespace SFTDimension.AnalyticMatrix
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticRoots
open LoopTracking RoundedMesh LoopShortening
attribute [local instance] Semiring.natCast Ring.intCast

variable {d a : Nat} {r : {x : Rat // 0≤x}} {ε δ : Rat}

structure ScaleParams (d a : Nat) (r ε δ : Rat) : Prop where
  positive : 0<a
  rp : 0<r
  rl : r<1
  ep : 0<ε
  roundBounds : ∃ b c : Rat, 0≤b ∧ b≤1 ∧
     r^(a+a)≤(b+b)*(1-r) ∧ (cost (d+1):Rat)*b+(cost (d+1):Rat)*b≤1 ∧
     c=((d+1:Nat):Rat)*allowance (d+1) b ∧ 0≤c ∧ c+c≤1 ∧ c+c≤ε
  edgeBounds : ∃ b c : Rat, 0≤b ∧ grow ((d+1)*(d+1)) b+grow ((d+1)*(d+1)) b≤1 ∧
    r^a≤c ∧ grow ((d+1)*(d+1)) b≤r^a*c ∧ c+c≤δ ∧ rad ε 4≤b

theorem grid_one (r : {x : Rat // 0≤x}) (a : Nat) : GridSL a (1:Unit Rat (d+1) r) := by
  refine ⟨⟨?_,det_I⟩,I_integral⟩
  intro i j n hn
  change I i j n=if i=j then unit Rat n else 0
  unfold I identity; split <;> rfl

theorem round_exists (P : ScaleParams d a r.val ε δ) (x : Unit Rat (d+1) r) :
    ∃ y : Unit Rat (d+1) r, DeepSL (a+a) x →
      GridSL (a+a) y ∧ Near (control ε P.ep) 1 x y ∧ (GridSL (a+a) x → y=x) := by
  classical
  by_cases hx : DeepSL (a+a) x
  · obtain ⟨b,c,bp,hb,co,ti,ce,cp,cs,cδ⟩ := P.roundBounds
    obtain ⟨y,dy,det1,iy,near,fix⟩ :=
      round_unit IntegralRounding.rational x (by have := P.positive; omega) hx.1 hx.2 P.rl bp hb co ti ce cp cs P.ep cδ
    exact ⟨y,fun _ => ⟨⟨⟨dy,det1⟩,iy⟩,near,fun g => fix g.2⟩⟩
  · exact ⟨x,fun h => False.elim (hx h)⟩

noncomputable def scale (P : ScaleParams d a r.val ε δ) :
    Scale (control ε P.ep) (fullRoot (K:=Rat) (d:=d+1) (a:=a) (r:=r) (δ:=δ))
      (fun _ => True) ((d+1)*(d+1)+4*(d+1)) where
  deep := DeepSL (a+a)
  grid := GridSL (a+a)
  unit := grid_one r _
  incl h := h.1
  mul h g := gridSL_mul (by have := P.positive; omega) h g
  inv h := gridSL_inv (by have := P.positive; omega) h
  round x := Classical.choose (round_exists P x)
  fixed h := (Classical.choose_spec (round_exists P _) h.1).2.2 h
  inside h := (Classical.choose_spec (round_exists P _) h).1
  error h := (Classical.choose_spec (round_exists P _) h).2.1
  eliminate := by
    intro x h ball
    obtain ⟨b,c,bp,tiny,rc,bc,cheap,radle⟩ := P.edgeBounds
    obtain ⟨w,len,e⟩ := ball4_word x P.positive P.rp P.rl bp tiny rc bc cheap h.1.1 h.2 ball radle h.1.2
    exact ⟨w,len,fun _ _ => True.intro,e⟩


section Algebra
variable {K : Type} [CommRing K] {n : Nat}

theorem scalar_dilate_mul (σ : K) (x y : Nat → K) :
    mul (fun n => x n*σ^n) (fun n => y n*σ^n) =
      fun n => mul x y n*σ^n := by
  funext n
  unfold mul
  rw [←total_mul]
  apply total_congr
  intro l hl
  have e : σ^n=σ^(n-l)*σ^l := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  rw [e]; grind

theorem scalar_dilate_unit (σ : K) : (fun n => unit K n*σ^n)=unit K := by
  funext n
  cases n with
  | zero => simp [unit,pow_zero,mul_one]
  | succ n => simp [unit]; grind

theorem dilate_det (σ : K) (A : M K n) : det (dilate σ A)=fun k => det A k*σ^k := by
  induction n with
  | zero => exact (scalar_dilate_unit σ).symm
  | succ n ih =>
    funext k
    unfold det lap
    rw [←sum_mul_scalar]
    apply congrArg (IntegralRounding.sum (n+1))
    funext i
    have e : minor (dilate σ A) i=dilate σ (minor A i) := rfl
    dsimp only
    rw [e,ih]
    show signed i.val (mul (fun l => A i 0 l*σ^l) (fun l => det (minor A i) l*σ^l) k)=
      signed i.val (mul (A i 0) (det (minor A i)) k)*σ^k
    rw [scalar_dilate_mul]
    unfold signed
    split <;> grind

theorem deep_dilate (σ : K) {A : M K n} (h : DeepMatrix a A) : DeepMatrix a (dilate σ A) := by
  intro i j k hk
  unfold dilate
  rw [h i j k hk]
  by_cases e : i=j
  · rw [if_pos e]
    exact congrFun (scalar_dilate_unit σ) k
  · rw [if_neg e,zero_mul]

end Algebra

theorem meshMul (m i : Nat) (x y : Unit Rat (d+1) r) :
    meshAct m i (x*y)=meshAct m i x*meshAct m i y := by
  apply Unit.ext
  exact dilate_mul _ _ _

theorem meshOne (m i : Nat) : meshAct (d:=d+1) (r:=r) m i 1=1 := by
  apply Unit.ext
  exact dilate_I _

theorem meshClosed (m i : Nat) (x : Unit Rat (d+1) r) (h : DeepSL (a+a) x) :
    DeepSL (a+a) (meshAct m i x) := by
  refine ⟨deep_dilate _ h.1,?_⟩
  change det (dilate (meshTime m i) x.f)=unit Rat
  rw [dilate_det,h.2,scalar_dilate_unit]

theorem meshEnd (m : Nat) (hm : 0<m) (x : Unit Rat (d+1) r) : meshAct m m x=x := by
  apply Unit.ext
  change dilate (meshTime m m) x.f=x.f
  have t : meshTime m m=1 := by
    unfold meshTime
    rw [Nat.min_self,Nat.max_eq_right (by omega : 1≤m)]
    rw [Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hm))]
  rw [t]
  funext i j n
  unfold dilate
  simp [one_pow,mul_one]

theorem meshZero (m : Nat) (x : Unit Rat (d+1) r) (ha : 0<a) (h : DeepSL (a+a) x) :
    meshAct m 0 x=1 := by
  apply Unit.ext
  change dilate (meshTime m 0) x.f=I
  have z : meshTime m 0=0 := by unfold meshTime; simp [Rat.div_def]
  rw [z]
  funext i j n
  cases n with
  | zero =>
    unfold dilate
    rw [pow_zero,mul_one,h.1 i j 0 (by omega)]
    unfold I identity; split <;> rfl
  | succ n =>
    unfold dilate I identity
    have e : (0:Rat)^(n+1)=0 := by rw [pow_succ]; grind
    rw [e,mul_zero]
    split <;> simp [unit]

theorem meshBall (m i j : Nat) {x : Unit Rat (d+1) r} (h : SymBall ε j x) :
    SymBall ε j (meshAct m i x) := by
  constructor
  · have t := dilate_norm (meshTime_nonneg m i) (meshTime_le m i) r.property h.1
    rw [dilate_sub,dilate_I] at t
    exact t
  · have t := dilate_norm (meshTime_nonneg m i) (meshTime_le m i) r.property h.2
    rw [dilate_sub,dilate_I] at t
    exact t

/-- The full Shrink interface for this scale. The only restrictions on
the starting word's letters are membership in the deeper grid and
the indicated symmetric small-ball bound. -/
def shrink (P : ScaleParams d a r.val ε δ) (good : Alphabet Rat (d+1) a r δ → Prop)
    (letters : ∀ t : Alphabet Rat (d+1) a r δ × Bool, good t.1 →
      GridSL (a+a) (letter fullRoot t))
    (short : ∀ t : Alphabet Rat (d+1) a r δ × Bool, good t.1 →
      SymBall ε 1 (letter fullRoot t)) : (scale P).Shrink good where
  act := meshAct
  unit := meshOne
  zero m _hm x h := meshZero m x P.positive h.1
  endAt m hm x _h := meshEnd m hm x
  mul m i _hi x y _hx _hy := meshMul m i x y
  closed m i _hi x h := meshClosed m i x h.1
  slow x _h := mesh_slow x ε P.ep
  letters := letters
  short m i _hi t h := meshBall m i 1 (short t h)

end SFTDimension.AnalyticMatrix
