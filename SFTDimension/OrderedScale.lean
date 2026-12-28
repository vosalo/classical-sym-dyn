import SFTDimension.ConcreteScale

/-! Ordered-field version of the concrete scales. This is necessary
when the correction paths carry irrational Perron data. No existence of
a path or of a particular spectral root is assumed here. -/
namespace SFTDimension.OrderedScale
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticRoots
open AnalyticMatrix LoopTracking RoundedMesh LoopShortening
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d a : Nat} {r : {x : K // 0≤x}} {ε δ : K}

structure Params (d a : Nat) (r ε δ : K) : Prop where
  positive : 0<a
  rp : 0<r
  rl : r<1
  ep : 0<ε
  roundBounds : ∃ b c : K, 0≤b ∧ b≤1 ∧
     r^(a+a)≤(b+b)*(1-r) ∧ (cost (d+1):K)*b+(cost (d+1):K)*b≤1 ∧
     c=((d+1:Nat):K)*allowance (d+1) b ∧ 0≤c ∧ c+c≤1 ∧ c+c≤ε
  edgeBounds : ∃ b c : K, 0≤b ∧ grow ((d+1)*(d+1)) b+grow ((d+1)*(d+1)) b≤1 ∧
    r^a≤c ∧ grow ((d+1)*(d+1)) b≤r^a*c ∧ c+c≤δ ∧ rad ε 4≤b

theorem grid_one (r : {x : K // 0≤x}) (a : Nat) : GridSL a (1:Unit K (d+1) r) := by
  refine ⟨⟨?_,det_I⟩,I_integral⟩
  intro i j n hn
  change I i j n=if i=j then unit K n else 0
  unfold I identity; split <;> rfl

theorem round_exists (F : IntegralRounding.Floor K) (P : Params d a r.val ε δ) (x : Unit K (d+1) r) :
    ∃ y : Unit K (d+1) r, DeepSL (a+a) x →
      GridSL (a+a) y ∧ Near (control ε P.ep) 1 x y ∧ (GridSL (a+a) x → y=x) := by
  classical
  by_cases hx : DeepSL (a+a) x
  · obtain ⟨b,c,bp,hb,co,ti,ce,cp,cs,cδ⟩ := P.roundBounds
    obtain ⟨y,dy,det1,iy,near,fix⟩ :=
      round_unit F x (by have := P.positive; omega) hx.1 hx.2 P.rl bp hb co ti ce cp cs P.ep cδ
    exact ⟨y,fun _ => ⟨⟨⟨dy,det1⟩,iy⟩,near,fun g => fix g.2⟩⟩
  · exact ⟨x,fun h => False.elim (hx h)⟩

noncomputable def scale (F : IntegralRounding.Floor K) (P : Params d a r.val ε δ) :
    Scale (control ε P.ep) (fullRoot (K:=K) (d:=d+1) (a:=a) (r:=r) (δ:=δ))
      (fun _ => True) ((d+1)*(d+1)+4*(d+1)) where
  deep := DeepSL (a+a)
  grid := GridSL (a+a)
  unit := grid_one r _
  incl h := h.1
  mul h g := gridSL_mul (by have := P.positive; omega) h g
  inv h := gridSL_inv (by have := P.positive; omega) h
  round x := Classical.choose (round_exists F P x)
  fixed h := (Classical.choose_spec (round_exists F P _) h.1).2.2 h
  inside h := (Classical.choose_spec (round_exists F P _) h).1
  error h := (Classical.choose_spec (round_exists F P _) h).2.1
  eliminate := by
    intro x h ball
    obtain ⟨b,c,bp,tiny,rc,bc,cheap,radle⟩ := P.edgeBounds
    obtain ⟨w,len,e⟩ := ball4_word x P.positive P.rp P.rl bp tiny rc bc cheap h.1.1 h.2 ball radle h.1.2
    exact ⟨w,len,fun _ _ => True.intro,e⟩



open IntegralRounding (magnitude)
open Field.IsOrdered

/-- Rational mesh times have meaning in every ordered field. -/
def time (K : Type) [Field K] (m i : Nat) : K := (min i m : Nat)/(max 1 m : Nat)

omit [DecidableLE K] in
theorem time_nonneg (m i : Nat) : 0≤time K m i := by
  unfold time
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg
    (inv_nonneg_iff.mpr OrderedRing.natCast_nonneg)

omit [DecidableLE K] in
theorem time_le (m i : Nat) : time K m i≤1 := by
  unfold time
  have p := OrderedRing.pos_natCast_of_pos (R:=K) (max 1 m) (by omega)
  apply Classical.byContradiction
  intro neg
  have ht := OrderedRing.mul_lt_mul_of_pos_right (show 1 < ((min i m : Nat):K)/((max 1 m : Nat):K) by grind) p
  rw [Field.div_mul_cancel (by grind),one_mul] at ht
  have e : (min i m : Nat)≤max 1 m := by omega
  have := OrderedRing.natCast_le_natCast_of_le (R:=K) _ _ e
  grind

def act (m i : Nat) (x : Unit K d r) : Unit K d r :=
  x.dilation (time K m i) (time_nonneg m i) (time_le m i)

theorem time_step {m i : Nat} (hi : i<m) :
    magnitude (time K m (i+1)-time K m i) = (1:K)/(m:K) := by
  unfold time
  rw [Nat.min_eq_left (by omega : i+1≤m),Nat.min_eq_left (by omega : i≤m),
    Nat.max_eq_right (by omega : 1≤m)]
  have eq : ((i+1:Nat):K)/(m:K)-(i:K)/(m:K)=1/(m:K) := by
    rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv,Field.div_eq_mul_inv]
    grind
  rw [eq]
  unfold magnitude
  have hp := OrderedRing.pos_natCast_of_pos (R:=K) m (by omega)
  have h : (0:K)≤1/(m:K) := by
    rw [Field.div_eq_mul_inv,one_mul]
    exact inv_nonneg_iff.mpr (by grind)
  rw [if_pos h]

theorem slow (arch : Arch K) (x : Unit K d r) (hδ : 0<δ) :
    Late (fun m => ∀ i, i<m → Near (control δ hδ) 1 (act m (i+1) x) (act m i x)) := by
  obtain ⟨η,hη,close⟩ := relative_dilation_uniform arch hδ x
  obtain ⟨k,hk⟩ := arch.unbounded η hη 1
  refine ⟨k,fun m hm i hi => ?_⟩
  apply close
  rw [time_step hi]
  have hp := OrderedRing.pos_natCast_of_pos (R:=K) m (by omega)
  apply Classical.byContradiction
  intro neg
  have ht := OrderedRing.mul_lt_mul_of_pos_right (show η < (1:K)/(m:K) by grind) hp
  rw [Field.div_mul_cancel (by grind)] at ht
  have hkm := OrderedRing.natCast_le_natCast_of_le (R:=K) _ _ hm
  have E := OrderedRing.mul_le_mul_of_nonneg_right hkm (by grind : 0≤η)
  grind

theorem meshMul (m i : Nat) (x y : Unit K (d+1) r) :
    act m i (x*y)=act m i x*act m i y := by
  apply AnalyticMatrix.Unit.ext
  exact dilate_mul _ _ _

theorem meshOne (m i : Nat) : act (d:=d+1) (r:=r) m i 1=1 := by
  apply AnalyticMatrix.Unit.ext
  exact dilate_I _

theorem meshClosed (m i : Nat) (x : Unit K (d+1) r) (h : DeepSL (a+a) x) :
    DeepSL (a+a) (act m i x) := by
  refine ⟨deep_dilate _ h.1,?_⟩
  change det (dilate (time K m i) x.f)=unit K
  rw [dilate_det,h.2,scalar_dilate_unit]

theorem meshEnd (m : Nat) (hm : 0<m) (x : Unit K (d+1) r) : act m m x=x := by
  apply AnalyticMatrix.Unit.ext
  change dilate (time K m m) x.f=x.f
  have t : time K m m=1 := by
    unfold time
    rw [Nat.min_self,Nat.max_eq_right (by omega : 1≤m),
      Field.div_eq_mul_inv,Field.mul_inv_cancel (by
        have := OrderedRing.pos_natCast_of_pos (R:=K) m hm
        grind)]
  rw [t]
  funext i j n
  unfold dilate
  simp [one_pow,mul_one]

theorem meshZero (m : Nat) (x : Unit K (d+1) r) (ha : 0<a) (h : DeepSL (a+a) x) :
    act m 0 x=1 := by
  apply AnalyticMatrix.Unit.ext
  change dilate (time K m 0) x.f=I
  have z : time K m 0=0 := by unfold time; simp [Field.div_eq_mul_inv,natCast_zero,zero_mul]
  rw [z]
  funext i j n
  cases n with
  | zero =>
    unfold dilate
    rw [pow_zero,mul_one,h.1 i j 0 (by omega)]
    unfold I identity; split <;> rfl
  | succ n =>
    unfold dilate I identity
    have e : (0:K)^(n+1)=0 := by rw [pow_succ]; grind
    rw [e,mul_zero]
    split <;> simp [unit]

theorem meshBall (m i j : Nat) {x : Unit K (d+1) r} (h : SymBall ε j x) :
    SymBall ε j (act m i x) := by
  constructor
  · have t := dilate_norm (time_nonneg m i) (time_le m i) r.property h.1
    rw [dilate_sub,dilate_I] at t
    exact t
  · have t := dilate_norm (time_nonneg m i) (time_le m i) r.property h.2
    rw [dilate_sub,dilate_I] at t
    exact t

/-- The full Shrink interface for this scale. The only restrictions on
the starting word's letters are membership in the deeper grid and
the indicated symmetric small-ball bound. -/
def shrink (F : IntegralRounding.Floor K) (arch : Arch K) (P : Params d a r.val ε δ) (good : Alphabet K (d+1) a r δ → Prop)
    (letters : ∀ t : Alphabet K (d+1) a r δ × Bool, good t.1 →
      GridSL (a+a) (letter fullRoot t))
    (short : ∀ t : Alphabet K (d+1) a r δ × Bool, good t.1 →
      SymBall ε 1 (letter fullRoot t)) : (scale F P).Shrink good where
  act := act
  unit := meshOne
  zero m _hm x h := meshZero m x P.positive h.1
  endAt m hm x _h := meshEnd m hm x
  mul m i _hi x y _hx _hy := meshMul m i x y
  closed m i _hi x h := meshClosed m i x h.1
  slow x _h := slow arch x P.ep
  letters := letters
  short m i _hi t h := meshBall m i 1 (short t h)

end SFTDimension.OrderedScale
