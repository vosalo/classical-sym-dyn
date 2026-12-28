import SFTDimension.FlexBlend

/-! A rational uniform lower bound and Lipschitz bound suffice for
discretizing a normalized path. The grid length does not enter the
executable graph height. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open IntegralRounding (magnitude)
variable {n m K : Nat} {T : Setup n} {p : Node m (count T)}
variable {A : Lat m}

abbrev GaugePath (m : Nat) := ∀ t : Rat, 0≤t → t≤1 → Gauge m

structure RegularPath (f : GaugePath m) : Prop where
  lower : ∃ c : Rat, 0<c ∧ ∀ t lo hi x, EndpointNorm.g x ≤ c*(f t lo hi).len x
  lip : ∃ B : Rat, 0<B ∧ ∀ (s t : Rat) (sl : 0≤s) (sh : s≤1) (tl : 0≤t) (th : t≤1) (x : VecQ m),
      magnitude ((f t tl th).len x - (f s sl sh).len x) ≤ magnitude (t-s)*(B*EndpointNorm.g x)

theorem blend_regular {g h : Gauge m} (u : ProperGauge g) (v : ProperGauge h) :
    RegularPath (blend g h) := by
  obtain ⟨c,_,hc,_,b⟩ := blend_bounds u v
  exact ⟨⟨c,hc,fun t lo hi x=>(b t lo hi x).1⟩,blend_lipschitz g h⟩

private theorem adjacent_close {g h : Gauge m} {c B s t : Rat}
    (cg : ∀ x, EndpointNorm.g x ≤ c*g.len x)
    (ch : ∀ x, EndpointNorm.g x ≤ c*h.len x)
    (lip : ∀ x, magnitude (h.len x - g.len x) ≤ magnitude (t-s)*(B*EndpointNorm.g x))
    (bp : 0<B) (step : magnitude (t-s)*(B*c)≤1) : Close g h := by
  have side (x : VecQ m) (w : Rat) (pos : 0≤w) (lo : EndpointNorm.g x ≤ c*w) :
      magnitude (h.len x - g.len x) ≤ w := by
    apply Rat.le_trans (lip x)
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left lo (Rat.le_of_lt bp)) (SeriesInverse.mag_nonneg _))
    have z := Rat.mul_le_mul_of_nonneg_right step pos
    rwa [Rat.one_mul,Rat.mul_assoc,Rat.mul_assoc] at z
  constructor
  · intro x
    have := side x _ (h.nonneg x) (ch x)
    unfold magnitude at this; split at this <;> grind
  · intro x
    have := side x _ (g.nonneg x) (cg x)
    unfold magnitude at this; split at this <;> grind

private theorem mesh_times (L : Rat) :
    ∃ r : Nat, 0<r ∧ ∃ t : Nat→Rat,
      (∀ i, 0≤t i) ∧ (∀ i, t i≤1) ∧ t 0=0 ∧ t r=1 ∧
      ∀ i, i<r → magnitude (t (i+1)-t i)*L ≤ 1 := by
  let r := L.floor.natAbs+1
  have hr : 0<r := Nat.succ_pos _
  have rp := Rat.natCast_pos.mpr hr
  have rn := Rat.ne_of_gt rp
  have lb : L<(r:Rat) := Rat.floor_lt_iff.mp (by unfold r; omega)
  let t (i : Nat) := (min i r : Nat)/(r:Rat)
  have prod (i : Nat) : t i*(r:Rat)=((min i r : Nat):Rat) := Rat.div_mul_cancel rn
  have start : t 0=0 := by
    have z := prod 0
    rw [Nat.zero_min,show ((0:Nat):Rat)=0 by rfl] at z
    calc
      _ = t 0*((r:Rat)*(r:Rat)⁻¹) := by rw [Rat.mul_inv_cancel _ rn,Rat.mul_one]
      _ = 0 := by rw [←Rat.mul_assoc,z,Rat.zero_mul]
  have finish : t r=1 := by
    have z := prod r
    rw [Nat.min_self] at z
    calc
      _ = t r*((r:Rat)*(r:Rat)⁻¹) := by rw [Rat.mul_inv_cancel _ rn,Rat.mul_one]
      _ = 1 := by rw [←Rat.mul_assoc,z,Rat.mul_inv_cancel _ rn]
  refine ⟨r,hr,t,?_,?_,start,finish,?_⟩
  · intro i
    apply Rat.le_of_mul_le_mul_right _ rp
    rw [prod,Rat.zero_mul]; exact Rat.natCast_nonneg
  · intro i
    apply Rat.le_of_mul_le_mul_right _ rp
    rw [prod,Rat.one_mul]; exact Rat.natCast_le_natCast.mpr (Nat.min_le_right ..)
  · intro i hi
    have e : (t (i+1)-t i)*(r:Rat)=1 := by
      rw [show (t (i+1)-t i)*(r:Rat)=t (i+1)*(r:Rat)-t i*(r:Rat) by grind,
        prod,prod,Nat.min_eq_left hi,Nat.min_eq_left (Nat.le_of_lt hi)]
      change ((i+1:Nat):Rat) - (i:Rat) = 1
      rw [Rat.natCast_add]
      grind
    have pos : 0≤t (i+1)-t i := by
      apply Rat.le_of_mul_le_mul_right _ rp
      rw [Rat.zero_mul,e]; decide
    rw [magnitude,if_pos pos]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt lb) pos)
      (by rw [e]; exact Std.le_refl _)

theorem RegularPath.grid {f : GaugePath m} (u : RegularPath f) (P : Gauge m → Prop)
    (ok : ∀ t lo hi, P (f t lo hi)) :
    ∃ r : Nat, 0<r ∧ ∃ z : Nat → Gauge m, (∀ i, P (z i)) ∧
      (∀ i, i<r → Close (z i) (z (i+1))) ∧
      z 0=f 0 (by decide) (by decide) ∧ z r=f 1 (by decide) (by decide) := by
  obtain ⟨c,_,b⟩ := u.lower
  obtain ⟨B,hB,a⟩ := u.lip
  obtain ⟨r,hr,t,lo,hi,s,e,w⟩ := mesh_times (B*c)
  refine ⟨r,hr,fun i=>f (t i) (lo i) (hi i),fun i=>ok _ _ _,?_,?_,?_⟩
  · intro i ei
    exact adjacent_close (b _ _ _) (b _ _ _) (a _ _ _ _ _ _) hB (w i ei)
  · simp only [s]
  · simp only [e]

/-- The arithmetic normalization task before choosing any grid. -/
def PathNormalize (p : Node m (count T)) (K : Nat) (A : Lat m) :=
  ∀ (D b : Nat), 0<D → 0<b → ∀ g h : Gauge m,
    Ready (T:=T) p K A D g → Ready (T:=T) p K A D h →
    ∃ f : GaugePath m, RegularPath f ∧
      (∀ t lo hi, Ready (T:=T) p K A (gap m K*D*b) (f t lo hi) ∧ Spanned A K (f t lo hi)) ∧
      (∀ x,A x→g.len x≤(b:Rat)→(f 0 (by decide) (by decide)).len x≤1) ∧
      (∀ x,A x→h.len x≤(b:Rat)→(f 1 (by decide) (by decide)).len x≤1)

theorem PathNormalize.normalize (h : PathNormalize (T:=T) p K A) :
    Normalize (T:=T) p K A := by
  intro D b hp hb g u s t
  obtain ⟨f,r,w,l,e⟩ := h D b hp hb g u s t
  obtain ⟨n,hn,z,ok,near,start,finish⟩ := r.grid
    (fun q=>Ready (T:=T) p K A (gap m K*D*b) q ∧ Spanned A K q) w
  exact ⟨n,hn,z,fun i _=>ok i,near,by rw [start]; exact l,by rw [finish]; exact e⟩

#print axioms blend_regular
#print axioms PathNormalize.normalize
end SFTDimension.ClockTrace.Flex.Frame
