import SFTDimension.FlexMetric
import SFTDimension.ClockNormBox

/-! A purely rational normalization problem. Both unequal-lattice
bridges and equal-lattice paths will use the same statement. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

def gap (m K : Nat) := 2*(4*m*K+1)^m
def outer (m K : Nat) := gap m K * K
def radius (m K : Nat) := (m+1)^m*K

theorem radius_pos (m : Nat) (k : 0<K) : 0<radius m K :=
  Nat.mul_pos (Nat.pow_pos (by omega)) k
theorem basis_pos (m : Nat) (k : 0<K) : 0<AtlasHeight.basis m K :=
  Nat.mul_pos (by omega) (radius_pos m k)
theorem gap_pos (m K : Nat) : 0<gap m K :=
  Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
theorem outer_pos (m : Nat) (k : 0<K) : 0<outer m K := Nat.mul_pos (gap_pos _ _) k

theorem outer_bound (d : 0<m) (k : 0<K) :
    gap m K * outer m K * AtlasHeight.basis m K ≤ AtlasHeight.reciprocal m K := by
  have t : K ≤ (m*K)^m := by
    have e : K≤m*K := by simpa using Nat.mul_le_mul_right K d
    cases m with
    | zero => omega
    | succ i =>
      rw [Nat.pow_succ]
      exact Nat.le_trans e (by simpa using Nat.mul_le_mul_right ((i+1)*K) (show 1≤((i+1)*K)^i from Nat.pow_pos (by omega)))
  unfold outer AtlasHeight.reciprocal gap
  rw [←Nat.mul_assoc,←Nat.pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ t)

theorem outer_le (d : 0<m) (k : 0<K) : outer m K ≤ AtlasHeight.reciprocal m K := by
  apply Nat.le_trans _ (outer_bound d k)
  have f := Nat.mul_le_mul_right (outer m K) (show 1≤gap m K from gap_pos _ _)
  have j := Nat.mul_le_mul_left (gap m K*outer m K) (show 1≤AtlasHeight.basis m K from basis_pos _ k)
  rw [Nat.one_mul] at f; rw [Nat.mul_one] at j
  exact Nat.le_trans f j

def ProperGauge (g : Gauge m) := ∃ c : Rat, 0<c ∧ ∀ x, EndpointNorm.g x ≤ c*g.len x

structure Ready (p : Node m (count T)) (K : Nat) (A : Lat m) (D : Nat) (g : Gauge m) : Prop where
  proper : ProperGauge g
  control : Controlled (T:=T) p K g
  lower : Lower A D g

theorem Lower.weaken {D J : Nat} (h : Lower A D g) (e : D≤J) : Lower A J g :=
  fun x hx ne=>Rat.le_trans (h x hx ne)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr e) (g.nonneg x))

theorem Ready.weaken {D J : Nat} (h : Ready (T:=T) p K A D g) (e : D≤J) :
    Ready (T:=T) p K A J g := ⟨h.proper,h.control,h.lower.weaken e⟩

def Spanned (A : Lat m) (K : Nat) (g : Gauge m) :=
  ∃ F : U (End m), (∀ i,A (F.back (End.basis i))) ∧ Short F (radius m K) g

/-- Inputs have lattice minimum ≥ 1/D. Output norms require short
independent vectors only. The endpoint demands only concern vectors
inside the cutoff. The quantifiers are independent of any graph. -/
def Normalize (p : Node m (count T)) (K : Nat) (A : Lat m) :=
  ∀ (D b : Nat), 0<D → 0<b → ∀ g h : Gauge m,
    Ready (T:=T) p K A D g → Ready (T:=T) p K A D h →
    ∃ r : Nat, 0<r ∧ ∃ f : Nat → Gauge m,
      (∀ i, i≤r → Ready (T:=T) p K A (gap m K*D*b) (f i) ∧ Spanned A K (f i)) ∧
      (∀ i, i<r → Close (f i) (f (i+1))) ∧
      (∀ x,A x→g.len x≤(b:Rat)→(f 0).len x≤1) ∧
      (∀ x,A x→h.len x≤(b:Rat)→(f r).len x≤1)

def endpoint (F : U (End m)) : Gauge m where
  len x := EndpointNorm.g (F.val x)
  nonneg x := EndpointNorm.nonneg _
  zero := by change EndpointNorm.g (F.val zero)=_; rw [F.val.lin.zero,EndpointNorm.g_zero]
  tri x y := by
    change EndpointNorm.g (F.val (plus x y))≤_
    rw [F.val.lin.add]; exact EndpointNorm.triangle _ _
  scale k x := by
    change EndpointNorm.g (F.val (scale (k:Rat) x))=_
    rw [F.val.lin.mul,EndpointNorm.int_scale,nsmul_eq_natCast_mul]

theorem endpoint_ctrl (u : Arrow E p q) (e : weight q ≤ K) :
    Controlled (T:=T) p K (endpoint u.unit) := by
  have z (D : ZMat m m) (t : End m) (comm : u.unit.val*t=End.integralMap D*u.unit.val)
      (b : mass D≤weight q) : controls K (endpoint u.unit) t := by
    intro x
    change EndpointNorm.g ((u.unit.val*t) x) ≤ _
    rw [comm]
    exact Rat.le_trans (EndpointNorm.stretch D _)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.le_trans b e))
        (EndpointNorm.nonneg _))
  exact ⟨z _ _ u.time (EndpointNorm.time_le q),fun i=>z _ _ (u.mark i) (EndpointNorm.mark_le q i)⟩

theorem nonzero_image (F : U (End m)) {x : VecQ m} (ne : x≠zero) : F.val x≠zero := by
  intro e; apply ne; rw [←unit_back F x,e,F.back.lin.zero]

theorem endpoint_ready (u : Arrow E p q) (e : weight q ≤ K) :
    Ready (T:=T) p K (pull u.unit.val) 1 (endpoint u.unit) := by
  obtain ⟨c,_,hc,_,w⟩ := EndpointNorm.comparable u.unit
  refine ⟨⟨c,hc,fun x=>(w x).1⟩,endpoint_ctrl u e,?_⟩
  intro x hx ne
  rw [show ((1:Nat):Rat)=1 by rfl,Rat.one_mul]; exact EndpointNorm.minimum hx (nonzero_image u.unit ne)

theorem endpoint_short (F : U (End m)) (k : 0<K) :
    Short F (AtlasHeight.basis m K) (endpoint F) := by
  intro i
  change EndpointNorm.g (F.val (F.back _))≤_
  rw [unit_val]
  apply Rat.le_trans (EndpointNorm.basis_le _)
  simpa using Rat.natCast_le_natCast.mpr (show 1≤AtlasHeight.basis m K from basis_pos m k)

def enlarge (d : Nat) (g : Gauge m) : Gauge m where
  len x := (d:Rat)*g.len x
  nonneg x := Rat.mul_nonneg Rat.natCast_nonneg (g.nonneg _)
  zero := by rw [g.zero,Rat.mul_zero]
  tri x y := by rw [←left_distrib]; exact Rat.mul_le_mul_of_nonneg_left (g.tri x y) Rat.natCast_nonneg
  scale k x := by rw [g.scale,nsmul_eq_natCast_mul,nsmul_eq_natCast_mul]; grind

theorem enlarge_control (e : Controlled (T:=T) p K g) (d : Nat) :
    Controlled (T:=T) p K (enlarge d g) := by
  have z (t : End m) (a : controls K g t) : controls K (enlarge d g) t := by
    intro x
    have b := Rat.mul_le_mul_of_nonneg_left (a x) (Rat.natCast_nonneg (a:=d))
    change (d:Rat)*g.len (t x) ≤ (K:Rat)*((d:Rat)*g.len x)
    exact Rat.le_trans b (by grind)
  exact ⟨z _ e.time,fun i=>z _ (e.mark i)⟩

theorem used_ready (L : Frame T a p) (e : weight p≤K) (ha : used v A) :
    ∃ g, Ready (T:=T) p K A 1 g := by
  obtain ⟨d,pos,l⟩ := L.used_clear ha 1
  let I := (Arrow.id p : Arrow (End.encoding m) p p).unit
  refine ⟨enlarge d (endpoint I),⟨1,by decide,?_⟩,
    enlarge_control (endpoint_ctrl (Arrow.id p) e) d,?_⟩
  · intro x
    change EndpointNorm.g x ≤ 1*((d:Rat)*EndpointNorm.g ((1:End m) x))
    rw [one_eval,Rat.one_mul]
    have w := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (show 1≤d from pos))
      (EndpointNorm.nonneg x)
    simpa only [show ((1:Nat):Rat)=1 by rfl,Rat.one_mul] using w
  · intro x hx ne
    have e := l x hx
    rw [one_eval] at e
    have nz : scale (d:Rat) x≠zero := by
      intro h; apply ne; funext i
      have u : (d:Rat)*x i=(d:Rat)*0 := by rw [Rat.mul_zero]; exact congrFun h i
      have dp := Rat.natCast_pos.mpr pos
      apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ dp <;> change _ ≤ _ <;> simp only [zero,u] <;> exact Std.le_refl _
    have r := EndpointNorm.minimum e nz
    change 1≤((1:Nat):Rat)*((d:Rat)*EndpointNorm.g ((1:End m) x))
    rw [one_eval,show ((1:Nat):Rat)=1 by rfl,Rat.one_mul]
    rw [←Rat.intCast_natCast,EndpointNorm.int_scale] at r
    exact r
end SFTDimension.ClockTrace.Flex.Frame
