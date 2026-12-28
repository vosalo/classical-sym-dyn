import SFTDimension.FlexSimple

/-! A robustness margin for moving one layer of a flag at a time.
The outside radius can lose a factor two. A proper predecessor costs
at most m−1 coordinates, which pays for the loss at the original height. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

variable {W : Lat m} {x y : VecQ m} {r : Rat}

theorem Super.Closed.minus (l : Super.Closed A) (hx : A x) (hy : A y) :
    A (Normalization.minus x y) := by
  have t := l.add hx (l.neg hy)
  have e : plus x (scale (-1) y)=Normalization.minus x y := by
    funext j; simp only [plus,scale,Normalization.minus]; grind
  rwa [e] at t

theorem sub_out (l : Super.Closed A) (hw : Normalization.Space W)
    (hx : A x) (nx : ¬ W x) (hy : A y) (wy : W y) {j : Nat} (pj : 0<j) :
    A ((j:Int) • x - y) ∧ ¬ W ((j:Int) • x - y) := by
  refine ⟨l.minus (l.int hx _) hy,?_⟩
  intro t
  apply nx
  have eq : plus ((j:Int) • x - y) y = scale (j:Rat) x := by
    funext i; change ((j:Int):Rat)*x i-y i+y i=(j:Rat)*x i
    rw [Rat.intCast_natCast]; grind
  have u := hw.add t wy
  rw [eq] at u
  have f := hw.mul (j:Rat)⁻¹ u
  have he : scale (j:Rat)⁻¹ (scale (j:Rat) x)=x := by
    funext i; simp only [scale,←mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr pj)),one_mul]
  rwa [he] at f

theorem combination (l : Super.Closed A) (hw : Normalization.Space W)
    (w : Nat → VecQ m) (c : Nat → Int) (k : Nat)
    (ok : ∀ i, i<k → A (w i) ∧ W (w i)) :
    A (linear w c k) ∧ W (linear w c k) := by
  induction k with
  | zero => exact ⟨l.origin,hw.zero⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (fun i hi=>ok i (by omega))
    obtain ⟨d,e⟩ := ok k (by omega)
    exact ⟨l.add a (l.int d _),hw.add b (hw.mul _ e)⟩

def expense (m K : Nat) := 2*(4*m*K+1)^(m-1)

theorem expense_le (d : 0<m) (k : 0<K) : 2*expense m K ≤ gap m K := by
  have e : 2≤4*m*K+1 := by have := Nat.mul_pos (Nat.mul_pos (show 0<4 by decide) d) k; omega
  unfold expense gap
  conv => rhs; rhs; arg 2; rw [show m=m-1+1 by omega]
  rw [Nat.pow_succ,Nat.mul_comm 2 (2*_)]
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ e)

theorem separate (l : Super.Closed A) (hw : Normalization.Space W)
    (hx : A x) (nx : ¬ W x) (pr : 0≤r)
    (away : ∀ z,A z→¬W z→r≤g.len z)
    (w : Nat → VecQ m) (D : Nat) (c : Nat → Int) (pd : 0<D)
    (ok : ∀ i, i<m-1 → A (w i) ∧ W (w i) ∧ g.len (w i) ≤ ((2*K:Nat):Rat)*r)
    (eq : (D:Int) • y = linear w c (m-1)) :
    r ≤ (expense m K:Rat)*g.len (minus x y) := by
  let Q := 4*m*K+1
  have margin : 2*((m-1)*(2*K)) ≤ Q := by
    have e := Nat.mul_le_mul_right (2*K) (Nat.sub_le m 1)
    have f : 2*(m*(2*K))=4*m*K := by
      rw [show 4=2*2 by decide]; ac_rfl
    unfold Q; omega
  have z := g.distance (w:=w) (m:=m-1) (K:=2*K) x (show 0<Q by unfold Q; omega)
    pd pr (fun i h=>by rw [nsmul_eq_natCast_mul]; exact (ok i h).2.2)
    (fun j pj _ a=>by
      obtain ⟨u,v⟩ := combination l hw w a (m-1) (fun i hi=>⟨(ok i hi).1,(ok i hi).2.1⟩)
      obtain ⟨t,s⟩ := sub_out l hw hx nx u v pj
      exact away _ t s) c margin
  rw [←eq,←IntModule.zsmul_sub,g.scale,nsmul_eq_natCast_mul,nsmul_eq_natCast_mul,
    nsmul_eq_natCast_mul] at z
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr pd)
  conv => rhs; rw [←Rat.mul_assoc,Rat.mul_comm (D:Rat),Rat.mul_assoc]
  exact z

theorem normalized_lower {D b : Nat} (d : 0<m) (k : 0<K)
    {t : Rat} (pt : 0<t) (rt : t≤((2*D*b:Nat):Rat)*r)
    (err : r≤(expense m K:Rat)*g.len (minus x y))
    (z : VecQ m) (e : scale t z = minus x y) :
    1 ≤ ((gap m K * D * b:Nat):Rat)*g.len z := by
  rw [←e,gauge_scale_nonneg g (Rat.le_of_lt pt)] at err
  apply Rat.le_of_mul_le_mul_left _ pt
  rw [Rat.mul_one]
  apply Rat.le_trans rt
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left err Rat.natCast_nonneg)
  have le : 2*D*b*expense m K ≤ gap m K*D*b := by
    rw [show 2*D*b*expense m K=2*expense m K*D*b by ac_rfl]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (expense_le d k))
  rw [←Rat.mul_assoc,←Rat.natCast_mul]
  have z' := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le)
    (Rat.mul_nonneg (Rat.le_of_lt pt) (g.nonneg z))
  exact Rat.le_trans z' (by grind)

end SFTDimension.ClockTrace.Flex.Frame
