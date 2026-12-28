import SFTDimension.FlexSeparation
import SFTDimension.FlexPartialBasis
import SFTDimension.FlexGridCompose

/-! No adapted basis is needed in the layer induction. At each step
use the span of *all* currently short vectors, clear only the particular
error, and round in the earlier lattice. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m K : Nat} {T : Setup n} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m
variable {A B : Lat m} {g h : Gauge m} {F G : U (End m)}
variable {u : Arrow (End.encoding m) p q} {v : Arrow (End.encoding m) p s}

variable {W V : Lat m} {x y : VecQ m} {r : Rat}

def Generated (A W : Lat m) (g : Gauge m) (r : Rat) :=
  ∀ Z : Lat m, Normalization.Space Z →
    (∀ x,A x ∧ W x ∧ g.len x ≤ r → Z x) → ∀ x,W x→Z x

theorem Generated.expand (l : Super.Closed A) (hw : Normalization.Space W)
    (gen : Generated A W g r) (pr : 0≤r) (out : ∃ x, ¬ W x) (hy : W y) :
    ∃ (w : Nat → VecQ m) (D : Nat) (c : Nat → Int), 0<D ∧
      (∀ i, i<m-1 → A (w i) ∧ W (w i) ∧ g.len (w i)≤r) ∧
      (D:Int) • y = linear w c (m-1) := by
  obtain ⟨w,D,c,d,k,e⟩ := span_clear (P:=fun x=>A x ∧ W x ∧ g.len x≤r)
    hw (fun _ z=>z.2.1) gen out hy
  refine ⟨w,D,c,d,?_,e⟩
  intro i hi
  rcases k i hi with a|a
  · exact a
  · rw [a]; exact ⟨l.origin,hw.zero,by change g.len 0 ≤ r; rw [g.zero]; exact pr⟩

theorem Generated.separation (l : Super.Closed A) (hw : Normalization.Space W)
    (gen : Generated A W g (((2*K:Nat):Rat)*r)) (pr : 0≤r)
    (away : ∀ z,A z→¬W z→r≤g.len z)
    (hx : A x) (nx : ¬ W x) (hy : W y) :
    r ≤ (expense m K:Rat)*g.len (minus x y) := by
  obtain ⟨w,D,c,d,t,e⟩ := gen.expand l hw (Rat.mul_nonneg Rat.natCast_nonneg pr) ⟨x,nx⟩ hy
  exact separate l hw hx nx pr away w D c d t e

theorem Generated.round (l : Super.Closed A) (hw : Normalization.Space W)
    {b : Nat} (gen : Generated A W g (b:Rat)) (out : ∃ x, ¬ W x) (hy : W y) :
    ∃ z, A z ∧ W z ∧ g.len (minus y z) ≤ (((m-1)*b:Nat):Rat) := by
  obtain ⟨w,D,c,d,t,e⟩ := gen.expand l hw Rat.natCast_nonneg out hy
  let a (i : Nat) := c i / (D:Int)
  obtain ⟨u,v⟩ := combination l hw w a (m-1) (fun i hi=>⟨(t i hi).1,(t i hi).2.1⟩)
  refine ⟨_,u,v,?_⟩
  have eq : (D:Int) • (y - linear w a (m-1)) =
      linear w (fun i=>c i-(D:Int)*a i) (m-1) := by
    rw [IntModule.zsmul_sub,e,linear_scale,linear_sub]
  have z := g.linear_bound (K:=1) (Q:=1) (D:=D) (m:=m-1) (w:=w) (r:=(b:Rat))
    (a:=fun i=>c i-(D:Int)*a i)
    (fun i hi=>by rw [NatModule.one_nsmul]; exact (t i hi).2.2)
    (by
      intro i _
      have p : 0<(D:Int) := by omega
      have := Int.emod_add_mul_ediv (c i) D
      have := Int.emod_nonneg (c i) (Int.ne_of_gt p)
      have := Int.emod_lt_of_pos (c i) p
      dsimp only [a]; omega) Rat.natCast_nonneg
  rw [←eq,g.scale,NatModule.one_nsmul,NatModule.one_nsmul,
    nsmul_eq_natCast_mul,nsmul_eq_natCast_mul,nsmul_eq_natCast_mul] at z
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr d)
  conv => rhs; rw [Rat.natCast_mul,←Rat.mul_assoc,Rat.mul_comm (D:Rat),Rat.mul_assoc]
  exact z

theorem Generated.weaken {s : Rat} (a : Generated A W g r) (e : r≤s) :
    Generated A W g s := fun Z hz z=>a Z hz fun x h=>z x ⟨h.1,h.2.1,Rat.le_trans h.2.2 e⟩

theorem Generated.step (l : Super.Closed A) (hw : Normalization.Space W)
    (hv : Normalization.Space V) (incl : ∀ x,W x→V x) (out : ∃ x, ¬ W x)
    {b : Nat} (k : K≤b) (S : End m) (pr : 0<r)
    (prev : Generated A W (preGauge g S) (b:Rat))
    (curr : Generated A V g ((K:Rat)*r))
    (layer : ∀ x,V x→∃ y,W y ∧ S x=plus (scale r⁻¹ x) (S y)) :
    Generated A V (preGauge g S) (((m+1)*b:Nat):Rat) := by
  intro Z hz hz'
  have cost : K+(m-1)*b≤(m+1)*b := by
    have := Nat.mul_le_mul_right b (Nat.sub_le m 1)
    rw [Nat.succ_mul]; omega
  have earlier : ∀ x,W x→Z x := by
    apply prev Z hz
    rintro x ⟨a,w,t⟩
    exact hz' x ⟨a,incl _ w,Rat.le_trans t (Rat.natCast_le_natCast.mpr
      (by rw [Nat.succ_mul]; omega))⟩
  apply curr Z hz
  rintro x ⟨a,v,t⟩
  obtain ⟨y,wy,e⟩ := layer x v
  obtain ⟨z,az,wz,hz''⟩ := prev.round l hw out wy
  have short : g.len (scale r⁻¹ x)≤(K:Rat) := by
    rw [gauge_scale_nonneg g (Rat.le_of_lt (Rat.inv_pos.mpr pr))]
    apply Rat.le_of_mul_le_mul_left _ pr
    rw [←mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt pr),one_mul,Rat.mul_comm r]
    exact t
  have hit : Z (minus x z) := by
    apply hz' _ ⟨l.minus a az,hv.sub v (incl _ wz),?_⟩
    change g.len (S (minus x z))≤_
    have u : S (minus x z)=plus (scale r⁻¹ x) (S (minus y z)) := by
      rw [S.lin.sub,e,S.lin.sub]; funext i; simp only [plus,minus]; grind
    rw [u]
    apply Rat.le_trans (g.tri _ _)
    apply Rat.le_trans (OrderedAdd.add_le_add short hz'')
    rw [←Rat.natCast_add]; exact Rat.natCast_le_natCast.mpr cost
  have z' := hz.add hit (earlier _ wz)
  rwa [show plus (minus x z) z=x by funext i; simp only [plus,minus]; grind] at z'

theorem Generated.finish (full : ∀ x,W x) (u : Generated A W g (radius m K:Rat)) :
    Spanned A K g := by
  obtain ⟨F,z⟩ := pick_basis (fun x=>A x ∧ W x ∧ g.len x≤(radius m K:Rat))
    (fun Z hz incl x=>u Z hz incl x (full x))
  exact ⟨F,fun i=>(z i).1,fun i=>(z i).2.2⟩
end SFTDimension.ClockTrace.Flex.Frame
