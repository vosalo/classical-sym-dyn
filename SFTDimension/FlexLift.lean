import SFTDimension.FlexChart
import SFTDimension.ClockCorrection

/-! Lift a prescribed localized corner inverse pair to the original
integral order, keeping the forward numerator and its delay. -/
namespace SFTDimension.ClockTrace.Flex
open Lean.Grind Semiring AddCommGroup OrderGraph.RationalCoordinate
open OrderGraph.LocalizedCornerReadout CornerLift
open OrderGraph.CornerCoordinateEvaluation
variable {n : Nat} (T : Setup n)

def rawOrder : ClosedSpec (Algebra T) where
  mem x := (End.encoding n).IntEntry x.val
  one := (End.encoding n).intEntry_one
  zero := integer_zero
  add := fun h k => integer_add h k
  neg := fun h => integer_neg h
  mul := fun h k => (End.encoding n).intEntry_mul h k

variable {T} {p q : Algebra T}

theorem numerator (hp : p*p=p) (hq : q*q=q)
    (op : (rawOrder T).mem p) (oq : (rawOrder T).mem q)
    {a : RingQ T} (h : Corner (proj T p) (proj T q) a)
    (k : Nat) (ok : (ordinary T).mem (time T^k*a)) :
    ∃ x, (rawOrder T).mem x ∧ Corner p q x ∧ proj T x=time T^k*a := by
  obtain ⟨b,hb,e⟩ := ok
  refine ⟨q*b*p,(rawOrder T).mul ((rawOrder T).mul oq hb) op,
    (corner_iff hp hq _).mpr ⟨b,rfl⟩,?_⟩
  rw [(quotient_image T).mul,(quotient_image T).mul,e,←mul_assoc,
      ←move_power _ _ (time_central T _) k,mul_assoc,h.r,mul_assoc,h.l]

theorem delayed_error {x y : Algebra T} {a b : RingQ T} {k l : Nat}
    (hx : proj T x=time T^k*a) (hy : proj T y=time T^l*b)
    (eq : b*a=proj T p) :
    Nil (clock T^(k+l+1)*p-clock T*(y*x)) := by
  have inv : invisible T (clock T^(k+l)*p-y*x) := by
    apply (project_eq T _ _).mp
    rw [(quotient_image T).mul,(quotient_image T).power,(quotient_image T).mul,hx,hy]
    change time T^(k+l)*_=_ 
    rw [mul_assoc (time T^l),←mul_assoc b,←move_power _ b (time_central T b) k]
    rw [mul_assoc,eq,←mul_assoc,←pow_add,Nat.add_comm l k]
  have z := Null.nilTime inv (regular T) (sub_detect _)
  rw [mulsub,←mul_assoc,←move_power _ _ (rfl : clock T*clock T=clock T*clock T) (k+l),
      ←pow_succ] at z
  exact z

theorem prescribed (ht : (rawOrder T).mem (clock T))
    (hp : p*p=p) (hq : q*q=q) (op : (rawOrder T).mem p) (oq : (rawOrder T).mem q)
    (u : LocalPair (ordinary T) (timeUnit T) (proj T p) (proj T q)) :
    ∃ (k j : Nat) (x z : Algebra T), (rawOrder T).mem x ∧ (rawOrder T).mem z ∧
      Corner p q x ∧ proj T x=time T^k*u.pair.x ∧
      z*x=clock T^(k+j)*p ∧ x*z=clock T^(k+j)*q := by
  obtain ⟨k,ak⟩ := u.xloc
  obtain ⟨l,bl⟩ := u.yloc
  obtain ⟨x,ox,sx,hx⟩ := numerator hp hq op oq u.pair.sx k ak
  obtain ⟨y,oy,sy,hy⟩ := numerator hq hp oq op u.pair.sy l bl
  have nl := delayed_error hx hy u.pair.yx
  have nr := delayed_error hy hx u.pair.xy
  rw [Nat.add_comm l k] at nr
  have cen (a : Algebra T) := move_power _ a (central T a) (k+l+1)
  have hc (i : Nat) : (rawOrder T).mem (clock T^i) := by
    induction i with
    | zero => rw [pow_zero]; exact (rawOrder T).one
    | succ i ih => rw [pow_succ]; exact (rawOrder T).mul ih ht
  have back : Corner q p (clock T*y) :=
    ⟨by rw [←mul_assoc,←central,mul_assoc,sy.l],by rw [mul_assoc,sy.r]⟩
  rw [←mul_assoc (clock T) y x] at nl
  rw [←mul_assoc (clock T) x y,central,mul_assoc] at nr
  obtain ⟨m,z,hm,oz,le,ri⟩ := exact_powers (rawOrder T) cen hp hq sx back (hc _) oq ox
    ((rawOrder T).mul ht oy) nl nr
  have bound : k ≤ (k+l+1)*m :=
    Nat.le_trans (by omega : k ≤ k+l+1) (Nat.le_mul_of_pos_right _ hm)
  refine ⟨k,(k+l+1)*m-k,x,z,ox,oz,sx,hx,?_,?_⟩
  · rw [Nat.add_sub_of_le bound,power_mul,le]
  · rw [Nat.add_sub_of_le bound,power_mul,ri]

end SFTDimension.ClockTrace.Flex
