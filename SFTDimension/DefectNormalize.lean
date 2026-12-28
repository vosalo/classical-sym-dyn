import SFTDimension.DefectGuard
import SFTDimension.Radius

/-! A conjugacy on shifts with bounded clusters of failures of p-periodicity
can be recentered orbit by orbit, preserving its periodic action. -/
namespace SFTDimension.Defect
open OrbitCount Topology
variable {d e p w : Nat} {A : Mat d d} {B : Mat e e} {x y : Point A}

theorem bad_shift (t i : Int) :
    Bad p (x.shift t) i ↔ Bad p x (t+i) := by
  simp [Bad,Point.shift,Int.add_assoc]

theorem clean (h : ¬ Bad p x i) : x.word i = x.word (i+p) :=
  Classical.byContradiction h

theorem none_iff : (¬ ∃ i, Bad p x i) ↔ x.shift p = x := by
  constructor
  · intro h
    apply Point.ext
    funext i
    change x.word (p+i) = _
    rw [Int.add_comm]
    exact (clean (fun u => h ⟨i,u⟩)).symm
  · rintro e ⟨i,u⟩
    apply u
    rw [Int.add_comm]
    exact congrArg (fun z : Point A => z.word i) e.symm

def First (p : Nat) (x : Point A) (i : Int) :=
  Bad p x i ∧ ∀ j, Bad p x j → i ≤ j

theorem first_ex (a : Narrow A p w) (u : ∃ i, Bad p x i) : ∃ i, First p x i := by
  obtain ⟨i,b⟩ := u
  suffices ∀ n : Nat, ∀ j, Bad p x j → j ≤ i-w+n → ∃ k, First p x k from
    this w i b (by omega)
  intro n
  induction n with
  | zero =>
    intro j bj le
    exact ⟨j,bj,fun k bk => by have := a x k i bk b; omega⟩
  | succ n ih =>
    intro j bj le
    by_cases h : ∃ k, Bad p x k ∧ k < j
    · obtain ⟨k,bk,lt⟩ := h
      exact ih k bk (by omega)
    exact ⟨j,bj,fun k bk => by exact Int.le_of_not_gt (fun l => h ⟨k,bk,l⟩)⟩

noncomputable def mark (p : Nat) (x : Point A) : Int := by
  classical
  exact if h : ∃ i, First p x i then Classical.choose h else 0

theorem marked (a : Narrow A p w) (u : ∃ i, Bad p x i) :
    First p x (mark p x) := by
  simp only [mark,dif_pos (first_ex a u)]
  exact Classical.choose_spec _

theorem mark_shift (a : Narrow A p w) (u : ∃ i, Bad p x i) (t : Int) :
    mark p (x.shift t) = mark p x - t := by
  have b := marked a u
  have c := marked (x:=x.shift t) a ⟨mark p x-t,(bad_shift _ _).mpr (by
    rw [show t+(mark p x-t)=mark p x by omega]; exact b.1)⟩
  have l := b.2 _ ((bad_shift _ _).mp c.1)
  have r := c.2 (mark p x-t) ((bad_shift _ _).mpr (by
    rw [show t+(mark p x-t)=mark p x by omega]; exact b.1))
  omega

noncomputable def offsetBy (p : Nat) (x : Point A) (y : Point B) : Int :=
  p * (mark p y - mark p x).tdiv (p:Int)

theorem swap (x : Point A) (y : Point B) : offsetBy p y x = -offsetBy p x y := by
  unfold offsetBy
  rw [← Int.neg_sub (mark p y),Int.neg_tdiv,Int.mul_neg]

noncomputable def adjust (p : Nat) (F : BlockIso A B) (x : Point A) :=
  (F.act x).shift (offsetBy p x (F.act x))

variable (a : Narrow A p w) (b : Narrow B p w) (hp : 0 < p) (F : BlockIso A B)
include a b
theorem offset_shift (x : Point A) (t : Int) :
    offsetBy p (x.shift t) ((F.act x).shift t) = offsetBy p x (F.act x) := by
  unfold offsetBy
  by_cases u : ∃ i, Bad p x i
  · have v : ∃ i, Bad p (F.act x) i := Classical.byContradiction fun e =>
      none_iff.mpr ((F.period _ _).mp (none_iff.mp e)) u
    rw [mark_shift a u,mark_shift b v,show mark p (F.act x)-t-(mark p x-t)=
      mark p (F.act x)-mark p x by omega]
  have z {n : Nat} {C : Mat n n} (y : Point C) (h : y.shift p = y) : mark p y = 0 := by
    exact dif_neg (fun e => none_iff.mpr h (Exists.imp (fun _ q => q.1) e))
  have g := none_iff.mp u
  have f := (F.period _ _).mpr g
  rw [z _ g,z _ f,z _ (shift_period g t),z _ (shift_period f t)]

theorem covariance (x : Point A) (t : Int) :
    adjust p F (x.shift t) = (adjust p F x).shift t := by
  unfold adjust
  rw [F.forward.shift,offset_shift a b F,shift_add,shift_add,Int.add_comm]

theorem invert (x : Point A) : adjust p F.flip (adjust p F x) = x := by
  let t := offsetBy p x (F.act x)
  change (F.inv ((F.act x).shift t)).shift (offsetBy p ((F.act x).shift t)
    (F.inv ((F.act x).shift t))) = x
  rw [F.backward.shift,F.left,swap,offset_shift a b F,shift_add,show t + -offsetBy p x (F.act x) = 0 by omega,shift_zero]

include hp
theorem near (x : Point A) (i : Int) (hi : Bad p (adjust p F x) i) :
    ∃ j, Bad p x j ∧ i-(w+p:Nat) ≤ j ∧ j ≤ i+(w+p:Nat) := by
  let t := offsetBy p x (F.act x)
  have c : Bad p (F.act x) (t+i) := (bad_shift _ _).mp hi
  have f := marked b ⟨_,c⟩
  have g := marked (x:=x) a (Classical.byContradiction fun e =>
    none_iff.mpr ((F.period _ _).mpr (none_iff.mp e)) ⟨_,c⟩)
  have l := f.2 _ c
  have r := b _ _ _ f.1 c
  let z := mark p (F.act x) - mark p x
  have eq : z.tmod p + t = z := Int.tmod_add_mul_tdiv z p
  have lo := Int.emod_nonneg z (by omega : (p:Int) ≠ 0)
  have up := Int.emod_lt_of_pos z (by omega : (0:Int) < p)
  rw [Int.tmod_eq_emod] at eq
  refine ⟨_,g.1,?_⟩
  dsimp only [z] at *
  split at eq <;> omega
end SFTDimension.Defect
