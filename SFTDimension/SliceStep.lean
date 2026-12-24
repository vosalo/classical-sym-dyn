import SFTDimension.PairRank
import SFTDimension.TransportRangeAlgebra

/-!
Between two cuts i and i+t, advance just the first coordinate in the
forward direction and just the second in the reverse direction. Both
composites advance both coordinates by t. The two projections together
are injective, so these identities on pairs give signed transports.
-/
namespace SFTDimension.Signed.Slice
variable {d e f k i t : Nat} {A : ZMat d d} {B : ZMat e e}
  {R : ZMat d e} {S : ZMat e d} {h : IntegralSE A B R S k}

variable (P : Slice h i)
theorem pair (x : Vec P.m) :
    R (P.V x) = B.iter i (P.W x) ∧ A.iter (k-i) (P.V x) = S (P.W x) :=
  (P.sp _ _).mpr ⟨x,rfl,rfl⟩

private theorem lift (F : ZMat f d) (G : ZMat f e)
    (ok : ∀ x, R (F x) = B.iter i (G x) ∧ A.iter (k-i) (F x) = S (G x)) :
    ∃ U : ZMat f P.m, (∀ x, P.V (U x) = F x) ∧ (∀ x, P.W (U x) = G x) := by
  have cov (x) := (P.sp _ _).mp (ok x)
  let c := fun x => Classical.choose (cov x)
  have hc (x) : P.V (c x) = F x ∧ P.W (c x) = G x := Classical.choose_spec (cov x)
  refine ⟨⟨c,?_⟩,fun x => (hc x).1,fun x => (hc x).2⟩
  intro u v j
  have eq : c (fun a => u a + v a) = fun a => c u a + c v a := by
    apply P.inj
    · rw [(hc _).1,funext (P.V.add _ _),(hc u).1,(hc v).1,funext (F.add _ _)]
    · rw [(hc _).2,funext (P.W.add _ _),(hc u).2,(hc v).2,funext (G.add _ _)]
  exact congrFun eq j

private theorem clock_exists :
    ∃ C : ZMat P.m P.m, (∀ x, P.V (C x) = A (P.V x)) ∧ (∀ x, P.W (C x) = B (P.W x)) := by
  apply P.lift (P.V.mul A) (P.W.mul B)
  intro x
  change R (A (P.V x)) = B.iter i (B (P.W x)) ∧ A.iter (k-i) (A (P.V x)) = S (B (P.W x))
  rw [h.forward,(P.pair x).1,B.turn,A.turn,(P.pair x).2,h.backward]
  exact ⟨rfl,rfl⟩

noncomputable def clock : ZMat P.m P.m := Classical.choose P.clock_exists

theorem clock_V (x : Vec P.m) : P.V (P.clock x) = A (P.V x) :=
  (Classical.choose_spec P.clock_exists).1 x

theorem clock_W (x : Vec P.m) : P.W (P.clock x) = B (P.W x) :=
  (Classical.choose_spec P.clock_exists).2 x

@[simp] theorem start_clock (h : IntegralSE A B R S k) : (start h).clock = A :=
  ZMat.ext (funext (start h).clock_V)

@[simp] theorem stop_clock (h : IntegralSE A B R S k) : (stop h).clock = B :=
  ZMat.ext (funext (stop h).clock_W)

theorem iter_V (t : Nat) (x : Vec P.m) : P.V (P.clock.iter t x) = A.iter t (P.V x) := by
  induction t with
  | zero => rfl
  | succ t ih => exact (P.clock_V _).trans (congrArg A.act ih)

theorem iter_W (t : Nat) (x : Vec P.m) : P.W (P.clock.iter t x) = B.iter t (P.W x) := by
  induction t with
  | zero => rfl
  | succ t ih => exact (P.clock_W _).trans (congrArg B.act ih)

/-- The factor maps for an arbitrary interval of cuts. The interval can
also be empty, to change coordinates on the same integral pair space. -/
theorem jump (Q : Slice h (i+t)) (hi : i+t ≤ k) :
    ∃ u : Transport P.clock Q.clock, u.k = 0 ∧ u.l = t ∧
      (∀ x, Q.V (u.R x) = A.iter t (P.V x)) ∧ (∀ x, Q.W (u.R x) = P.W x) ∧
      (∀ y, P.V (u.S y) = Q.V y) ∧ (∀ y, P.W (u.S y) = B.iter t (Q.W y)) := by
  obtain ⟨U,uv,uw⟩ := Q.lift (P.V.mul (A.iter t)) P.W (by
    intro x
    change R (A.iter t (P.V x)) = B.iter (i+t) (P.W x) ∧
      A.iter (k-(i+t)) (A.iter t (P.V x)) = S (P.W x)
    constructor
    · rw [h.power,(P.pair x).1,Transport.iter_add]
    · rw [← Transport.iter_add,show t+(k-(i+t)) = k-i by omega,(P.pair x).2])
  obtain ⟨Z,zv,zw⟩ := P.lift Q.V (Q.W.mul (B.iter t)) (by
    intro y
    change R (Q.V y) = B.iter i (B.iter t (Q.W y)) ∧
      A.iter (k-i) (Q.V y) = S (B.iter t (Q.W y))
    constructor
    · rw [(Q.pair y).1,← Transport.iter_add,Nat.add_comm t i]
    · rw [h.power_back,← (Q.pair y).2,← Transport.iter_add,
        show k-(i+t)+t = k-i by omega])
  change ∀ x, Q.V (U x) = A.iter t (P.V x) at uv
  change ∀ y, P.W (Z y) = B.iter t (Q.W y) at zw
  refine ⟨⟨U,Z,0,t,?_⟩,rfl,rfl,uv,uw,zv,zw⟩
  rw [Nat.zero_add]
  constructor
  · intro x
    apply Q.inj
    · rw [uv,P.clock_V,Q.clock_V,uv,A.turn]
    · rw [uw,P.clock_W,Q.clock_W,uw]
  · intro y
    apply P.inj
    · rw [zv,Q.clock_V,P.clock_V,zv]
    · rw [zw,Q.clock_W,P.clock_W,zw,B.turn]
  · intro x
    apply P.inj
    · rw [zv,uv,P.iter_V]
    · rw [zw,uw,P.iter_W]
  · intro y
    apply Q.inj
    · rw [uv,zv,Q.iter_V]
    · rw [uw,zw,Q.iter_W]

/-- Neighboring bases give a lag-one transport. -/
theorem step (Q : Slice h (i+1)) (hi : i < k) :
    ∃ u : Transport P.clock Q.clock, u.k = 0 ∧ u.l = 1 ∧
      (∀ x, Q.V (u.R x) = A (P.V x)) ∧ (∀ x, Q.W (u.R x) = P.W x) ∧
      (∀ y, P.V (u.S y) = Q.V y) ∧ (∀ y, P.W (u.S y) = B (Q.W y)) :=
  P.jump Q hi

end SFTDimension.Signed.Slice
