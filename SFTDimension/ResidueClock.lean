import SFTDimension.FlexUnit

/-! A rational stable inverse in the ambient matrix algebra automatically
belongs to the constrained algebra. Changing the weight to a scalar
multiple of the stable projector preserves the trace kernel. -/
namespace SFTDimension.ClockTrace.Flex
open Lean.Grind Semiring OrderGraph.RationalCoordinate
variable {n : Nat} (T : Setup n) {W : End n}

/-- The two reflexive inverse identities, with commutation. -/
structure StableInverse (A W : End n) : Prop where
  comm : A*W=W*A
  onImage : A*W*A=A
  onBack : W*A*W=W

private theorem val_power (a : Algebra T) (k : Nat) : (a^k).val=a.val^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,pow_succ,←ih]; rfl

theorem inverse_inside (s : StableInverse T.tick W) :
    T.ring.mem (T.tick*W) ∧ T.ring.mem W := by
  obtain ⟨k,z,h⟩ := regular T (clock T)
  have e : (clock T^(k+1)).val*z.val*(clock T^(k+1)).val=(clock T^(k+1)).val :=
    congrArg Subtype.val h
  rw [val_power] at e
  change T.tick^(k+1)*z.val*T.tick^(k+1)=T.tick^(k+1) at e
  have act (j : Nat) : T.tick*W*T.tick^(j+1)=T.tick^(j+1) := by
    rw [Nat.add_comm,pow_add,←mul_assoc,pow_succ T.tick 0,pow_zero,one_mul,s.onImage]
  have proj (j : Nat) : T.tick^(j+1)*W^(j+1)=T.tick*W := by
    rw [←prod_power _ _ s.comm]
    induction j with
    | zero => rw [pow_succ,pow_zero,one_mul]
    | succ j ih => rw [pow_succ _ (j+1),ih,←mul_assoc,s.onImage]
  have c := move_power _ _ (T.comm _ z.property) (k+1)
  have q : T.tick^(k+1)*(T.tick*W)=T.tick^(k+1) := by
    rw [move_power _ _ (show T.tick*(T.tick*W)=T.tick*W*T.tick by
      rw [mul_assoc T.tick W,s.comm.symm]),act]
  have j := congrArg (fun x => x*W^(k+1)) e
  dsimp only at j
  rw [mul_assoc,proj,c,mul_assoc,q] at j
  have mem : ∀ i : Nat, T.ring.mem (T.tick^i) := by
    intro i
    change T.ring.mem ((clock T).val^i)
    rw [←val_power]; exact Subtype.property _
  have g : T.ring.mem (T.tick*W) := j ▸ T.ring.mul z.property (mem (k+1))
  refine ⟨g,?_⟩
  have w := congrArg (fun x => x*W) j
  dsimp only at w
  rw [pow_succ,mul_assoc,mul_assoc,s.comm,s.onBack] at w
  rw [←w]
  exact T.ring.mul z.property (T.ring.mul (mem k) (s.comm ▸ g))

theorem projector_central (s : StableInverse T.tick W) (x : End n) (hx : T.ring.mem x) :
    T.tick*W*x=x*(T.tick*W) := by
  have a : T.tick*W*x*(T.tick*W) = x*(T.tick*W) := by
    rw [←mul_assoc _ T.tick W,mul_assoc _ x T.tick,←T.comm x hx,←mul_assoc,
      s.onImage,T.comm,mul_assoc]
    exact hx
  have b : T.tick*W*x*(T.tick*W) = T.tick*W*x := by
    rw [s.comm,mul_assoc W,T.comm x hx,mul_assoc W,mul_assoc x,←mul_assoc T.tick W,s.onImage]
  exact b.symm.trans a

private theorem scale_comm (a : Rat) (x : End n) : End.scalar a * x=x*End.scalar a := by
  apply End.ext; funext v
  exact (x.lin.mul a v).symm

def replaceClock (s : StableInverse T.tick W) (a : Rat) : Setup n where
  ring := T.ring
  scalar := T.scalar
  rows := T.rows
  spec := T.spec
  tick := End.scalar a * (T.tick*W)
  inside := T.ring.mul (T.scalar _) (inverse_inside T s).1
  comm x hx := by rw [mul_assoc,projector_central T s x hx,←mul_assoc,scale_comm,mul_assoc]

private theorem factor_null {C K : Type} [Ring C] [Zero K] {tr : C → K} {A B x : C}
    (d : Detect tr) (h : Null tr A x) (v : C) (e : B = v*A) : Null tr B x := by
  intro y
  rw [e,mul_assoc v,mul_assoc v,d.cycle,mul_assoc (A*x)]
  exact h _

theorem replace_iff (s : StableInverse T.tick W) {a : Rat} (nz : a ≠ 0) (x : Algebra T) :
    invisible (replaceClock T s a) x ↔ invisible T x := by
  let U := replaceClock T s a
  change Null (subTrace T.ring) (show Algebra T from clock U) x ↔
    Null (subTrace T.ring) (clock T) x
  constructor
  · intro h
    apply factor_null (sub_detect _) h
      (show Algebra T from ⟨End.scalar (1/a)*T.tick,T.ring.mul (T.scalar _) T.inside⟩)
    apply Subtype.ext
    change T.tick = End.scalar (1/a)*T.tick*(End.scalar a*(T.tick*W))
    have inv : End.scalar (1/a)*End.scalar a=(1:End n) := by
      apply End.ext; funext v i
      change 1/a*(a*v i)=End.scalar 1 v i
      rw [←Rat.mul_assoc,Rat.div_mul_cancel nz]; rfl
    rw [mul_assoc,←mul_assoc T.tick,←scale_comm,mul_assoc (End.scalar a),←mul_assoc (End.scalar (1/a)) (End.scalar a),inv,one_mul,
      s.comm,←mul_assoc T.tick W,s.onImage]
  · intro h
    apply factor_null (sub_detect _) h
      (show Algebra T from ⟨End.scalar a*W,T.ring.mul (T.scalar _) (inverse_inside T s).2⟩)
    apply Subtype.ext
    change End.scalar a * (T.tick*W) = End.scalar a*W*T.tick
    rw [mul_assoc,s.comm]

theorem scalar_time (s : StableInverse T.tick W) (a : Rat) :
    time (replaceClock T s a) =
      proj (replaceClock T s a) ⟨End.scalar a,T.scalar _⟩ := by
  apply (project_eq _ _ _).mpr
  intro y
  have e : clock (replaceClock T s a) * clock (replaceClock T s a) =
      clock (replaceClock T s a) * ⟨End.scalar a,T.scalar _⟩ := by
    apply Subtype.ext
    let P := T.tick*W
    have id : P*P=P := by unfold P; rw [←mul_assoc,s.onImage]
    change End.scalar a*P*(End.scalar a*P)=End.scalar a*P*End.scalar a
    rw [←mul_assoc, mul_assoc (End.scalar a) P,←scale_comm a P,
      mul_assoc (End.scalar a),mul_assoc (End.scalar a),id]
  rw [mulsub,e,AddCommGroup.sub_self,zero_mul]
  exact (sub_detect _).nil _ ⟨1,by rw [pow_succ,pow_zero,one_mul]⟩

#print axioms inverse_inside
#print axioms replace_iff
#print axioms scalar_time
end SFTDimension.ClockTrace.Flex
