import SFTDimension.RadicalSGReduction
import SFTDimension.NilpotentUnitLift
import SFTDimension.CosetLag

/-! Nilpotent-unit and finite-image proofs for a supplied projection,
section, quotient generators, orientation and encoders. -/

namespace SFTDimension.DirectOrderGlue
open Lean.Grind FilteredRadical
variable {E S : Type} [Ring E] [Ring S]

/-- The projectors are part of the actual endomorphism ring, not of a
chosen abstract split reference model. -/
structure Complement (e f : E) : Prop where
  e2 : e*e=e
  f2 : f*f=f
  ef : e*f=0
  fe : f*e=0
  sum : e+f=1

/-- Exact inverse pair from the e-summand to the f-summand and back. -/
structure Pair (e f : E) where
  u : E
  v : E
  fu : f*u=u
  ue : u*e=u
  ev : e*v=v
  vf : v*f=v
  vu : v*u=e
  uv : u*v=f

namespace Pair
variable {e f : E} (c : Complement e f) (p : Pair e f)
include c

theorem u_square : p.u*p.u = 0 := by
  calc
    _ = (p.u*e)*(f*p.u) := by rw [p.ue,p.fu]
    _ = p.u*(e*f)*p.u := by simp only [Semiring.mul_assoc]
    _ = 0 := by rw [c.ef,Semiring.mul_zero,Semiring.zero_mul]

theorem v_square : p.v*p.v = 0 := by
  calc
    _ = (p.v*f)*(e*p.v) := by rw [p.vf,p.ev]
    _ = p.v*(f*e)*p.v := by simp only [Semiring.mul_assoc]
    _ = 0 := by rw [c.fe,Semiring.mul_zero,Semiring.zero_mul]

theorem ve : p.v*e = 0 := by
  calc
    _ = (p.v*f)*e := by rw [p.vf]
    _ = 0 := by rw [Semiring.mul_assoc,c.fe,Semiring.mul_zero]

theorem fv : f*p.v = 0 := by
  calc
    _ = f*(e*p.v) := by rw [p.ev]
    _ = 0 := by rw [←Semiring.mul_assoc,c.fe,Semiring.zero_mul]

theorem eu : e*p.u = 0 := by
  calc
    _ = e*(f*p.u) := by rw [p.fu]
    _ = 0 := by rw [←Semiring.mul_assoc,c.ef,Semiring.zero_mul]

/-- Encode the pair as a unit in the WHOLE ring, avoiding a corner-ring
subtype and the proof of its algebraic instances. -/
def swap : U E := by
  have eq : (p.u+p.v)*(p.u+p.v)=1 := by
    rw [Semiring.right_distrib,Semiring.left_distrib,Semiring.left_distrib,
      p.u_square c,p.v_square c,p.uv,p.vu]
    rw [AddCommMonoid.zero_add,Semiring.add_zero,Semiring.add_comm,c.sum]
  exact ⟨p.u+p.v,p.u+p.v,eq,eq⟩

@[simp] theorem swap_val : (p.swap c).val=p.u+p.v := rfl
@[simp] theorem swap_back : (p.swap c).back=p.u+p.v := rfl

theorem swap_comm : (p.swap c).val*e=f*(p.swap c).val := by
  rw [swap_val,Semiring.right_distrib,Semiring.left_distrib,
    p.ue,p.ve c,p.fu,p.fv c]

end Pair

namespace Complement
variable {e f : E} (c : Complement e f)

/-- Converse construction from a unit W satisfying W e = f W. The
unit need not remain an involution after lifting. -/
def fromUnit (W : U E) (h : W.val*e=f*W.val) : Pair e f := by
  have hb : e*W.back=W.back*f := by
    calc
      _ = (W.back*W.val)*(e*W.back) := by rw [W.l,Semiring.one_mul]
      _ = W.back*((W.val*e)*W.back) := by simp only [Semiring.mul_assoc]
      _ = W.back*((f*W.val)*W.back) := by rw [h]
      _ = _ := by rw [Semiring.mul_assoc,W.r,Semiring.mul_one]
  refine ⟨W.val*e,e*W.back,?_,?_,?_,?_,?_,?_⟩
  · rw [←Semiring.mul_assoc,←h,Semiring.mul_assoc,c.e2]
  · rw [Semiring.mul_assoc,c.e2]
  · rw [←Semiring.mul_assoc,c.e2]
  · rw [Semiring.mul_assoc,←hb,←Semiring.mul_assoc,c.e2]
  · calc
      (e*W.back)*(W.val*e) = (e*(W.back*W.val))*e := by simp only [Semiring.mul_assoc]
      _ = e := by rw [W.l,Semiring.mul_one,c.e2]
  · calc
      (W.val*e)*(e*W.back) = (W.val*e)*W.back := by
        rw [←Semiring.mul_assoc (W.val*e),Semiring.mul_assoc W.val e e,c.e2]
      _ = f := by rw [h,Semiring.mul_assoc,W.r,Semiring.mul_one]

@[simp] theorem fromUnit_u (W : U E) (h : W.val*e=f*W.val) :
    (c.fromUnit W h).u = W.val*e := rfl
@[simp] theorem fromUnit_v (W : U E) (h : W.val*e=f*W.val) :
    (c.fromUnit W h).v = e*W.back := rfl

end Complement

namespace Project
variable {F : Filtration E} (P : Projection (S:=S) F)

theorem add_read (x y : E) : P.read (x+y)=P.read x+P.read y := by
  have h := P.sub (x+y) y
  rw [show (x+y)-y=x by grind] at h
  grind

def complement {e f : E} (c : Complement e f) : Complement (P.read e) (P.read f) where
  e2 := by rw [←P.mul,c.e2]
  f2 := by rw [←P.mul,c.f2]
  ef := by rw [←P.mul,c.ef,P.zero]
  fe := by rw [←P.mul,c.fe,P.zero]
  sum := by rw [←add_read P,c.sum,P.one]

def pair {e f : E} (p : Pair e f) : Pair (P.read e) (P.read f) where
  u := P.read p.u
  v := P.read p.v
  fu := by rw [←P.mul,p.fu]
  ue := by rw [←P.mul,p.ue]
  ev := by rw [←P.mul,p.ev]
  vf := by rw [←P.mul,p.vf]
  vu := by rw [←P.mul,p.vu]
  uv := by rw [←P.mul,p.uv]

/-- A computable section AS SETS is enough, no ring or module laws. -/
structure SectionData where
  pre : S → E
  correct : ∀ s, P.read (pre s)=s

variable (L : SectionData P)

/-- Lift the pair by applying the existing unit lift to its swap in the
full ring. The preimage is forcibly put into the two off-diagonal
corners before applying the lift. The resulting pair preserves u. -/
def liftPair {e f : E} (c : Complement e f) (p : Pair (P.read e) (P.read f)) : Pair e f := by
  let u := (f*L.pre p.u)*e
  let v := (e*L.pre p.v)*f
  have ru : P.read u=p.u := by dsimp [u]; rw [P.mul,P.mul,L.correct,p.fu,p.ue]
  have rv : P.read v=p.v := by dsimp [v]; rw [P.mul,P.mul,L.correct,p.ev,p.vf]
  let w := u+v
  let s := p.swap (complement P c)
  have rw' : P.read w=s.val := by
    change P.read (u+v)=p.u+p.v
    rw [add_read P,ru,rv]
  have rw'' : P.read w=s.back := by
    change P.read (u+v)=p.u+p.v
    rw [add_read P,ru,rv]
  let W := P.lift s w w rw' rw''
  have hue : u*e=u := by dsimp [u]; rw [Semiring.mul_assoc (f*L.pre p.u),c.e2]
  have hfu : f*u=u := by dsimp [u]; rw [←Semiring.mul_assoc f,←Semiring.mul_assoc f,c.f2]
  have hve : v*e=0 := by dsimp [v]; rw [Semiring.mul_assoc (e*L.pre p.v),c.fe,Semiring.mul_zero]
  have hfv : f*v=0 := by dsimp [v]; rw [←Semiring.mul_assoc f,←Semiring.mul_assoc f,c.fe,
    Semiring.zero_mul,Semiring.zero_mul]
  have comm : W.val*e=f*W.val := by
    change (u+v)*e=f*(u+v)
    rw [Semiring.right_distrib,Semiring.left_distrib,hue,hfu,hve,hfv]
  exact c.fromUnit W comm

theorem liftPair_u {e f : E} (c : Complement e f) (p : Pair (P.read e) (P.read f)) :
    P.read (liftPair P L c p).u = p.u := by
  change P.read (((f * L.pre p.u) * e + (e * L.pre p.v) * f) * e) = p.u
  rw [P.mul,add_read P,P.mul,P.mul,L.correct,p.fu,p.ue,P.mul,P.mul,L.correct,p.ev,p.vf,
    Semiring.right_distrib,p.ue,p.ve (complement P c),Semiring.add_zero]

theorem liftPair_v {e f : E} (c : Complement e f) (p : Pair (P.read e) (P.read f)) :
    P.read (liftPair P L c p).v = p.v := by
  let q := pair P (liftPair P L c p)
  have h : q.u=p.u := liftPair_u P L c p
  change q.v=p.v
  calc
    _ = q.v * P.read f := q.vf.symm
    _ = q.v * (p.u * p.v) := by rw [p.uv]
    _ = _ := by rw [← Semiring.mul_assoc,←h,q.vu,p.ev]

theorem pair_liftPair {e f : E} (c : Complement e f) (p : Pair (P.read e) (P.read f)) :
    pair P (liftPair P L c p) = p := by
  have ext : ∀ a b : Pair (P.read e) (P.read f), a.u = b.u → a.v = b.v → a = b := by
    rintro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩ rfl rfl
    rfl
  exact ext _ _ (liftPair_u P L c p) (liftPair_v P L c p)

include L in
/-- Existence in the semisimple quotient is equivalent to existence of
an actual pair. The constructive lift uses precisely supplied data. -/
theorem pair_iff {e f : E} (c : Complement e f) :
    Nonempty (Pair (P.read e) (P.read f)) ↔ Nonempty (Pair e f) :=
  ⟨fun ⟨p⟩ => ⟨liftPair P L c p⟩,fun ⟨p⟩ => ⟨pair P p⟩⟩

/-- Unlike the earlier existential lift_list, this is executable from
the supplied preimage function and a list of quotient units. -/
def liftUnit (s : U S) : U E :=
  P.lift s (L.pre s.val) (L.pre s.back) (L.correct s.val) (L.correct s.back)

def liftUnits (q : List (U S)) : List (U E) := q.map (liftUnit P L)

theorem lifts_map (q : List (U S)) : (liftUnits P L q).map P.units.apply=q := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    change P.units.apply (liftUnit P L a)::(liftUnits P L q).map P.units.apply=a::q
    rw [liftUnit,P.lift_maps,ih]

theorem lift_projects (q : List (U S)) (generates : ∀ s : U S, Gen q s) :
    F.Projects (liftUnits P L q) := by
  refine F.projects_of_image _ P.units ?_ ?_
  · intro a h
    apply P.discrepancy
    rw [P.one]
    exact congrArg U.val h
  · intro a
    rw [lifts_map]
    exact generates _

end Project

open Signed Signed.Effective Signed.DenseImage FilteredDecision
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- This producer needs the (oriented) unit parameterization and the
actual delayed encoders, NOT a prior positive realization theorem.
Crucially its data fields do not select witnesses from Prop. -/
structure SeedInput (F : Filtration E) (P : Projection (S:=S) F) where
  pre : Project.SectionData P
  q : List (U S)
  generates : ∀ s : U S, Gen q s
  p : Param (U E) A
  t : Data A B
  encode : (a : U E) → Data A A
  correct : ∀ a, (encode a).iso.act = (p.f a).act

namespace SeedInput
variable {F : Filtration E} {P : Projection (S:=S) F}
  (s : SeedInput (A:=A) (B:=B) F P)

def letters : List (U E) :=
  FilteredOrbit.alphabet (Project.liftUnits P s.pre s.q ++ F.radical)

def generators : List (Data A A) := s.letters.map s.encode

def packet : Packet A B := some (s.t,s.generators)

theorem verifies : Verified A B s.packet := by
  refine .seed F (Project.liftUnits P s.pre s.q)
    (Project.lift_projects P s.pre s.q s.generates) s.p s.t s.generators ?_
  intro g h
  exact ⟨s.encode g,List.mem_map.mpr ⟨g,h,rfl⟩,s.correct g⟩

theorem coverage : CosetLag.Coverage s.packet := CosetLag.coverage s.verifies
/-- For signed compatibility, using the quotient generators and their
inverses suffices. The input action on the dimension group can be
specified up to orientation. No radical letters enter this list. -/
def shortGenerators : List (Data A A) :=
  (FilteredOrbit.alphabet (Project.liftUnits P s.pre s.q)).map s.encode

variable (R : RadicalSGReduction.Action E A)
  (orientation : ∀ a : U E, R.act a.val = (s.p.f a).act ∨
    R.act a.val = fun x => -(s.p.f a).act x)

include orientation in
theorem shortCoverage : CosetLag.Covers s.t s.shortGenerators := by
  refine RadicalSGReduction.covers_of_projected_generators s.p P.units
    (Project.liftUnits P s.pre s.q) ?_ ?_ s.t _ ?_
  · intro x
    rw [Project.lifts_map]
    exact s.generates _
  · intro a ha
    have ker : (F.N 0).mem (a.val-1) := by
      apply P.discrepancy
      rw [P.one]
      exact congrArg U.val ha
    have nil := F.nil (Ideal.neg ker)
    rw [AddCommGroup.neg_neg] at nil
    exact RadicalSGReduction.unipotent_of_oriented_nil R _ _ (orientation a) _ nil
  · intro g h
    exact ⟨s.encode g,List.mem_map.mpr ⟨g,h,rfl⟩,s.correct g⟩

include orientation in
theorem shortSelect (x : Primitive A) (y : Primitive B) :
    (CosetLag.select s.t s.shortGenerators).isSome = true ↔ ∃ U : Iso A B, Compatible U :=
  CosetLag.select_iff s.t s.shortGenerators x y (s.shortCoverage R orientation)

#print axioms shortSelect

end SeedInput

#print axioms Project.liftPair
#print axioms Project.pair_liftPair
#print axioms Project.lift_projects
#print axioms SeedInput.coverage
end SFTDimension.DirectOrderGlue
