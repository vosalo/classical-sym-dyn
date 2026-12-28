import SFTDimension.OrderGraph

/-! 2026-12-26.
Exact marked graph operations in an ambient matrix ring, in COMPOSITION
order, hence the encoding of Signed.ZMat is antimultiplicative. A fibre
at a possibly singular enumerated node is a two-sided localized map
from the source. It only computes the clock inverse at a reached node
by conjugating the supplied source inverse. This is separate from the
production of the concrete rational matrix ring and localized corner
unit readout (still needed). -/
namespace SFTDimension.OrderGraph.FibreOperations
open Lean.Grind Semiring Signed FilteredRadical LayerSymbol
variable {n r : Nat} {R : Type} [Ring R]

structure Encoding (R : Type) [Ring R] (n : Nat) where
  of : ZMat n n→R
  one : of (integral (Mat.id _))=1
  comp : ∀ A B, of (A.mul B)=of B*of A
  power : ∀ A k, of (A.iter k)=of A^k
  /-- Matrix rings over Q have this property. It is not assumed of an
  arbitrary ring in the arithmetic packet. The rational elimination
  proof is a separate producer obligation. -/
  finite : ∀ a b : R, b*a=1→a*b=1

variable (E : Encoding R n)

namespace Encoding

def IntEntry (x : R) : Prop := ∃ A : ZMat n n, E.of A=x

theorem intEntry_one : E.IntEntry (1:R) := ⟨_,E.one⟩

theorem intEntry_mul {a b : R} (ha : E.IntEntry a) (hb : E.IntEntry b) : E.IntEntry (a*b) := by
  obtain ⟨A,rfl⟩ := ha
  obtain ⟨B,rfl⟩ := hb
  exact ⟨B.mul A,E.comp B A⟩

def time (p : Node n r) := E.of p.1
def mark (p : Node n r) (i : Fin r) := E.of (p.2 i)
def Clear (p : Node n r) (x : R) := ∃ k : Nat, E.IntEntry ((E.time p)^k*x)

theorem clear_one (p : Node n r) : E.Clear p 1 :=
  ⟨0,by rw [pow_zero,mul_one]; exact E.intEntry_one⟩

theorem inter_pow {a b f : R} (h : f*a=b*f) (k : Nat) : f*a^k=b^k*f := by
  induction k with
  | zero => rw [pow_zero,pow_zero,mul_one,one_mul]
  | succ k ih => rw [pow_succ,pow_succ,←mul_assoc,ih,mul_assoc,h,←mul_assoc]

theorem rev_inter {a b : R} (u : U R) (h : u.val*a=b*u.val) : u.back*b=a*u.back := by
  calc
    _ = (u.back*b)*(u.val*u.back) := by rw [u.r,mul_one]
    _ = u.back*((b*u.val)*u.back) := by simp only [mul_assoc]
    _ = u.back*((u.val*a)*u.back) := by rw [h]
    _ = ((u.back*u.val)*a)*u.back := by simp only [mul_assoc]
    _ = _ := by rw [u.l,one_mul]

theorem inter_clear {p q : Node n r} {f g : R} (hf : E.Clear p f)
    (hg : E.Clear q g) (move : g*E.time p=E.time q*g) : E.Clear q (g*f) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨l+k,?_⟩
  have t := E.intEntry_mul hl hk
  have eq : ((E.time q)^l*g)*((E.time p)^k*f) = (E.time q)^(l+k)*(g*f) := by
    calc
      _ = ((E.time q)^l*(g*(E.time p)^k))*f := by simp only [mul_assoc]
      _ = ((E.time q)^l*((E.time q)^k*g))*f := by rw [inter_pow move k]
      _ = ((E.time q)^l*(E.time q)^k)*(g*f) := by simp only [mul_assoc]
      _ = _ := by rw [pow_add]
  rwa [eq] at t

end Encoding
export Encoding (IntEntry intEntry_one intEntry_mul time mark Clear clear_one inter_pow rev_inter inter_clear)

/-- The arrow is a literal localized module map, not a delayed matrix
representative. Proof-only witnesses for the two common numerator powers
are erased in executable code. -/
structure Arrow (p q : Node n r) where
  unit : U R
  time : unit.val*E.time p=E.time q*unit.val
  mark : ∀ i, unit.val*E.mark p i=E.mark q i*unit.val
  forward : E.Clear q unit.val
  backward : E.Clear p unit.back

namespace Arrow
variable {E} {p q s t : Node n r}

theorem ext {v w : Arrow E p q} (h : v.unit.val=w.unit.val) : v=w := by
  have j := U.ext h
  cases v; cases w; cases j; rfl

def id (p : Node n r) : Arrow E p p where
  unit := 1
  time := by rw [U.one_val,one_mul,mul_one]
  mark := by intro i; rw [U.one_val,one_mul,mul_one]
  forward := E.clear_one p
  backward := E.clear_one p

def flip (v : Arrow E p q) : Arrow E q p where
  unit := v.unit⁻¹
  time := rev_inter v.unit v.time
  mark := fun i=>rev_inter v.unit (v.mark i)
  forward := v.backward
  backward := v.forward

/-- Written in arrival order, v then w, so w.unit*v.unit. -/
def comp (v : Arrow E p q) (w : Arrow E q s) : Arrow E p s where
  unit := w.unit*v.unit
  time := by
    change (w.unit.val*v.unit.val)*E.time p=E.time s*(w.unit.val*v.unit.val)
    rw [mul_assoc,v.time,←mul_assoc,w.time,mul_assoc]
  mark := by
    intro i
    change (w.unit.val*v.unit.val)*E.mark p i=E.mark s i*(w.unit.val*v.unit.val)
    rw [mul_assoc,v.mark,←mul_assoc,w.mark,mul_assoc]
  forward := E.inter_clear v.forward w.forward w.time
  backward := E.inter_clear w.backward v.backward (rev_inter v.unit v.time)

theorem id_comp (v : Arrow E p q) : (id p).comp v=v := ext (mul_one _)
theorem comp_id (v : Arrow E p q) : v.comp (id q)=v := ext (one_mul _)
theorem assoc (u : Arrow E p q) (v : Arrow E q s) (w : Arrow E s t) :
    (u.comp v).comp w=u.comp (v.comp w) := ext (mul_assoc ..).symm

theorem flip_comp (v : Arrow E p q) : v.flip.comp v=id q := ext v.unit.r

theorem comp_flip (v : Arrow E p q) : v.comp v.flip=id p := ext v.unit.l

/-- Centrality of the source time propagates without examining q. -/
theorem central (v : Arrow E p q) (h : ∀ i, E.time p*E.mark p i=E.mark p i*E.time p) :
    ∀ i, E.time q*E.mark q i=E.mark q i*E.time q := by
  intro i
  have lift (z : R) : z=(z*v.unit.val)*v.unit.back := by rw [mul_assoc,v.unit.r,mul_one]
  calc
    _ = ((E.time q*E.mark q i)*v.unit.val)*v.unit.back := lift _
    _ = (E.time q*(v.unit.val*E.mark p i))*v.unit.back := by rw [mul_assoc (E.time q) _ v.unit.val,←v.mark]
    _ = ((E.time q*v.unit.val)*E.mark p i)*v.unit.back := by simp only [mul_assoc]
    _ = ((v.unit.val*E.time p)*E.mark p i)*v.unit.back := by rw [v.time]
    _ = (v.unit.val*(E.time p*E.mark p i))*v.unit.back := by simp only [mul_assoc]
    _ = (v.unit.val*(E.mark p i*E.time p))*v.unit.back := by rw [h i]
    _ = ((v.unit.val*E.mark p i)*E.time p)*v.unit.back := by simp only [mul_assoc]
    _ = ((E.mark q i*v.unit.val)*E.time p)*v.unit.back := by rw [v.mark]
    _ = (E.mark q i*(v.unit.val*E.time p))*v.unit.back := by simp only [mul_assoc]
    _ = (E.mark q i*(E.time q*v.unit.val))*v.unit.back := by rw [v.time]
    _ = (E.mark q i*E.time q)*(v.unit.val*v.unit.back) := by simp only [mul_assoc]
    _ = _ := by rw [v.unit.r,mul_one]

def clockUnit (v : Arrow E p q) (u : U R) : U R := (v.unit*u)*v.unit⁻¹

theorem clock_value (v : Arrow E p q) (u : U R) (e : u.val=E.time p) :
    (v.clockUnit u).val=E.time q := by
  change (v.unit.val*u.val)*v.unit.back=E.time q
  rw [e,v.time,mul_assoc,v.unit.r,mul_one]

end Arrow

private theorem comm_inv {a x : R} (u : U R) (e : u.val=a) (h : a*x=x*a) :
    u.back*x=x*u.back := by
  apply rev_inter u
  rwa [e]

namespace Encoding
/-- Delayed integral transport equations read in the ambient ring. -/
structure IntegralArrow {q s : Node n r} (u : Transport q.1 s.1) : Prop where
  fs : E.of u.R*E.time q=E.time s*E.of u.R
  bs : E.of u.S*E.time s=E.time q*E.of u.S
  sr : E.of u.S*E.of u.R=(E.time q)^(u.k+u.l)
  rs : E.of u.R*E.of u.S=(E.time s)^(u.k+u.l)
  fm : ∀ i, E.of u.R*E.mark q i=E.mark s i*E.of u.R
  bm : ∀ i, E.of u.S*E.mark s i=E.mark q i*E.of u.S

theorem integralArrow {q s : Node n r} (u : Transport q.1 s.1)
    (m : marks (q:=q) (s:=s) u) : E.IntegralArrow (q:=q) (s:=s) u := by
  constructor
  · unfold time
    rw [←E.comp,←E.comp]
    apply congrArg E.of; apply ZMat.ext; funext x; exact u.se.forward x
  · unfold time
    rw [←E.comp,←E.comp]
    apply congrArg E.of; apply ZMat.ext; funext x; exact u.se.backward x
  · unfold time
    rw [←E.comp,←E.power]
    apply congrArg E.of; apply ZMat.ext; funext x; exact u.se.rs x
  · unfold time
    rw [←E.comp,←E.power]
    apply congrArg E.of; apply ZMat.ext; funext x; exact u.se.sr x
  · intro i; unfold mark; rw [←E.comp,←E.comp,(m i).1]
  · intro i; unfold mark; rw [←E.comp,←E.comp,(m i).2]

/-- The actual delayed arrow uses source inverse powers only. The
reverse is obtained from the given return matrix and the other delay.
There is no arbitrary choice of inverse at the target. -/
def fromTransport {q s : Node n r} (u : Transport q.1 s.1) (m : marks (q:=q) (s:=s) u)
    (c : U R) (hc : c.val=E.time q)
    (central : ∀ i, E.time q*E.mark q i=E.mark q i*E.time q) : Arrow E q s := by
  have t := E.integralArrow u m
  let F := E.of u.R*c.back^u.k
  let G := c.back^u.l*E.of u.S
  have e : G*F=1 := by
    unfold F G
    calc
      _ = c.back^u.l*((E.of u.S*E.of u.R)*c.back^u.k) := by simp only [mul_assoc]
      _ = c.back^u.l*(c.val^(u.l+u.k)*c.back^u.k) := by rw [t.sr,←hc,Nat.add_comm u.k u.l]
      _ = (c.back^u.l*c.val^u.l)*(c.val^u.k*c.back^u.k) := by rw [pow_add]; simp only [mul_assoc]
      _ = 1 := by rw [FilteredRadical.pow_cancel c.l,FilteredRadical.pow_cancel c.r,mul_one]
  let U : U R := ⟨F,G,e,E.finite F G e⟩
  have tf : F*E.time q=E.time s*F := by
    have h : E.time q*c.back=c.back*E.time q :=
      (comm_inv c hc (show E.time q*E.time q=E.time q*E.time q from rfl)).symm
    unfold F
    rw [mul_assoc,←inter_pow h u.k,←mul_assoc,t.fs,mul_assoc]
  have mf : ∀ i, F*E.mark q i=E.mark s i*F := by
    intro i
    have h : E.mark q i*c.back=c.back*E.mark q i := (comm_inv c hc (central i)).symm
    unfold F
    rw [mul_assoc,←inter_pow h u.k,←mul_assoc,t.fm,mul_assoc]
  refine ⟨U,tf,mf,⟨u.k,u.R,?_⟩,⟨u.l,u.S,?_⟩⟩
  · change E.of u.R=(E.time s)^u.k*(E.of u.R*c.back^u.k)
    rw [←mul_assoc,←inter_pow t.fs,←hc,mul_assoc,FilteredRadical.pow_cancel c.r,mul_one]
  · change E.of u.S=(E.time q)^u.l*(c.back^u.l*E.of u.S)
    rw [←hc,←mul_assoc,FilteredRadical.pow_cancel c.r,one_mul]

/-- Literal delayed numerators, independently of the existential
clearance fields. These are used to recognize an exact chart map. -/
theorem fromTransport_num {q s : Node n r} (u : Transport q.1 s.1)
    (m : marks (q:=q) (s:=s) u) (c : U R) (hc : c.val=E.time q)
    (central : ∀ i, E.time q*E.mark q i=E.mark q i*E.time q) :
    (E.time s)^u.k*(E.fromTransport u m c hc central).unit.val=E.of u.R := by
  change (E.time s)^u.k*(E.of u.R*c.back^u.k)=E.of u.R
  have t := E.integralArrow u m
  rw [←mul_assoc,←inter_pow t.fs,←hc,mul_assoc,FilteredRadical.pow_cancel c.r,mul_one]

theorem fromTransport_back_num {q s : Node n r} (u : Transport q.1 s.1)
    (m : marks (q:=q) (s:=s) u) (c : U R) (hc : c.val=E.time q)
    (central : ∀ i, E.time q*E.mark q i=E.mark q i*E.time q) :
    (E.time q)^u.l*(E.fromTransport u m c hc central).unit.back=E.of u.S := by
  change (E.time q)^u.l*(c.back^u.l*E.of u.S)=E.of u.S
  rw [←hc,←mul_assoc,FilteredRadical.pow_cancel c.r,one_mul]

end Encoding
export Encoding (IntegralArrow integralArrow fromTransport fromTransport_num fromTransport_back_num)
namespace Source
variable {E} {p : Node n r}

/-- Representation of the ACTUAL localized source endomorphism units.
For a right ideal over the localized quotient this is evaluation at its
idempotent and left multiplication. It must not be a representation
of arbitrary rational source units. -/
structure UnitModel (E : Encoding R n) (p : Node n r) (C : Type) [Ring C] where
  read : U C → Arrow E p p
  decode : Arrow E p p→U C
  undo : ∀ g, decode (read g)=g
  readBack : ∀ a, read (decode a)=a
  one : read 1=Arrow.id p
  mul : ∀ a b, read (a*b)=(read b).comp (read a)

variable {C : Type} [Ring C] (M : UnitModel E p C)

namespace UnitModel
def action {q : Node n r} (v : Arrow E p q) (g : U C) : Arrow E p q := (M.read g).comp v

def difference {q : Node n r} (v w : Arrow E p q) : U C := M.decode (w.comp v.flip)

theorem action_one {q : Node n r} (v : Arrow E p q) : M.action v 1=v := by
  unfold action; rw [M.one,Arrow.id_comp]

theorem action_mul {q : Node n r} (v : Arrow E p q) (a b : U C) :
    M.action (M.action v a) b=M.action v (a*b) := by
  unfold action; rw [M.mul,Arrow.assoc]

theorem action_exact {q : Node n r} (v w : Arrow E p q) (g : U C) :
    M.action v g=w ↔ M.difference v w=g := by
  constructor
  · intro h; unfold action at h
    unfold difference
    rw [←h,Arrow.assoc,Arrow.comp_flip,Arrow.comp_id,M.undo]
  · intro h
    unfold action
    rw [←h,difference,M.readBack,Arrow.assoc,Arrow.flip_comp,Arrow.comp_id]

end UnitModel
export UnitModel (action difference action_one action_mul action_exact)
variable (c : U R) (hc : c.val=E.time p)
    (central : ∀ i, E.time p*E.mark p i=E.mark p i*E.time p)

def extend {q s : Node n r} (u : Transport q.1 s.1) (m : marks (q:=q) (s:=s) u)
    (v : Arrow E p q) : Arrow E p s :=
  v.comp (E.fromTransport u m (v.clockUnit c) (v.clock_value c hc) (v.central central))

include hc in
/-- A reached node's conjugated clock inverse is independent of which
arrival path supplied it; both are literally inverses of the same matrix. -/
theorem clocks_equal {q : Node n r} (v w : Arrow E p q) : v.clockUnit c=w.clockUnit c :=
  U.ext ((v.clock_value c hc).trans (w.clock_value c hc).symm)

/-- Compare the computed extension with a prescribed target chart
by checking its one delayed numerator equation. Since the prescribed
chart conjugates the source clock, the destination time power is
cancellable. Thus the comparison is equality of actual maps. -/
theorem extend_numerator {q s : Node n r} (u : Transport q.1 s.1)
    (m : marks (q:=q) (s:=s) u) (v : Arrow E p q) :
    (E.time s)^u.k*(extend c hc central u m v).unit.val=E.of u.R*v.unit.val := by
  change (E.time s)^u.k*((E.fromTransport u m (v.clockUnit c) (v.clock_value c hc)
    (v.central central)).unit.val*v.unit.val)=_
  rw [←mul_assoc,fromTransport_num]

theorem extend_exact {q s : Node n r} (u : Transport q.1 s.1)
    (m : marks (q:=q) (s:=s) u) (v : Arrow E p q) (w : Arrow E p s)
    (matchesNum : (E.time s)^u.k*w.unit.val=E.of u.R*v.unit.val) :
    extend c hc central u m v=w := by
  apply Arrow.ext
  have eq := (extend_numerator c hc central u m v).trans matchesNum.symm
  let d := w.clockUnit c
  have ev : d.val=E.time s := w.clock_value c hc
  have eq' := congrArg (fun x=>d.back^u.k*x) eq
  dsimp only at eq'
  simp only [←ev,←mul_assoc,FilteredRadical.pow_cancel d.l,one_mul] at eq'
  exact eq'

/-- The flipped graph transport recovers the *same* arrival chart,
including the reversed clock offset. -/
theorem extend_flip {q s : Node n r} (u : Transport q.1 s.1)
    (m : marks (q:=q) (s:=s) u) (v : Arrow E p q) :
    extend c hc central u.flip (flip_marked u m) (extend c hc central u m v)=v := by
  let K := E.fromTransport u m (v.clockUnit c) (v.clock_value c hc) (v.central central)
  apply extend_exact c hc central u.flip (flip_marked u m)
  have t := E.fromTransport_back_num u m (v.clockUnit c) (v.clock_value c hc) (v.central central)
  change (E.time q)^u.l*v.unit.val=E.of u.S*(K.unit.val*v.unit.val)
  rw [←t,mul_assoc,←mul_assoc K.unit.back,K.unit.l,one_mul]

def fibres : Fibres C p where
  T := Arrow E p
  start := Arrow.id p
  act := M.action
  one := M.action_one
  mul := M.action_mul
  diff := M.difference
  exact := M.action_exact
  extend := extend c hc central
  equiv := by
    intro q s u m v g
    unfold extend action
    have e := clocks_equal c hc ((M.read g).comp v) v
    have eq : E.fromTransport u m (((M.read g).comp v).clockUnit c)
          (((M.read g).comp v).clock_value c hc) (((M.read g).comp v).central central) =
        E.fromTransport u m (v.clockUnit c) (v.clock_value c hc) (v.central central) := by
      congr
    rw [eq,Arrow.assoc]

end Source

#print axioms Arrow.comp
#print axioms fromTransport
#print axioms Source.extend_exact
#print axioms Source.extend_flip
#print axioms Source.fibres
end SFTDimension.OrderGraph.FibreOperations
