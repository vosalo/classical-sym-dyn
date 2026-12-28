import SFTDimension.CoordinateClearance

/-! 26 December 2026.
Actual localized corners are recovered by evaluation at the idempotent.
A chart's fields are just rational basis maps and ordinary membership;
they do not require a localized isomorphism or unit generator. The
same finite rational combinations of order marks are used on both
charts. -/
namespace SFTDimension.OrderGraph.CornerCoordinateEvaluation
open Lean.Grind Semiring Signed FilteredRadical CornerLift
open FibreOperations RationalCoordinate LocalizedCornerReadout CoordinateClearance
open Normalization (plus scale)
attribute [local instance] Semiring.natCast Ring.intCast

variable {B : Type} [Ring B] {n r : Nat}
local notation "E" => End.encoding n

structure Scalars (B : Type) [Ring B] where
  re : Rat→B
  central : ∀ a b, re a*b=b*re a

def rsum (S : Scalars B) (b : Fin r→B) : List (Rat×Fin r)→ B
  | [] => 0
  | (a,i)::l => S.re a*b i + rsum S b l

def Localized (O : ClosedSpec B) (c : U B) (x : B) :=
  ∃ k : Nat, O.mem (c.val^k*x)

theorem loc_mul (O : ClosedSpec B) (c : U B) (central : ∀ b : B,c.val*b=b*c.val)
    {x y : B} (hx : Localized O c x) (hy : Localized O c y) : Localized O c (x*y) := by
  obtain ⟨k,hk⟩:=hx
  obtain ⟨l,hl⟩:=hy
  refine ⟨k+l,?_⟩
  have t:=O.mul hk hl
  have e : (c.val^k*x)*(c.val^l*y)=c.val^(k+l)*(x*y) := by
    calc
      _ = c.val^k*((x*c.val^l)*y) := by simp only [mul_assoc]
      _ = c.val^k*((c.val^l*x)*y) := by rw [inter_pow (central x).symm l]
      _ = (c.val^k*c.val^l)*(x*y) := by simp only [mul_assoc]
      _ = _ := by rw [pow_add]
  rwa [e] at t

/-- Left projection extends the rational coordinates to all B; it is
not required that the extension be injective outside the right ideal. -/
structure Chart (S : Scalars B) (O : ClosedSpec B) (c : U B)
    (b : Fin r→B) (e : B) (p : Node n r) where
  read : VecQ n → B
  coords : B → VecQ n
  read_add : ∀ x y, read (plus x y)=read x+read y
  coords_add : ∀ x y, coords (x+y)=plus (coords x) (coords y)
  read_scale : ∀ a x, read (scale a x)=S.re a*read x
  coords_scale : ∀ a x, coords (S.re a*x)=scale a (coords x)
  support : ∀ x,e*read x=read x
  left : ∀ x, coords (read x)=x
  right : ∀ {y}, e*y=y→read (coords y)=y
  idem : e*e=e
  eOrd : O.mem e
  ordinary : ∀ x, Ordinary x ↔ O.mem (read x)
  time_read : ∀ x, read (((E).time p) x)=read x*c.val
  mark_read : ∀ i x, read (((E).mark p i) x)=read x*b i

variable {S : Scalars B} {O : ClosedSpec B} {c : U B} {b : Fin r→B}
variable {e f g : B} {p q s : Node n r}

namespace Chart
variable (X : Chart S O c b e p) (Y : Chart S O c b f q)

theorem inj : Function.Injective X.read :=
  fun x y h=>(X.left x).symm.trans ((congrArg X.coords h).trans (X.left y))

theorem timePow (k : Nat) (x : VecQ n) :
    X.read ((((E).time p)^k) x)=X.read x*c.val^k := by
  induction k generalizing x with
  | zero => rw [pow_zero,pow_zero,one_eval,mul_one]
  | succ k ih =>
    rw [pow_succ,pow_succ]
    change X.read ((((E).time p)^k) (((E).time p) x))=_
    rw [ih,X.time_read,mul_assoc]
    have t : c.val*c.val^k=c.val^k*c.val := by
      exact inter_pow (rfl : c.val*c.val=c.val*c.val) k
    rw [t]

theorem local_iff (central : ∀ b : B,c.val*b=b*c.val) (x : VecQ n) :
    CoordinateClearance.Local p x ↔ Localized O c (X.read x) := by
  have eq (k : Nat) : Ordinary ((((E).time p)^k) x) ↔ O.mem (c.val^k*X.read x) := by
    rw [X.ordinary,X.timePow,inter_pow (central (X.read x)).symm]
  exact ⟨fun ⟨k,h⟩=>⟨k,(eq k).1 h⟩,fun ⟨k,h⟩=>⟨k,(eq k).2 h⟩⟩

/-- Rational right multiplication, not assuming all B lies in O. -/
def rightMap (a : B) : End n where
  run x := X.coords (X.read x*a)
  lin := ⟨by intro x y; rw [X.read_add,right_distrib,X.coords_add],
    by intro k x; rw [X.read_scale,mul_assoc,X.coords_scale]⟩

theorem rightEval (a : B) (x : VecQ n) :
    X.read (X.rightMap a x)=X.read x*a :=
  X.right (by rw [←mul_assoc,X.support])

theorem markMap (i : Fin r) : X.rightMap (b i)=(E).mark p i := by
  apply End.ext; funext x; apply X.inj
  rw [X.rightEval,X.mark_read]

theorem rightZero : X.rightMap 0=0 := by
  apply End.ext; funext x; apply X.inj
  rw [X.rightEval,mul_zero]
  have z : X.read Normalization.zero=0 := by
    have t:=X.read_add Normalization.zero Normalization.zero
    have e : plus (Normalization.zero : VecQ n) Normalization.zero=Normalization.zero := by
      funext i; simp [plus,Normalization.zero]; grind
    rw [e] at t; grind
  change 0=X.read (End.scalar 0 x)
  rw [End.scalar_zero,z]

theorem rightAdd (a d : B) : X.rightMap (a+d)=X.rightMap a+X.rightMap d := by
  apply End.ext; funext x; apply X.inj
  rw [X.rightEval,left_distrib]
  change X.read x*a+X.read x*d=X.read (plus (X.rightMap a x) (X.rightMap d x))
  rw [X.read_add,X.rightEval,X.rightEval]

theorem rightScale (k : Rat) (a : B) : X.rightMap (S.re k*a)=End.scalar k*X.rightMap a := by
  apply End.ext; funext x; apply X.inj
  rw [X.rightEval,←mul_assoc,←S.central k (X.read x),mul_assoc]
  change S.re k*(X.read x*a)=X.read (scale k (X.rightMap a x))
  rw [X.read_scale,X.rightEval]

/-- Rational left multiplication between the two charts is executable
even before proving localization or invertibility. -/
def leftMap (a : B) : End n where
  run x := Y.coords (a*X.read x)
  lin := ⟨by intro x y; rw [X.read_add,left_distrib,Y.coords_add],
    by intro k x; rw [X.read_scale,←mul_assoc,←S.central k a,mul_assoc,Y.coords_scale]⟩

theorem leftEval {a : B} (h : f*a=a) (x : VecQ n) :
    Y.read (X.leftMap Y a x)=a*X.read x :=
  Y.right (by rw [←mul_assoc,h])

theorem leftInter {a : B} (h : f*a=a) (z : B) :
    X.leftMap Y a*X.rightMap z=Y.rightMap z*X.leftMap Y a := by
  apply End.ext; funext x; apply Y.inj
  change Y.read (X.leftMap Y a (X.rightMap z x))=
    Y.read (Y.rightMap z (X.leftMap Y a x))
  rw [X.leftEval Y h,X.rightEval,Y.rightEval,X.leftEval Y h,mul_assoc]

theorem timeMap : X.rightMap c.val=(E).time p := by
  apply End.ext; funext x; apply X.inj
  rw [X.rightEval,X.time_read]

end Chart

def comb (p : Node n r) : List (Rat×Fin r)→End n
  | [] => 0
  | (a,i)::l => End.scalar a * (E).mark p i + comb p l

theorem read_comb (X : Chart S O c b e p) (l : List (Rat×Fin r)) :
    X.rightMap (rsum S b l)=comb p l := by
  induction l with
  | nil => exact X.rightZero
  | cons x l ih =>
    rcases x with ⟨a,i⟩
    rw [rsum,comb,X.rightAdd,X.rightScale,X.markMap,ih]

theorem scalar_comm (F : End n) (a : Rat) : F*End.scalar a=End.scalar a*F :=
  End.ext (funext fun x=>F.lin.mul a x)

theorem inter_comb (F : End n) (h : ∀ i,F*(E).mark p i=(E).mark q i*F)
    (l : List (Rat×Fin r)) : F*comb p l=comb q l*F := by
  induction l with
  | nil => rw [comb,comb,mul_zero,zero_mul]
  | cons x l ih =>
    rcases x with ⟨a,i⟩
    rw [comb,comb,left_distrib,right_distrib,ih,←mul_assoc,scalar_comm F a,
      mul_assoc,h,←mul_assoc]

/-- Spanning is of the order in B, not the two action rings
independently. The SAME rational coefficients must be read by both. -/
theorem inter_right (X : Chart S O c b e p) (Y : Chart S O c b f q)
    (span : ∀ z : B,∃ l, z=rsum S b l) (F : End n)
    (h : ∀ i,F*(E).mark p i=(E).mark q i*F) (z : B) :
    F*X.rightMap z=Y.rightMap z*F := by
  obtain ⟨l,rfl⟩:=span z
  rw [read_comb X,read_comb Y,inter_comb F h]

variable (X : Chart S O c b e p) (Y : Chart S O c b f q)
    (span : ∀ z : B,∃ l, z=rsum S b l)

def evalAt (F : End n) : B := Y.read (F (X.coords e))

include span in
theorem eval_formula (F : End n) (h : ∀ i,F*(E).mark p i=(E).mark q i*F)
    (x : VecQ n) : Y.read (F x)=evalAt X Y F*X.read x := by
  have a : X.rightMap (X.read x) (X.coords e)=x := by
    apply X.inj
    rw [X.rightEval,X.right X.idem,X.support]
  have t := congrFun (congrArg End.run (inter_right X Y span F h (X.read x))) (X.coords e)
  change F (X.rightMap (X.read x) (X.coords e))=
    Y.rightMap (X.read x) (F (X.coords e)) at t
  rw [a] at t
  exact (congrArg Y.read t).trans (Y.rightEval _ _)

include span in
theorem eval_support (F : End n) (h : ∀ i,F*(E).mark p i=(E).mark q i*F) :
    Corner e f (evalAt X Y F) :=
  ⟨Y.support _,by
     have t:=eval_formula X Y span F h (X.coords e)
     rw [X.right X.idem] at t
     exact t.symm⟩

/-- The actual localized inverse pair recovered from an arrow.
The two clearance conditions ensure membership in Ebar, not just B. -/
structure LocalPair (O : ClosedSpec B) (c : U B) (e f : B) where
  pair : Pair e f
  xloc : Localized O c pair.x
  yloc : Localized O c pair.y

variable (central : ∀ b : B,c.val*b=b*c.val)

def decode (a : Arrow E p q) : LocalPair O c e f := by
  let F:=a.unit.val
  let G:=a.unit.back
  have mG : ∀ i,G*(E).mark q i=(E).mark p i*G := fun i=>rev_inter a.unit (a.mark i)
  have ex (x : VecQ n) : Y.read (F x)=evalAt X Y F*X.read x :=
    eval_formula X Y span F a.mark x
  have ey (y : VecQ n) : X.read (G y)=evalAt Y X G*Y.read y :=
    eval_formula Y X span G mG y
  have enX : CoordinateClearance.Local p (X.coords e) := by
    apply (X.local_iff central _).2
    rw [X.right X.idem]; exact ⟨0,by rw [pow_zero,one_mul]; exact X.eOrd⟩
  have enY : CoordinateClearance.Local q (Y.coords f) := by
    apply (Y.local_iff central _).2
    rw [Y.right Y.idem]; exact ⟨0,by rw [pow_zero,one_mul]; exact Y.eOrd⟩
  have gx : ∀ x : VecQ n,G (F x)=x := by
    intro x; have t:=congrFun (congrArg End.run a.unit.l) x
    change G (F x)=(1:End n) x at t
    rwa [one_eval] at t
  have fg : ∀ y : VecQ n,F (G y)=y := by
    intro y; have t:=congrFun (congrArg End.run a.unit.r) y
    change F (G y)=(1:End n) y at t
    rwa [one_eval] at t
  refine ⟨⟨evalAt X Y F,evalAt Y X G,eval_support X Y span F a.mark,
      eval_support Y X span G mG,?_,?_⟩,?_,?_⟩
  · have t:=ey (F (X.coords e))
    rw [gx,X.right X.idem] at t
    exact t.symm
  · have t:=ex (G (Y.coords f))
    rw [fg,Y.right Y.idem] at t
    exact t.symm
  · exact (Y.local_iff central _).1 ((clear_iff_maps F a.time).1 a.forward _ enX)
  · exact (X.local_iff central _).1 ((clear_iff_maps G (rev_inter a.unit a.time)).1 a.backward _ enY)

def encode (a : LocalPair O c e f) : Arrow E p q := by
  let x:=a.pair.x
  let y:=a.pair.y
  let F:=X.leftMap Y x
  let G:=Y.leftMap X y
  have ex (v : VecQ n) : Y.read (F v)=x*X.read v := X.leftEval Y a.pair.sx.l v
  have ey (v : VecQ n) : X.read (G v)=y*Y.read v := Y.leftEval X a.pair.sy.l v
  have eGF : G*F=1 := by
    apply End.ext; funext v; apply X.inj
    change X.read (G (F v))=X.read ((1:End n) v)
    rw [ey,ex,←mul_assoc,a.pair.yx,X.support,one_eval]
  have eFG : F*G=1 := by
    apply End.ext; funext v; apply Y.inj
    change Y.read (F (G v))=Y.read ((1:End n) v)
    rw [ex,ey,←mul_assoc,a.pair.xy,Y.support,one_eval]
  have tf : F*(E).time p=(E).time q*F := by
    rw [←X.timeMap,←Y.timeMap]
    exact X.leftInter Y a.pair.sx.l c.val
  have mf : ∀ i,F*(E).mark p i=(E).mark q i*F := by
    intro i; rw [←X.markMap,←Y.markMap]
    exact X.leftInter Y a.pair.sx.l (b i)
  refine ⟨⟨F,G,eGF,eFG⟩,tf,mf,?_,?_⟩
  · apply (clear_iff_maps F tf).2
    intro v hv
    apply (Y.local_iff central _).2
    rw [ex]
    exact loc_mul O c central a.xloc ((X.local_iff central _).1 hv)
  · apply (clear_iff_maps G (rev_inter ⟨F,G,eGF,eFG⟩ tf)).2
    intro v hv
    apply (X.local_iff central _).2
    rw [ey]
    exact loc_mul O c central a.yloc ((Y.local_iff central _).1 hv)

theorem roundArrow (a : Arrow E p q) :
    encode X Y central (decode X Y span central a)=a := by
  apply Arrow.ext; apply End.ext; funext x; apply Y.inj
  change Y.read (X.leftMap Y (evalAt X Y a.unit.val) x)=Y.read (a.unit.val x)
  rw [X.leftEval Y (eval_support X Y span _ a.mark).l]
  exact (eval_formula X Y span _ a.mark x).symm

theorem LocalPair.ext {a d : LocalPair O c e f} (h : a.pair.x=d.pair.x) : a=d := by
  have t:=Pair.ext h
  cases a; cases d; cases t; rfl

theorem roundPair (a : LocalPair O c e f) :
    decode X Y span central (encode X Y central a)=a := by
  apply LocalPair.ext
  change Y.read (X.leftMap Y a.pair.x (X.coords e))=a.pair.x
  rw [X.leftEval Y a.pair.sx.l,X.right X.idem,a.pair.sx.r]

/-- Multiplication of localized corner units corresponds to composition,
NOT reverse composition: the Signed.ZMat antimultiplication has
already been absorbed into End.encoding. -/
theorem decode_comp (Z : Chart S O c b g s) (a : Arrow E p q) (d : Arrow E q s) :
    (decode X Z span central (a.comp d)).pair.x=
      (decode Y Z span central d).pair.x*(decode X Y span central a).pair.x := by
  change Z.read (d.unit.val (a.unit.val (X.coords e)))=
    evalAt Y Z d.unit.val*evalAt X Y a.unit.val
  rw [eval_formula Y Z span _ d.mark]; rfl

#print axioms Chart.local_iff
#print axioms inter_right
#print axioms decode
#print axioms encode
#print axioms roundArrow
#print axioms roundPair
#print axioms decode_comp
end SFTDimension.OrderGraph.CornerCoordinateEvaluation
