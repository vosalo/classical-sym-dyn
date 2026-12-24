import SFTDimension.FilteredRadicalDensity

/-!
Right ideals of idempotents in possibly noncommutative rings.

A module isomorphism pR → qR is left multiplication by a unique
element of qRp with a two-sided corner inverse. A prescribed such
isomorphism downstairs lifts across a surjective map with nil kernel.
Only the two defects of a proposed pair need be nilpotent. Given
preimages and a nilpotence bound, the construction is explicit.
-/

namespace SFTDimension.CornerLift
open Lean.Grind Semiring FilteredRadical

variable {R S : Type} [Ring R] [Ring S] {p q : R}

/-- The fixed points of left multiplication by p. -/
def RightIdeal (p : R) := {a : R // p*a = a}

theorem mem_iff (hp : p*p = p) (a : R) : p*a = a ↔ ∃ r, a = p*r :=
  ⟨fun h => ⟨a,h.symm⟩,fun ⟨r,h⟩ => by rw [h,←mul_assoc,hp]⟩

namespace RightIdeal

def add (a b : RightIdeal p) : RightIdeal p :=
  ⟨a.val + b.val,by rw [left_distrib,a.property,b.property]⟩

def act (a : RightIdeal p) (r : R) : RightIdeal p :=
  ⟨a.val*r,by rw [←mul_assoc,a.property]⟩

def gen (hp : p*p = p) : RightIdeal p := ⟨p,hp⟩

theorem generate (hp : p*p = p) (a : RightIdeal p) : (gen hp).act a.val = a :=
  Subtype.ext a.property

end RightIdeal

/-- Mutually inverse additive maps respecting the right R-action. -/
structure ModuleIso (p q : R) where
  f : RightIdeal p → RightIdeal q
  g : RightIdeal q → RightIdeal p
  fadd : ∀ a b, f (a.add b) = (f a).add (f b)
  gadd : ∀ a b, g (a.add b) = (g a).add (g b)
  fmul : ∀ a r, f (a.act r) = (f a).act r
  gmul : ∀ a r, g (a.act r) = (g a).act r
  left : ∀ a, g (f a) = a
  right : ∀ b, f (g b) = b

/-- An element of qRp, written using its left and right supports. -/
structure Corner (p q x : R) : Prop where
  l : q*x=x
  r : x*p=x

theorem corner_iff (hp : p*p=p) (hq : q*q=q) (x : R) :
    Corner p q x ↔ ∃ a, x=q*a*p := by
  constructor
  · intro h
    exact ⟨x,by rw [h.l,h.r]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨by rw [←mul_assoc,←mul_assoc,hq],by rw [mul_assoc,hp]⟩

/-- The order yx = p, xy = q corresponds to right modules. -/
structure Pair (p q : R) where
  x : R
  y : R
  sx : Corner p q x
  sy : Corner q p y
  yx : y*x=p
  xy : x*y=q

namespace ModuleIso
open RightIdeal

theorem eval_f (F : ModuleIso p q) (hp : p*p=p) (a : RightIdeal p) :
    (F.f (gen hp)).val * a.val = (F.f a).val := by
  have t := F.fmul (gen hp) a.val
  rw [generate] at t
  exact congrArg Subtype.val t.symm

theorem eval_g (F : ModuleIso p q) (hq : q*q=q) (b : RightIdeal q) :
    (F.g (gen hq)).val * b.val = (F.g b).val := by
  have t := F.gmul (gen hq) b.val
  rw [generate] at t
  exact congrArg Subtype.val t.symm

def pair (F : ModuleIso p q) (hp : p*p=p) (hq : q*q=q) : Pair p q where
  x := (F.f (gen hp)).val
  y := (F.g (gen hq)).val
  sx := ⟨(F.f _).property,F.eval_f hp (gen hp)⟩
  sy := ⟨(F.g _).property,F.eval_g hq (gen hq)⟩
  yx := by rw [F.eval_g,F.left]; rfl
  xy := by rw [F.eval_f,F.right]; rfl

theorem ext {F G : ModuleIso p q} (h : F.f = G.f) : F = G := by
  have a : F.g = G.g := by
    funext b
    rw [← G.left (F.g b),←h,F.right]
  cases F; cases G; congr

end ModuleIso

namespace Pair

theorem ext {C D : Pair p q} (h : C.x = D.x) : C = D := by
  have a : C.y = D.y := by
    calc
      C.y = C.y * q := C.sy.r.symm
      _ = C.y * (D.x * D.y) := congrArg (C.y * ·) D.xy.symm
      _ = D.y := by rw [←mul_assoc,←h,C.yx,D.sy.l]
  cases C; cases D; congr

def iso (C : Pair p q) : ModuleIso p q where
  f a := ⟨C.x*a.val, by rw [←mul_assoc,C.sx.l]⟩
  g a := ⟨C.y*a.val, by rw [←mul_assoc,C.sy.l]⟩
  fadd _ _ := Subtype.ext (left_distrib _ _ _)
  gadd _ _ := Subtype.ext (left_distrib _ _ _)
  fmul _ _ := Subtype.ext (mul_assoc _ _ _).symm
  gmul _ _ := Subtype.ext (mul_assoc _ _ _).symm
  left a := by
    apply Subtype.ext
    change C.y*(C.x*a.val)=a.val
    rw [←mul_assoc,C.yx,a.property]
  right a := by
    apply Subtype.ext
    change C.x*(C.y*a.val)=a.val
    rw [←mul_assoc,C.xy,a.property]

theorem roundtrip (C : Pair p q) (hp : p*p=p) (hq : q*q=q) :
    C.iso.pair hp hq = C := ext C.sx.r

end Pair

theorem ModuleIso.roundtrip (F : ModuleIso p q) (hp : p*p=p) (hq : q*q=q) :
    (F.pair hp hq).iso = F :=
  ModuleIso.ext (funext fun a => Subtype.ext (F.eval_f hp a))

theorem iso_iff (hp : p*p=p) (hq : q*q=q) :
    Nonempty (ModuleIso p q) ↔ Nonempty (Pair p q) :=
  ⟨fun ⟨F⟩ => ⟨F.pair hp hq⟩,fun ⟨C⟩ => ⟨C.iso⟩⟩

theorem iso_iff_elements (hp : p*p=p) (hq : q*q=q) :
    Nonempty (ModuleIso p q) ↔
      ∃ x y, (∃ a, x=q*a*p) ∧ (∃ b, y=p*b*q) ∧ y*x=p ∧ x*y=q := by
  rw [iso_iff hp hq]
  exact ⟨fun ⟨C⟩ => ⟨C.x,C.y,(corner_iff hp hq _).mp C.sx,(corner_iff hq hp _).mp C.sy,
    C.yx,C.xy⟩,fun ⟨x,y,a,b,h,g⟩ =>
      ⟨⟨x,y,(corner_iff hp hq _).mpr a,(corner_iff hq hp _).mpr b,h,g⟩⟩⟩


section Correction
variable {x y : R} {m n : Nat}

/-- Holding x fixed, correct y by a finite geometric series. The
right-hand defect can have a different nilpotence index. -/
def correct (hp : p*p=p) (hq : q*q=q) (sx : Corner p q x) (sy : Corner q p y)
    (L : (p-y*x)^m = 0) (H : (q-x*y)^n = 0) : Pair p q := by
  let z := p*geometric (p-y*x) m*y
  let w := y*geometric (q-x*y) n*q
  have sz : Corner q p z := ⟨by unfold z; rw [←mul_assoc,←mul_assoc,hp],
    by unfold z; rw [mul_assoc,sy.r]⟩
  have pw : p*w=w := by unfold w; rw [←mul_assoc,←mul_assoc,sy.l]
  have zx : z*x=p := by
    have e : y*x=(1-(p-y*x))*p := by
      simp only [Ring.sub_eq_add_neg,right_distrib,Ring.neg_mul,one_mul,hp,
        mul_assoc y x p,sx.r]
      grind
    unfold z
    rw [mul_assoc]
    rw (occs := .pos [2]) [e]
    rw [←mul_assoc, mul_assoc p (geometric _ _), (geometric_mul _ _).1,L]
    rw [show (1:R)-0=1 by grind,mul_one,hp]
  have xw : x*w=q := by
    have e : x*y=q*(1-(q-x*y)) := by
      simp only [Ring.sub_eq_add_neg,left_distrib,Ring.mul_neg,mul_one,hq,
        ←mul_assoc q x y,sx.l]
      grind
    unfold w
    rw [←mul_assoc,←mul_assoc]
    rw (occs := .pos [1]) [e]
    rw [mul_assoc q,(geometric_mul _ _).2,H]
    rw [show (1:R)-0=1 by grind,mul_one,hq]
  have same : z=w := by rw [←sz.r,←xw,←mul_assoc,zx,pw]
  exact ⟨x,z,sx,sz,zx,by rw [same,xw]⟩

end Correction

variable (π : FilteredRadical.Map R S)

theorem idempotent (hp : p*p=p) : π.apply p * π.apply p = π.apply p := by
  rw [←π.mul,hp]

def project (C : Pair p q) : Pair (π.apply p) (π.apply q) where
  x := π.apply C.x
  y := π.apply C.y
  sx := ⟨by rw [←π.mul,C.sx.l],by rw [←π.mul,C.sx.r]⟩
  sy := ⟨by rw [←π.mul,C.sy.l],by rw [←π.mul,C.sy.r]⟩
  yx := by rw [←π.mul,C.yx]
  xy := by rw [←π.mul,C.xy]

def reduceElt (a : RightIdeal p) : RightIdeal (π.apply p) :=
  ⟨π.apply a.val,by rw [←π.mul,a.property]⟩

def projectIso (hp : p*p=p) (hq : q*q=q) (F : ModuleIso p q) :
    ModuleIso (π.apply p) (π.apply q) :=
  (project π (F.pair hp hq)).iso

theorem natural (hp : p*p=p) (hq : q*q=q) (F : ModuleIso p q) :
    (∀ a, (projectIso π hp hq F).f (reduceElt π a) = reduceElt π (F.f a)) ∧
    (∀ b, (projectIso π hp hq F).g (reduceElt π b) = reduceElt π (F.g b)) := by
  constructor
  · intro a
    apply Subtype.ext
    change π.apply (F.f (RightIdeal.gen hp)).val * π.apply a.val = π.apply (F.f a).val
    rw [←π.mul,F.eval_f]
  · intro b
    apply Subtype.ext
    change π.apply (F.g (RightIdeal.gen hq)).val * π.apply b.val = π.apply (F.g b).val
    rw [←π.mul,F.eval_g]


variable (sub : ∀ a b, π.apply (a-b) = π.apply a - π.apply b)

theorem sandwich {a : R} {b : S} (h : π.apply a = b)
    (s : Corner (π.apply p) (π.apply q) b) : π.apply (q*a*p) = b := by
  rw [π.mul,π.mul,h,s.l,s.r]

include sub in
theorem errors (C : Pair (π.apply p) (π.apply q)) {a b : R}
    (ha : π.apply a = C.x) (hb : π.apply b = C.y) :
    π.apply (p-(p*b*q)*(q*a*p)) = 0 ∧ π.apply (q-(q*a*p)*(p*b*q)) = 0 := by
  have x := sandwich π ha C.sx
  have y := sandwich π hb C.sy
  rw [sub,sub,π.mul (p*b*q),π.mul (q*a*p),x,y,C.yx,C.xy]
  grind

/-- An executable constructor when the ring presentation supplies
a section on elements and a common nilpotence bound. No multiplicative
or additive compatibility of the section is needed. -/
def liftPair (hp : p*p=p) (hq : q*q=q)
    (pick : S → R) (onto : ∀ s, π.apply (pick s) = s)
    (n : Nat) (nil : ∀ a, π.apply a = 0 → a^n=0)
    (C : Pair (π.apply p) (π.apply q)) :
    {D : Pair p q // project π D = C} := by
  have e := errors π sub C (onto _) (onto _)
  let D := correct hp hq
    ((corner_iff hp hq _).mpr ⟨pick C.x,rfl⟩)
    ((corner_iff hq hp _).mpr ⟨pick C.y,rfl⟩)
    (nil _ e.1) (nil _ e.2)
  exact ⟨D,Pair.ext (sandwich π (onto _) C.sx)⟩

def liftIso (hp : p*p=p) (hq : q*q=q)
    (pick : S → R) (onto : ∀ s, π.apply (pick s) = s)
    (n : Nat) (nil : ∀ a, π.apply a = 0 → a^n=0)
    (F : ModuleIso (π.apply p) (π.apply q)) :
    {G : ModuleIso p q // projectIso π hp hq G = F} := by
  let t := liftPair π sub hp hq pick onto n nil (F.pair (idempotent π hp) (idempotent π hq))
  refine ⟨t.val.iso,?_⟩
  rw [projectIso,Pair.roundtrip,t.property,ModuleIso.roundtrip]

variable (surj : Function.Surjective π.apply)
  (nil : ∀ z, π.apply z = 0 → ∃ n : Nat, z^n = 0)
include sub surj nil

/-- Surjectivity with only pointwise nilpotence on the kernel. -/
theorem project_surjective (hp : p*p=p) (hq : q*q=q) :
    Function.Surjective (project (p:=p) (q:=q) π) := by
  intro C
  obtain ⟨a,ha⟩ := surj C.x
  obtain ⟨b,hb⟩ := surj C.y
  have e := errors π sub C ha hb
  obtain ⟨m,L⟩ := nil _ e.1
  obtain ⟨n,H⟩ := nil _ e.2
  exact ⟨correct hp hq ((corner_iff hp hq _).mpr ⟨a,rfl⟩)
    ((corner_iff hq hp _).mpr ⟨b,rfl⟩) L H,Pair.ext (sandwich π ha C.sx)⟩

theorem projectIso_surjective (hp : p*p=p) (hq : q*q=q) :
    Function.Surjective (projectIso π hp hq) := by
  intro F
  obtain ⟨D,e⟩ := project_surjective π sub surj nil hp hq
    (F.pair (idempotent π hp) (idempotent π hq))
  exact ⟨D.iso,by rw [projectIso,Pair.roundtrip,e,ModuleIso.roundtrip]⟩

theorem prescribed (hp : p*p=p) (hq : q*q=q) (F : ModuleIso (π.apply p) (π.apply q)) :
    ∃ G : ModuleIso p q,
      (∀ a, F.f (reduceElt π a) = reduceElt π (G.f a)) ∧
      (∀ b, F.g (reduceElt π b) = reduceElt π (G.g b)) := by
  obtain ⟨G,rfl⟩ := projectIso_surjective π sub surj nil hp hq F
  exact ⟨G,natural π hp hq G⟩

theorem quotient_iff (hp : p*p=p) (hq : q*q=q) :
    Nonempty (ModuleIso p q) ↔ Nonempty (ModuleIso (π.apply p) (π.apply q)) :=
  ⟨fun ⟨G⟩ => ⟨projectIso π hp hq G⟩,fun ⟨F⟩ =>
    let ⟨G,_⟩ := projectIso_surjective π sub surj nil hp hq F
    ⟨G⟩⟩

/-- Any already chosen forward element in qRp lifting the given
downstairs isomorphism works, independently of the choice of lift.
Only its inverse needs to be corrected. -/
theorem prescribed_forward (hp : p*p=p) (hq : q*q=q)
    (C : Pair (π.apply p) (π.apply q)) {x : R} (sx : Corner p q x)
    (hx : π.apply x = C.x) : ∃ D : Pair p q, D.x = x ∧ project π D = C := by
  obtain ⟨b,hb⟩ := surj C.y
  have e := errors π sub C hx hb
  rw [sx.l,sx.r] at e
  obtain ⟨m,L⟩ := nil _ e.1
  obtain ⟨n,H⟩ := nil _ e.2
  exact ⟨correct hp hq sx ((corner_iff hq hp _).mpr ⟨b,rfl⟩) L H,rfl,Pair.ext hx⟩

omit sub nil in
theorem reduceElt_surjective (hp : p*p=p) :
    Function.Surjective (reduceElt (p:=p) π) := by
  intro b
  obtain ⟨a,ha⟩ := surj b.val
  refine ⟨⟨p*a,by rw [←mul_assoc,hp]⟩,Subtype.ext ?_⟩
  change π.apply (p*a) = b.val
  rw [π.mul,ha,b.property]

/-- Specialization to the existing filtered stationary endomorphism
interface. Containment of the kernel in the radical suffices. -/
def filteredLiftIso (F : Filtration R) (hp : p*p=p) (hq : q*q=q)
    (pick : S → R) (onto : ∀ s, π.apply (pick s) = s)
    (kernel : ∀ a, π.apply a = 0 → (F.N 0).mem a)
    (f : ModuleIso (π.apply p) (π.apply q)) :
    {g : ModuleIso p q // projectIso π hp hq g = f} := by
  refine liftIso π sub hp hq pick onto (F.depth+1) ?_ f
  intro a ha
  have h := F.nil (Ideal.neg (kernel a ha))
  rwa [show -(-a)=a by grind] at h

end SFTDimension.CornerLift
