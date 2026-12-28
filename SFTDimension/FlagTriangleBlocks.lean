import SFTDimension.FedBranch
import SFTDimension.FedPair
import SFTDimension.TransportAction

/-! Restrict a signed integral shift equivalence to a sink and the quotient.
Both factors preserve the sink. Neither factor is assumed nonnegative. -/
namespace SFTDimension.FlagTriangle
open Bridge Signed Signed.Effective MultiBridgeImage

variable {d e r f i j : Nat}
  {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

def up (d e : Nat) : ZMat d (d+e) where
  act x := cat x (fun _ => 0)
  add _ _ k := by cases k using Fin.addCases <;> simp [cat]

def dn (d e : Nat) : ZMat e (d+e) where
  act y := cat (fun _ => 0) y
  add _ _ k := by cases k using Fin.addCases <;> simp [cat]

def fst (d e : Nat) : ZMat (d+e) d := ⟨top,fun _ _ _ => rfl⟩
def snd (d e : Nat) : ZMat (d+e) e := ⟨bot,fun _ _ _ => rfl⟩

@[simp] theorem top_up (x : Vec d) : top (up d e x) = x := by simp [up]
@[simp] theorem bot_up (x : Vec d) : bot (up d e x) = (fun _ => 0) := by simp [up]
@[simp] theorem top_dn (x : Vec e) : top (dn d e x) = (fun _ => 0) := by simp [dn]
@[simp] theorem bot_dn (x : Vec e) : bot (dn d e x) = x := by simp [dn]

theorem decomp (x : Vec (d+e)) :
    x = fun a => up d e (top x) a + dn d e (bot x) a := by
  funext k
  cases k using Fin.addCases <;> simp [up,dn,cat,top,bot]

def src (R : ZMat (d+e) (r+f)) := ((up d e).mul R).mul (fst r f)
def dst (R : ZMat (d+e) (r+f)) := ((dn d e).mul R).mul (snd r f)
def off (R : ZMat (d+e) (r+f)) := ((up d e).mul R).mul (snd r f)
def low (R : ZMat (d+e) (r+f)) := ((dn d e).mul R).mul (fst r f)
def Tri (R : ZMat (d+e) (r+f)) := low R = integral (zero e r)
instance (R : ZMat (d+e) (r+f)) : Decidable (Tri R) := by unfold Tri; infer_instance

variable {R : ZMat (d+e) (r+f)} {S : ZMat (r+f) (i+j)}
theorem Tri.upstream (h : Tri R) (x : Vec (d+e)) : top (R x) = src R (top x) := by
  have v : top (R (dn d e (bot x))) = fun _ => 0 := congrArg (fun U : ZMat e r => U (bot x)) h
  funext k
  change R x (k.castAdd f) = R (up d e (top x)) (k.castAdd f)
  have w := congrArg (fun z => R z (k.castAdd f)) (decomp x)
  dsimp only at w
  rw [R.add,show R (dn d e (bot x)) (k.castAdd f) = 0 from congrFun v k, Int.add_zero] at w
  exact w

theorem Tri.downstream (h : Tri R) (y : Vec e) : R (dn d e y) = dn r f (dst R y) := by
  rw [decomp (R (dn d e y)),show top (R (dn d e y)) = (fun _ => 0)
    from congrArg (fun U : ZMat e r => U y) h, ZMat.zero]
  funext k; rw [Int.zero_add]; rfl

theorem split_bot (R : ZMat (d+e) (r+f)) (x : Vec (d+e)) (k : Fin f) :
    bot (R x) k = off R (top x) k + dst R (bot x) k := by
  have w := congrArg (fun z => R z (k.natAdd r)) (decomp x)
  dsimp only at w
  rw [R.add] at w
  exact w

theorem Tri.mul (a : Tri R) (b : Tri S) : Tri (R.mul S) := by
  apply ZMat.ext; funext x
  change top (S (R (dn d e x))) = fun _ => 0
  rw [a.downstream,b.downstream,top_dn]

theorem src_mul (a : Tri S) (R : ZMat (d+e) (r+f)) :
    src (R.mul S) = (src R).mul (src S) :=
  ZMat.ext (funext (fun x => a.upstream (R (up d e x))))

theorem dst_mul (a : Tri R) (S : ZMat (r+f) (i+j)) :
    dst (R.mul S) = (dst R).mul (dst S) := by
  apply ZMat.ext; funext x
  change bot (S (R (dn d e x))) = _
  rw [a.downstream]; rfl

variable (D : Mat d r) (Z : Mat d f) (E : Mat e f)

@[simp] theorem tri_upper : Tri (integral (upper D Z E)) := by
  apply ZMat.ext; funext y
  change top (upper D Z E (dn d e y)) = (fun _ => 0)
  simp [upper]

@[simp] theorem src_upper : src (integral (upper D Z E)) = integral D := by
  apply ZMat.ext; funext x
  change top (upper D Z E (up d e x)) = D x
  simp [upper]

@[simp] theorem dst_upper : dst (integral (upper D Z E)) = integral E := by
  apply ZMat.ext; funext y
  change bot (upper D Z E (dn d e y)) = E y
  simp [upper]

variable {u : Transport (integral (upper P X H)) (integral (upper Q Y G))}
def Preserves (v : Transport (integral (upper P X H)) (integral (upper Q Y G))) :=
  Tri v.R ∧ Tri v.S

instance (v : Transport (integral (upper P X H)) (integral (upper Q Y G))) :
    Decidable (Preserves v) := by unfold Preserves; infer_instance

theorem Preserves.flip (h : Preserves u) : Preserves u.flip := ⟨h.2,h.1⟩

theorem Preserves.comp {A : Mat i i} {B : Mat i j} {C : Mat j j}
    {v : Transport (integral (upper Q Y G)) (integral (upper A B C))}
    (h : Preserves u) (l : Preserves v) : Preserves (u.comp v) :=
  ⟨h.1.mul l.1,l.2.mul h.2⟩

def Preserves.source (h : Preserves u) : Transport (integral P) (integral Q) where
  R := src u.R
  S := src u.S
  k := u.k
  l := u.l
  se := by
    have fw : (integral (upper P X H)).mul u.R = u.R.mul (integral (upper Q Y G)) :=
      ZMat.ext (funext u.se.forward)
    have bw : (integral (upper Q Y G)).mul u.S = u.S.mul (integral (upper P X H)) :=
      ZMat.ext (funext u.se.backward)
    have rs : u.R.mul u.S = (integral (upper P X H)).iter (u.k+u.l) :=
      ZMat.ext (funext u.se.rs)
    have sr : u.S.mul u.R = (integral (upper Q Y G)).iter (u.k+u.l) :=
      ZMat.ext (funext u.se.sr)
    constructor
    · have a := congrArg src fw
      rw [src_mul h.1,src_mul (tri_upper _ _ _),src_upper,src_upper] at a
      exact fun x => congrArg (fun M => M x) a
    · have a := congrArg src bw
      rw [src_mul h.2,src_mul (tri_upper _ _ _),src_upper,src_upper] at a
      exact fun x => congrArg (fun M => M x) a
    · have a := congrArg src rs
      rw [src_mul h.2,ZMat.iter_integral,power_upper,src_upper,← ZMat.iter_integral] at a
      exact fun x => congrArg (fun M => M x) a
    · have a := congrArg src sr
      rw [src_mul h.1,ZMat.iter_integral,power_upper,src_upper,← ZMat.iter_integral] at a
      exact fun x => congrArg (fun M => M x) a
def Preserves.sink (h : Preserves u) : Transport (integral H) (integral G) where
  R := dst u.R
  S := dst u.S
  k := u.k
  l := u.l
  se := by
    have fw : (integral (upper P X H)).mul u.R = u.R.mul (integral (upper Q Y G)) :=
      ZMat.ext (funext u.se.forward)
    have bw : (integral (upper Q Y G)).mul u.S = u.S.mul (integral (upper P X H)) :=
      ZMat.ext (funext u.se.backward)
    have rs : u.R.mul u.S = (integral (upper P X H)).iter (u.k+u.l) :=
      ZMat.ext (funext u.se.rs)
    have sr : u.S.mul u.R = (integral (upper Q Y G)).iter (u.k+u.l) :=
      ZMat.ext (funext u.se.sr)
    constructor
    · have a := congrArg dst fw
      rw [dst_mul (tri_upper _ _ _),dst_mul h.1,dst_upper,dst_upper] at a
      exact fun x => congrArg (fun M => M x) a
    · have a := congrArg dst bw
      rw [dst_mul (tri_upper _ _ _),dst_mul h.2,dst_upper,dst_upper] at a
      exact fun x => congrArg (fun M => M x) a
    · have a := congrArg dst rs
      rw [dst_mul h.1,ZMat.iter_integral,power_upper,dst_upper,← ZMat.iter_integral] at a
      exact fun x => congrArg (fun M => M x) a
    · have a := congrArg dst sr
      rw [dst_mul h.2,ZMat.iter_integral,power_upper,dst_upper,← ZMat.iter_integral] at a
      exact fun x => congrArg (fun M => M x) a
end SFTDimension.FlagTriangle
