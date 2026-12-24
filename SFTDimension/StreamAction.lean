import SFTDimension.DelayedCorrection
import SFTDimension.LayerCyclic
import SFTDimension.DirectCutRead

/-!
# Integral polynomial words on the free dimension presentation

Use the free presentation module at the zero operator, so that stored
partial evaluations are ordinary coefficients. All operators of interest,
including the deleted core and its attachments, may be nonzero.
-/
namespace SFTDimension.Stream
open Whitehead PresentationModel Precision Lean.Grind AddCommMonoid AddCommGroup
open LayerSymbol
variable {d e : Nat}

def Z (d : Nat) : Mat d d := ⟨fun _ _ => 0,by intros; rfl,fun _ _ _ => Int.le_refl _⟩
abbrev M (d : Nat) := free (Z d)
abbrev T := M 1
abbrev Board (d : Nat) := Recut.Core (M d) T

def lift (f : Mat d e) : Hom (M d) (M e) where
  fn := Tail.map f (fun _ => f.zero)
  add x y := PresentationModel.ext fun _ => funext (f.add _ _)
  time x := by
    apply PresentationModel.ext
    rintro (_|n)
    · exact f.zero
    · rfl

inductive Idx (d : Nat) where
  | a | b | old (i : Fin d)
  deriving DecidableEq
open Idx

def get (i : Fin d) : Hom (M d) T :=
  lift ⟨fun v _ => v i, fun _ _ _ => rfl,fun _ h _ => h i⟩

def put (i : Fin d) : Hom T (M d) :=
  lift ⟨fun v j => if j=i then v 0 else 0,
    fun _ _ j => by dsimp only; split <;> simp,fun _ h j => by dsimp only; split; exact h 0; exact Int.le_refl _⟩

def ins : Idx d → Hom T (Board d)
  | a => DirectCut.insM _ _
  | b => DirectCut.insD _ _
  | old i => (DirectCut.insC _ _).comp (put i)

def proj : Idx d → Hom (Board d) T
  | a => Recut.mark _ _
  | b => Recut.dummy _ _
  | old i => (get i).comp (Recut.core _ _)

def code (z : Board d) : Poly.V (Idx d) := fun i n => (proj i z).atN n 0

theorem inj : Function.Injective (code (d:=d)) := by
  intro u v e
  have h (i : Idx d) (n) := congrFun (congrFun e i) n
  exact Prod.ext (PresentationModel.ext (fun n => funext (fun i => h (old i) n)))
    (Prod.ext (PresentationModel.ext (fun n => funext (fun i =>
       (show i = (0:Fin 1) by omega) ▸ h a n)))
      (PresentationModel.ext (fun n => funext (fun i =>
       (show i = (0:Fin 1) by omega) ▸ h b n))))

theorem ins_code (x : T) (i j : Idx d) (n : Nat) :
    code (ins i x) j n = if j=i then x.atN n 0 else 0 := by
  cases i <;> cases j <;> simp [code,proj,ins] <;> try rfl

theorem power_at (x : M d) (p n : Nat) (j : Fin d) :
    ((M d).power p x).atN n j = if p ≤ n then x.atN (n-p) j else 0 := by
  induction p generalizing n with
  | zero => simp [Space.power]
  | succ p ih =>
    cases n with
    | zero => rw [if_neg (by omega)]; rfl
    | succ n => exact (ih n).trans (by simp)

theorem code_add (x y : Board d) (i : Idx d) (n) :
    code (x+y) i n = code x i n + code y i n := by
  unfold code
  rw [Hom.add]; rfl

theorem proj_zero {i j : Idx d} (h : i ≠ j) (x : T) : proj j (ins i x) = 0 := by
  apply PresentationModel.ext
  intro n
  funext k
  rw [show k = 0 by omega]
  exact (ins_code x i j n).trans (if_neg (Ne.symm h))

def letter (i j : Idx d) (p : Nat) : Auto (Board d) :=
  if h : i = j then ident _
  else transvection (ins i) ((T.power p).comp (proj j))
    (by intro x; rw [Hom.comp_fn,proj_zero h,Hom.zero])

abbrev Word (d : Nat) := Poly.W (Idx d)
def run : Word d → Auto (Board d)
  | .one => ident _
  | .e i j p s => if s then (letter i j p).inv else letter i j p
  | .mul x y => (run x).comp (run y)

theorem letter_code (i j : Idx d) (p : Nat) (x : Board d) :
    code ((letter i j p).f x) = (Poly.E i j p).act (code x) := by
  funext l n
  by_cases h : i = j
  · subst j
    rw [letter,dif_pos rfl]
    change code x l n = _
    simp [Poly.E,Poly.W.act]
  rw [letter,dif_neg h]
  change code (x + ins i (T.power p (proj j x))) l n = _
  rw [code_add,ins_code,power_at,Poly.epos h]
  by_cases e : l = i <;> simp [e,code]

theorem run_code (w : Word d) (x : Board d) : code ((run w).f x) = w.act (code x) := by
  induction w generalizing x with
  | one => rfl
  | e i j p s =>
    cases s
    · exact letter_code i j p x
    · let f := letter i j p
      have h := letter_code i j p (f.g x)
      rw [show (letter i j p).f (f.g x) = x from f.right x] at h
      change code (f.g x) = (Poly.E i j p)⁻¹.act (code x)
      rw [h,Poly.rev_act]
  | mul u v i j =>
    change code ((run u).f ((run v).f x)) = _
    rw [i,j]; rfl

theorem run_inv (w : Word d) : run w⁻¹ = (run w).inv := by
  apply auto_ext
  intro x
  apply inj
  rw [run_code]
  have h := run_code w ((run w).g x)
  rw [(run w).right] at h
  rw [h,Poly.rev_act]
  rfl

theorem run_mul (u v : Word d) : run (u*v) = (run u).comp (run v) := rfl
theorem run_e (i j : Idx d) (p) : run (Poly.E i j p) = letter i j p := rfl


variable {k n : Nat} {u v : Word d}

/-- Dropping high letters amounts to multiplying by conjugates of deep
transvections, including when a dropped letter lies inside an inverse. -/
theorem apart (e : Poly.Rel n false u v) : Apart T (n+1) (run u) (run v) := by
  induction e with
  | @exactEq x y h =>
    have e : run x = run y := by
      apply auto_ext
      intro z
      apply inj
      rw [run_code,run_code,h]
    rw [e]; exact .refl _
  | high i j p hp =>
    rw [run_e,letter]
    split
    · exact .refl _
    next h =>
      apply Normal.root (ins i) ((T.power (p-(n+1))).comp (proj j))
        (fun z => by rw [Hom.comp_fn,proj_zero h,Hom.zero])
      intro z
      change z + ins i (T.power p (proj j z)) =
        z + ins i (T.power (n+1) (T.power (p-(n+1)) (proj j z)))
      rw [←DirectCut.power_add,Nat.add_sub_of_le hp]
  | swap _ _ _ _ _ e _ => cases e
  | sym _ i => exact i.symm
  | join _ _ i j => exact i.trans j
  | mul _ _ i j => exact i.mul j

theorem low_run (e : Delayed k (run u).f) (z : Board d) (i : Idx d) (n : Nat) (hn : n < k) :
    u.act (code z) i n = code z i n := by
  obtain ⟨w,hw⟩ := e z
  have t := congrArg (proj i).fn hw
  rw [Hom.sub,Hom.power] at t
  have a := congrArg (fun x : T => x.atN n 0) t
  dsimp only at a
  rw [power_at,if_neg (by omega)] at a
  change code ((run u).f z) i n + -code z i n = 0 at a
  rw [run_code] at a
  omega

def scalar : T :=
  ⟨fun n _ => if n = 0 then 1 else 0,0,fun n _ => by funext i; simp [Z]⟩

theorem ins_unit (j : Idx d) : code (ins j scalar) = Poly.unit j := by
  funext i n
  rw [ins_code]
  by_cases h : i = j <;> simp [h,scalar,Poly.unit]

theorem last_entry (a : Delayed k (run u).f) (b : Delayed k (run v).f) (h : n < k)
    (i j : Idx d) : v⁻¹.act (u.act (Poly.unit j)) i n = Poly.unit j i n := by
  have b' : Delayed k (run v⁻¹).f := by rw [run_inv]; exact invDelay b
  rw [←ins_unit,←run_code,low_run b' _ _ _ h,run_code,low_run a _ _ _ h]

end SFTDimension.Stream
