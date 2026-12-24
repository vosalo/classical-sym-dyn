import SFTDimension.AllSFT

/-! Elementary strong equivalences on two recurrent blocks with an
arbitrary rectangular matrix of connecting edges. All products act on rows. -/
namespace SFTDimension.Bridge
open Bipartite
variable {d e f g : Nat}

def plus (X Y : Mat d e) : Mat d e where
  act x j := X x j + Y x j
  add x y i := by rw [X.add, Y.add]; omega
  pos x h j := Int.add_nonneg (X.pos x h j) (Y.pos x h j)

def zero (d e : Nat) : Mat d e :=
  ⟨fun _ _ => 0, by intros; simp, by intro x h j; exact Int.le_refl _⟩

def top (v : Vec (d+e)) : Vec d := fun i => v (i.castAdd e)
def bot (v : Vec (d+e)) : Vec e := fun i => v (i.natAdd d)
def cat (x : Vec d) (y : Vec e) : Vec (d+e) :=
  Fin.addCases (motive := fun _ => Int) x y

@[simp] theorem top_cat (x : Vec d) (y : Vec e) : top (cat x y) = x :=
  by funext i; simp [top, cat]
@[simp] theorem bot_cat (x : Vec d) (y : Vec e) : bot (cat x y) = y :=
  by funext i; simp [bot, cat]

def upper (P : Mat d f) (X : Mat d g) (Q : Mat e g) : Mat (d+e) (f+g) where
  act x := cat (P (top x)) (fun j => X (top x) j + Q (bot x) j)
  add x y i := by
    cases i using Fin.addCases with
    | left i => simp only [cat,Fin.addCases_left]; exact P.add (top x) (top y) i
    | right i =>
      simp only [cat, Fin.addCases_right]
      rw [show top (d:=d) (e:=e) (fun j => x j + y j) = fun j => top x j + top y j by rfl,
          show bot (d:=d) (e:=e) (fun j => x j + y j) = fun j => bot x j + bot y j by rfl,
          X.add, Q.add]
      omega
  pos x h i := by
    have hl : Pos (top (d:=d) (e:=e) x) := fun j => h (j.castAdd _)
    have hr : Pos (bot (d:=d) (e:=e) x) := fun j => h (j.natAdd _)
    cases i using Fin.addCases with
    | left i => simp only [cat,Fin.addCases_left]; exact P.pos _ hl i
    | right i =>
      simp only [cat, Fin.addCases_right]
      exact Int.add_nonneg (X.pos _ hl i) (Q.pos _ hr i)


theorem product {a b : Nat} (P : Mat d f) (X : Mat d g) (Q : Mat e g)
    (R : Mat f a) (Y : Mat f b) (S : Mat g b) :
    (upper P X Q).thenM (upper R Y S) =
      upper (P.thenM R) (plus (P.thenM Y) (X.thenM S)) (Q.thenM S) := by
  apply Mat.ext
  funext x
  simp only [Mat.thenM, upper, top_cat, bot_cat, plus, S.add, Int.add_assoc]


@[simp] theorem zero_left (X : Mat d e) : plus (zero d e) X = X := by
  apply Mat.ext
  funext x j
  simp [zero, plus]
@[simp] theorem zero_right (X : Mat d e) : plus X (zero d e) = X := by
  apply Mat.ext
  funext x j
  simp [zero, plus]
@[simp] theorem times_zero (X : Mat d e) : X.thenM (zero e f) = zero d f := rfl
@[simp] theorem zero_times (X : Mat d e) : (zero f d).thenM X = zero f e := by
  apply Mat.ext
  funext x
  exact X.zero
@[simp] theorem times_id (X : Mat d e) : X.thenM (Mat.id e) = X := rfl
@[simp] theorem id_times (X : Mat d e) : (Mat.id d).thenM X = X := rfl

theorem commute_plus (X Y : Mat d e) : plus X Y = plus Y X := by
  apply Mat.ext
  funext x j
  exact Int.add_comm _ _

theorem move (P : Mat d d) (Q : Mat e e) (C T : Mat d e) :
    Strong (upper P (plus C (T.thenM Q)) Q) (upper P (plus C (P.thenM T)) Q) := by
  apply Strong.step (upper (Mat.id d) T (Mat.id e)) (upper P C Q)
  · simp [product]
  · simp [product, commute_plus C]


theorem left (R : Mat d f) (S : Mat f d) (X : Mat d e) (Q : Mat e e) :
    Strong (upper (R.thenM S) X Q) (upper (S.thenM R) (S.thenM X) Q) := by
  apply Strong.step (upper R X Q) (upper S (zero f e) (Mat.id e)) <;> simp [product]

theorem right (P : Mat d d) (X : Mat d e) (R : Mat e f) (S : Mat f e) :
    Strong (upper P X (R.thenM S)) (upper P (X.thenM R) (S.thenM R)) := by
  apply Strong.step (upper (Mat.id d) (zero d f) R) (upper P X S) <;> simp [product]


def spread (P : Mat d d) (Q : Mat e e) (n : Nat) (X : Mat d e) :=
  ((P.pow n).thenM X).thenM (Q.pow n)

theorem enlarge (P : Mat d d) (Q : Mat e e) (n : Nat) (X : Mat d e) :
    Strong (upper P X Q) (upper P (spread P Q n X) Q) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have a := left (Mat.id d) P (spread P Q n X) Q
    have b := right P (P.thenM (spread P Q n X)) Q (Mat.id e)
    have h : (P.thenM (spread P Q n X)).thenM Q = spread P Q (n+1) X := by
      apply Mat.ext
      funext x
      simp only [spread, Mat.thenM, Mat.pow_succ, Mat.pow_turn]
    rw [← h]
    exact (ih.trans a).trans b

def Balance (P : Mat d d) (Q : Mat e e) (X Y U V : Mat d e) : Prop :=
  plus (plus Y (U.thenM Q)) (P.thenM V) = plus (plus X (P.thenM U)) (V.thenM Q)

theorem spread_sum (P : Mat d d) (Q : Mat e e) (n : Nat) (X Y : Mat d e) :
    spread P Q n (plus X Y) = plus (spread P Q n X) (spread P Q n Y) := by
  apply Mat.ext
  funext x j
  exact (Q.pow n).add _ _ _

theorem spread_in (P : Mat d d) (Q : Mat e e) (n : Nat) (X : Mat d e) :
    spread P Q n (P.thenM X) = P.thenM (spread P Q n X) := by
  apply Mat.ext
  funext x
  simp only [spread, Mat.thenM, Mat.pow_turn]

theorem spread_out (P : Mat d d) (Q : Mat e e) (n : Nat) (X : Mat d e) :
    spread P Q n (X.thenM Q) = (spread P Q n X).thenM Q := by
  apply Mat.ext
  funext x
  simp only [spread, Mat.thenM, Mat.pow_turn]

theorem Balance.spread_all {P : Mat d d} {Q : Mat e e} {X Y U V : Mat d e}
    (h : Balance P Q X Y U V) (n : Nat) :
    Balance P Q (spread P Q n X) (spread P Q n Y)
      (spread P Q n U) (spread P Q n V) := by
  unfold Balance at *
  simpa only [spread_sum, spread_in, spread_out] using congrArg (spread P Q n) h

end SFTDimension.Bridge
