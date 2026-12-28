import SFTDimension.BridgeImageEncoding

/-!
Stable Sylvester elimination by exact integral polynomial identities.
Coefficients are given in ascending order, with arbitrary trailing zeros.
We use the existing row-action matrix model throughout.
-/
namespace SFTDimension.BridgeSylvester
open Bridge BridgeImageEncoding

abbrev Poly := List Int

/-- Addition of coefficient lists, padded implicitly with zeros. -/
def addP : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::addP p q

def scaleP (a : Int) (p : Poly) : Poly := p.map (a * ·)

/-- Polynomial multiplication by the usual coefficient convolution. -/
def mulP : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => addP (scaleP a q) (0::mulP p q)

/-- Derivative; recursion uses (c + t p)' = p + t p'. -/
def deriv : Poly → Poly
  | [] => []
  | _::p => addP p (0::deriv p)

def coeff : Poly → Nat → Int
  | [], _ => 0
  | a::_, 0 => a
  | _::p, n+1 => coeff p n

def mono (c : Int) : Nat → Poly
  | 0 => [c]
  | n+1 => 0 :: mono c n

theorem coeff_add (p q : Poly) (n : Nat) :
    coeff (addP p q) n = coeff p n + coeff q n := by
  induction p generalizing q n with
  | nil => simp [addP,coeff]
  | cons a p ih =>
    cases q with
    | nil => simp [addP,coeff]
    | cons b q =>
      cases n with
      | zero => rfl
      | succ n => exact ih q n

/-- The derivative agrees with the ordinary coefficient formula. -/
theorem coeff_deriv (p : Poly) (n : Nat) :
    coeff (deriv p) n = ((n+1 : Nat):Int) * coeff p (n+1) := by
  induction p generalizing n with
  | nil => simp [deriv,coeff]
  | cons a p ih =>
    rw [deriv,coeff_add]
    cases n with
    | zero => simp [coeff]
    | succ n =>
      simp only [coeff,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega

variable {d e : Nat}

/-- Horner evaluation of an integer polynomial at a row-action matrix. -/
def eval (A : Mat d d) : Poly → Vec d → Vec d
  | [], _ => fun _ => 0
  | a::p, x => fun i => a*x i + eval A p (A x) i

private theorem scale_mat (M : Mat d e) (c : Int) (x : Vec d) (i : Fin e) :
    M (fun j => c*x j) i = c*M x i := by
  have aux (n : Nat) : M (fun j => (n:Int)*x j) i = (n:Int)*M x i := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,M.add,ih]
  cases c with
  | ofNat n => exact aux n
  | negSucc n => simpa [Int.negSucc_eq,Int.neg_mul,M.neg] using congrArg Neg.neg (aux (n+1))

private theorem sub_mat (M : Mat d e) (x y : Vec d) (i : Fin e) :
    M (fun j => x j-y j) i = M x i-M y i := by
  simp only [Int.sub_eq_add_neg,M.add,M.neg]

theorem eval_zero (A : Mat d d) (p : Poly) :
    eval A p (fun _ => 0) = fun _ => 0 := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [eval,ih]

theorem eval_add (A : Mat d d) (p : Poly) (x y : Vec d) :
    eval A p (fun j => x j+y j) = fun i => eval A p x i+eval A p y i := by
  induction p generalizing x y with
  | nil => simp [eval]
  | cons a p ih =>
    funext j
    simp only [eval]
    rw [show A (fun j => x j+y j) = _ from funext (A.add x y),ih]
    simp only [Int.mul_add]
    omega

theorem eval_sub (A : Mat d d) (p : Poly) (x y : Vec d) :
    eval A p (fun j => x j-y j) = fun i => eval A p x i-eval A p y i := by
  induction p generalizing x y with
  | nil => simp [eval]
  | cons a p ih =>
    funext j
    simp only [eval]
    rw [show A (fun j => x j-y j) = _ from funext (sub_mat A x y),ih]
    simp only [Int.mul_sub]
    omega

theorem eval_scale (A : Mat d d) (p : Poly) (c : Int) (x : Vec d) :
    eval A p (fun j => c*x j) = fun i => c*eval A p x i := by
  induction p generalizing x with
  | nil => simp [eval]
  | cons a p ih =>
    funext j
    simp only [eval]
    rw [show A (fun j => c*x j) = _ from funext (scale_mat A c x),ih]
    simp [Int.mul_add,Int.mul_left_comm]

theorem eval_turn (A : Mat d d) (p : Poly) (x : Vec d) :
    A (eval A p x) = eval A p (A x) := by
  induction p generalizing x with
  | nil => simp [eval]
  | cons a p ih =>
    funext j
    simp only [eval,A.add,scale_mat]
    rw [ih]

theorem eval_addP (A : Mat d d) (p q : Poly) (x : Vec d) :
    eval A (addP p q) x = fun i => eval A p x i+eval A q x i := by
  induction p generalizing q x with
  | nil => simp [addP,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [addP,eval]
    | cons b q =>
      funext j
      simp only [addP,eval,ih,Int.add_mul]
      omega

theorem eval_scaleP (A : Mat d d) (c : Int) (p : Poly) (x : Vec d) :
    eval A (scaleP c p) x = fun i => c*eval A p x i := by
  induction p generalizing x with
  | nil => simp [scaleP,eval]
  | cons a p ih =>
    change eval A ((c*a)::scaleP c p) x = _
    simp [eval,ih,Int.mul_assoc,Int.mul_add]

theorem eval_mulP (A : Mat d d) (p q : Poly) (x : Vec d) :
    eval A (mulP p q) x = eval A p (eval A q x) := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    simp [mulP,eval_addP,eval_scaleP,eval,ih,eval_turn]

theorem eval_mono (A : Mat d d) (c : Int) (n : Nat) (x : Vec d) :
    eval A (mono c n) x = fun i => c*A.pow n x i := by
  induction n generalizing x with
  | zero => simp [mono,eval]
  | succ n ih => simp [mono,eval,ih,Mat.pow_turn,Mat.pow_succ]

theorem eval_coeff_zero (A : Mat d d) (p : Poly) (h : ∀ n, coeff p n = 0)
    (x : Vec d) : eval A p x = fun _ => 0 := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    have h₀ : a=0 := h 0
    simp [eval,h₀,ih (fun n => h (n+1))]

/-- Equality of coefficient lists modulo trailing zeros suffices for exact
matrix substitution, without any padding of the operator identity. -/
theorem eval_coeff (A : Mat d d) (p q : Poly)
    (h : ∀ n, coeff p n = coeff q n) (x : Vec d) :
    eval A p x = eval A q x := by
  induction p generalizing q x with
  | nil =>
    exact (eval_coeff_zero A q (fun n => (h n).symm) x).symm
  | cons a p ih =>
    cases q with
    | nil => exact eval_coeff_zero A (a::p) h x
    | cons b q =>
      have h₀ : a=b := h 0
      subst b
      simp only [eval,ih q (fun n => h (n+1))]

/-- If H = AT-TB is itself an intertwiner, formal differentiation is
exact: p(A)T - Tp(B) = H p'(B). The orientation is for row actions. -/
theorem commutator_eval (A : Mat d d) (B : Mat e e) (T : Mat d e)
    (H : Vec d → Vec e)
    (hd : ∀ x, H x = fun i => T (A x) i-B (T x) i)
    (hc : ∀ x, H (A x) = B (H x)) (p : Poly) (x : Vec d) :
    (fun i => T (eval A p x) i-eval B p (T x) i) =
      eval B (deriv p) (H x) := by
  induction p generalizing x with
  | nil => simp [eval,deriv]
  | cons a p ih =>
    funext j
    simp only [eval,T.add,scale_mat,deriv,eval_addP,Int.zero_mul,Int.zero_add]
    have a1 := congrFun (ih (A x)) j
    rw [hc] at a1
    have a2 := congrFun (eval_sub B p (T (A x)) (B (T x))) j
    rw [← hd] at a2
    exact by omega

/-- Cleared Bezout identity with a nonzero constant multiple of a power
of the indeterminate. This data is finite, and the coefficient identity
is interpreted modulo trailing zeroes. -/
structure Certificate (A : Mat d d) (B : Mat e e) where
  p : Poly
  a : Poly
  b : Poly
  n : Nat
  c : Int
  nonzero : c ≠ 0
  killsA : ∀ x, eval A p x = fun _ => 0
  killsB : ∀ x, eval B p x = fun _ => 0
  bezout : ∀ i, coeff (addP (mulP a p) (mulP b (deriv p))) i = coeff (mono c n) i

/-- The eventual alignment exponent is the monomial exponent of the
certificate. No matrix search or positivity completion is involved. -/
theorem Certificate.align {A : Mat d d} {B : Mat e e} (C : Certificate A B)
    (T : Mat d e) (H : Vec d → Vec e)
    (hd : ∀ x, H x = fun i => T (A x) i-B (T x) i)
    (hc : ∀ x, H (A x) = B (H x)) (x : Vec d) :
    B.pow C.n (H x) = fun _ => 0 := by
  have h₁ : eval B (deriv C.p) (H x) = fun _ => 0 := by
    simpa [C.killsA,C.killsB] using (commutator_eval A B T H hd hc C.p x).symm
  have h₂ := eval_coeff B _ _ C.bezout (H x)
  rw [eval_addP,eval_mono] at h₂
  simp only [eval_mulP,C.killsB,h₁,eval_zero,Int.zero_add] at h₂
  funext j
  have he := (congrFun h₂ j).symm
  exact (Int.mul_eq_zero.mp he).resolve_left C.nonzero

/-- The exact stable Sylvester condition of the unmarked bridge reduction
follows from the single common polynomial and its Bezout data. -/
theorem Certificate.stableSylvester {A : Mat d d} {B : Mat e e} (C : Certificate A B) :
    StableSylvester A B := by
  intro D T E R hD hE hR he
  let H : Vec d → Vec e := fun x j => R (D x) j-E x j
  have hd (x : Vec d) : H x = fun j => T (A x) j-B (T x) j := by
    have g := congrFun (congrArg (fun M : Mat d e => M x) he)
    funext j
    have z := g j
    change T (A x) j+E x j = R (D x) j+B (T x) j at z
    dsimp [H]
    omega
  have hc (x : Vec d) : H (A x) = B (H x) := by
    funext j
    simp [H,hD,hE,hR,sub_mat]
  refine ⟨C.n,Mat.ext (funext fun x => ?_)⟩
  have z := C.align T H hd hc x
  funext j
  have y := congrFun z j
  change B.pow C.n (R (D x)) j = B.pow C.n (E x) j
  dsimp [H] at y
  rw [sub_mat] at y
  omega


/-- Coefficient lists have no hidden infinite tail. -/
theorem coeff_above (p : Poly) (n : Nat) (h : p.length ≤ n) : coeff p n=0 := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih =>
    cases n with
    | zero => simp at h
    | succ n => exact ih n (by simpa using h)

theorem coeff_finite (p q : Poly)
    (h : ∀ i : Fin (max p.length q.length), coeff p i.val=coeff q i.val) :
    ∀ n, coeff p n=coeff q n := by
  intro n
  by_cases hn : n < max p.length q.length
  · exact h ⟨n,hn⟩
  · rw [coeff_above p n (by omega),coeff_above q n (by omega)]

/-- Testing the unit rows suffices for the annihilator identity. -/
theorem annihilator_rows (A : Mat d d) (p : Poly)
    (h : ∀ i : Fin d, eval A p (unitVec i)=fun _ => 0) :
    ∀ x, eval A p x=fun _ => 0 := by
  apply vec_ind (P := fun x => eval A p x=fun _ => 0)
  · exact eval_zero A p
  · exact h
  · intro x y hx hy
    simp [eval_add,hx,hy]
  · intro x hx
    rw [show (fun i => -x i) = fun i => (-1:Int)*x i by
      funext i; simp,eval_scale,hx]
    simp

/-- Raw finite certificate, requiring no proofs to be supplied by a caller. -/
structure Data where
  p : Poly
  a : Poly
  b : Poly
  n : Nat
  c : Int

def Data.lhs (w : Data) : Poly := addP (mulP w.a w.p) (mulP w.b (deriv w.p))
def Data.rhs (w : Data) : Poly := mono w.c w.n

/-- This is an exact finite verification test, not a search for conjugacies. -/
def Data.test (w : Data) (A : Mat d d) (B : Mat e e) : Bool :=
  decide (w.c ≠ 0) &&
  ((List.finRange d).all fun i => (List.finRange d).all fun j => decide (eval A w.p (unitVec i) j=0)) &&
  ((List.finRange e).all fun i => (List.finRange e).all fun j => decide (eval B w.p (unitVec i) j=0)) &&
  ((List.finRange (max w.lhs.length w.rhs.length)).all fun i => decide (coeff w.lhs i.val=coeff w.rhs i.val))

/-- The executable finite test is equivalent to the full operator and
coefficient identities appearing in Certificate. -/
theorem Data.test_iff (w : Data) (A : Mat d d) (B : Mat e e) :
    w.test A B=true ↔ w.c ≠ 0 ∧
      (∀ x, eval A w.p x=fun _ => 0) ∧
      (∀ x, eval B w.p x=fun _ => 0) ∧
      (∀ n, coeff w.lhs n=coeff w.rhs n) := by
  simp only [Data.test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · rintro ⟨⟨⟨hc,ha⟩,hb⟩,he⟩
    exact ⟨hc,annihilator_rows A w.p (fun i => funext (ha i)),
      annihilator_rows B w.p (fun i => funext (hb i)),coeff_finite _ _ he⟩
  · rintro ⟨hc,ha,hb,he⟩
    exact ⟨⟨⟨hc,fun i j => congrFun (ha (unitVec i)) j⟩,
      fun i j => congrFun (hb (unitVec i)) j⟩,fun i => he i.val⟩

def Data.certificate (w : Data) (A : Mat d d) (B : Mat e e)
    (h : w.test A B=true) : Certificate A B := by
  have hc := (w.test_iff A B).mp h
  exact ⟨w.p,w.a,w.b,w.n,w.c,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2⟩

theorem Data.stableSylvester (w : Data) (A : Mat d d) (B : Mat e e)
    (h : w.test A B=true) : StableSylvester A B :=
  (w.certificate A B h).stableSylvester

/-- Stable Sylvester at the source alone suffices under ordinary shift
equivalence: compose the rectangular commutator with the reverse
intertwiner, apply the square lemma, then return to the target.
This avoids proving a second eigenspace decomposition. -/
theorem transfer_source {A : Mat d d} {B : Mat e e}
    {U : Mat d e} {V : Mat e d} {l : Nat}
    (se : SE A B U V l) (source : StableSylvester A A) : StableSylvester A B := by
  intro D T E R hD hE hR he
  have he' : plus (A.thenM (T.thenM V)) (E.thenM V) =
      plus (D.thenM (R.thenM V)) ((T.thenM V).thenM A) := by
    apply Mat.ext
    funext x j
    have h := congrArg (fun M : Mat d e => M x) he
    change (fun j => T (A x) j+E x j) = (fun j => R (D x) j+B (T x) j) at h
    change V (T (A x)) j+V (E x) j = V (R (D x)) j+A (V (T x)) j
    rw [← V.add, h,V.add,se.backward]
  have hE' (x : Vec d) : (E.thenM V) (A x) = A ((E.thenM V) x) := by
    simp only [Mat.thenM,hE,se.backward]
  have hR' (x : Vec d) : (R.thenM V) (A x) = A ((R.thenM V) x) := by
    simp only [Mat.thenM,hR,se.backward]
  obtain ⟨n,eq⟩ := source D (T.thenM V) (E.thenM V) (R.thenM V) hD hE' hR' he'
  refine ⟨l+n,Mat.ext (funext fun x => ?_)⟩
  have h := congrArg (fun M : Mat d d => M x) eq
  change A.pow n (V (R (D x))) = A.pow n (V (E x)) at h
  have g := congrArg U.act h
  rw [Dim.commute_pow U se.forward,Dim.commute_pow U se.forward,se.sr,se.sr,
    ← Mat.pow_add,← Mat.pow_add] at g
  exact g

/-- The bridge reduction with a certificate only on the source
self-comparison. It gives the actual specified action at time one. -/
theorem certified_bridge_iff {A : Mat d d} {B : Mat e e}
    {U : Iso A B} {R : Mat d e} {S : Mat e d} {k l : Nat}
    (ha : Primitive A) (hb : Primitive B) (rep : Represents U.act R k)
    (se : SE A B R S (k+l)) (C : Certificate A A) :
    Strong (BridgeImageEncoding.source A) (BridgeImageEncoding.target A R B) ↔
      Path A B U.act :=
  bridge_iff ha hb rep se (transfer_source se C.stableSylvester)

end SFTDimension.BridgeSylvester
