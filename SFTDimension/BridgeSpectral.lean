import SFTDimension.BridgeSylvester
import SFTDimension.IntegralRounding

/-!
The stable Sylvester condition from actual stable eigenspace
decompositions, with nilpotent zero-primary complements allowed.
The extension field is arbitrary and need not be ordered, so complex
or algebraic eigenvalues cause no difficulty. We assume a faithful
integer embedding, as in every characteristic-zero field.
-/
namespace SFTDimension.BridgeSpectral
open Lean.Grind Semiring AddCommMonoid AddCommGroup
open IntegralRounding (sum sum_zero sum_add sum_pick)
open Bridge BridgeImageEncoding
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [Field K]
variable {d e f : Nat}

abbrev V (K : Type) (d : Nat) := Fin d → K

/-- Linear maps between finite coordinate spaces over the extension field. -/
@[ext] structure Lin (K : Type) [Field K] (d e : Nat) where
  act : V K d → V K e
  add : ∀ x y i, act (fun j => x j+y j) i = act x i+act y i
  scale : ∀ c x i, act (fun j => c*x j) i = c*act x i

instance : CoeFun (Lin K d e) (fun _ => V K d → V K e) := ⟨Lin.act⟩

namespace Lin

@[simp] theorem zero (R : Lin K d e) : R (fun _ => 0) = fun _ => 0 := by
  funext i
  simpa only [zero_mul] using R.scale 0 (fun _ => 0) i

theorem sub (R : Lin K d e) (x y : V K d) (i : Fin e) :
    R (fun j => x j-y j) i = R x i-R y i := by
  have he (z : V K d) : (fun j => -z j) = fun j => (-1:K)*z j := by
    funext j
    rw [Ring.neg_mul,one_mul]
  simp only [sub_eq_add_neg,he,R.add,R.scale,Ring.neg_mul,one_mul]

def comp (R : Lin K d e) (S : Lin K e f) : Lin K d f where
  act x := S (R x)
  add x y i := by rw [show R (fun j => x j+y j) = _ from funext (R.add x y),S.add]
  scale c x i := by rw [show R (fun j => c*x j) = _ from funext (R.scale c x),S.scale]

def diff (R S : Lin K d e) : Lin K d e where
  act x := fun i => R x i-S x i
  add x y i := by rw [R.add,S.add]; grind
  scale c x i := by rw [R.scale,S.scale]; grind

def id (d : Nat) : Lin K d d := ⟨fun x => x,by intros; rfl,by intros; rfl⟩

def pow (R : Lin K d d) : Nat → Lin K d d
  | 0 => id _
  | n+1 => comp (pow R n) R

@[simp] theorem pow_zero (R : Lin K d d) (x : V K d) : R.pow 0 x = x := rfl
theorem pow_succ (R : Lin K d d) (n) (x : V K d) : R.pow (n+1) x = R (R.pow n x) := rfl

theorem pow_add (R : Lin K d d) (m n) (x : V K d) :
    R.pow (m+n) x = R.pow n (R.pow m x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,pow_succ,ih,pow_succ]

theorem map_sum (R : Lin K d e) (r : Nat) (v : Fin r → V K d) (j : Fin e) :
    R (fun i => sum r (fun k => v k i)) j = sum r (fun k => R (v k) j) := by
  induction r with
  | zero => simp [IntegralRounding.sum]
  | succ r ih => simp only [IntegralRounding.sum,R.add,ih]

end Lin

/-- Entrywise embedding of an integer row. -/
def embed (K : Type) [Field K] (x : Vec d) : V K d := fun i => (x i : K)

theorem embed_add (x y : Vec d) :
    embed K (fun j => x j+y j) = fun i => embed K x i+embed K y i := by
  funext i
  exact Ring.intCast_add _ _
theorem embed_neg (x : Vec d) :
    embed K (fun j => -x j) = fun i => -embed K x i := by
  funext i
  exact Ring.intCast_neg _
theorem embed_sub (x y : Vec d) :
    embed K (fun j => x j-y j) = fun i => embed K x i-embed K y i := by
  funext i
  exact Ring.intCast_sub _ _

@[simp] theorem embed_zero : embed K (fun _ : Fin d => 0) = fun _ => 0 := by
  funext i; exact Ring.intCast_zero

theorem embed_unit (i : Fin d) : embed K (unitVec i) = fun j => if j=i then 1 else 0 := by
  funext j
  by_cases h : j=i
  · subst j; simp [embed,unitVec,Ring.intCast_one]
  · have g := Ne.symm h
    simp [embed,unitVec,h,g,Ring.intCast_zero]

/-- Every linear map is determined by its values on the integer unit rows. -/
theorem eq_on_units {R S : Lin K d e}
    (h : ∀ i, R (embed K (unitVec i)) = S (embed K (unitVec i))) : R=S := by
  apply Lin.ext
  funext x
  have step (n : Nat) (hn : n≤d) :
      R (fun j => if j.val<n then x j else 0) =
      S (fun j => if j.val<n then x j else 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let i : Fin d := ⟨n,hn⟩
      have eq : (fun j => if j.val<n+1 then x j else 0) =
          fun j => (if j.val<n then x j else 0) + x i * embed K (unitVec i) j := by
        funext j
        rw [embed_unit]
        by_cases hj : j=i
        · subst j
          simp [i,zero_add,mul_one]
        · have ne : j.val ≠ n := fun he => hj (Fin.ext he)
          by_cases hlt : j.val<n
          · simp [hj,hlt,show j.val<n+1 by omega,mul_zero,Semiring.add_zero]
          · simp [hj,hlt,show ¬ j.val<n+1 by omega,mul_zero,Semiring.add_zero]
      rw [eq]
      funext j
      rw [R.add,S.add,R.scale,S.scale,ih (by omega),h]
  simpa using step d (Nat.le_refl d)

private theorem sum_scalar (r : Nat) (a : K) (v : Fin r → K) :
    sum r (fun k => a*v k) = a*sum r v := by
  induction r with
  | zero => simp [IntegralRounding.sum,mul_zero]
  | succ r ih => simp only [IntegralRounding.sum,ih,left_distrib]

/-- Scalar extension of an integer matrix, implemented via actual entries. -/
def extend (R : Mat d e) : Lin K d e where
  act x j := sum d (fun i => x i * (R (unitVec i) j : K))
  add x y j := by simp only [right_distrib,sum_add]
  scale c x j := by simp only [mul_assoc,sum_scalar]

theorem extend_unit (R : Mat d e) (i : Fin d) :
    extend (K:=K) R (embed K (unitVec i)) = embed K (R (unitVec i)) := by
  funext j
  change sum d (fun k => embed K (unitVec i) k * (R (unitVec k) j : K)) = _
  rw [embed_unit]
  have eq : (fun k => (if k=i then 1 else 0)*(R (unitVec k) j : K)) =
      (fun k => if k=i then (R (unitVec i) j : K) else 0) := by
    funext k
    by_cases h : k=i
    · subst k; simp [one_mul]
    · simp [h,zero_mul]
  rw [eq,sum_pick]
  rfl

/-- Scalar extension agrees with the given matrix on every integer row,
not just on nonnegative rows. -/
theorem extend_embed (R : Mat d e) (x : Vec d) :
    extend (K:=K) R (embed K x) = embed K (R x) := by
  apply vec_ind (P := fun x => extend (K:=K) R (embed K x)=embed K (R x))
  · simp
  · exact extend_unit R
  · intro x y hx hy
    rw [embed_add]
    funext j
    rw [(extend R).add,hx,hy,show R (fun i => x i+y i) = _ from funext (R.add x y),embed_add]
  · intro x hx
    rw [embed_neg,show (fun i => -embed K x i) = fun i => (-1:K)*embed K x i by
      funext i; rw [Ring.neg_mul,one_mul]]
    funext j
    rw [(extend R).scale,hx,Ring.neg_mul,one_mul,
      show R (fun i => -x i) = _ from funext (R.neg x),embed_neg]

theorem extend_pow (R : Mat d d) (n : Nat) (x : Vec d) :
    (extend (K:=K) R).pow n (embed K x) = embed K (R.pow n x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Lin.pow_succ,Mat.pow_succ,ih,extend_embed]

/-- A stable semisimple decomposition is recorded by the nilpotent
zero-primary projection and finitely many nonzero eigenspace projections.
No diagonalization of the full operator at the zero eigenvalue is assumed. -/
structure SemisimpleStable (A : Lin K d d) where
  n : Nat
  r : Nat
  eigenvalue : Fin r → K
  nonzero : ∀ i, eigenvalue i ≠ 0
  nil : Lin K d d
  proj : Fin r → Lin K d d
  split : ∀ x j, x j = nil x j + sum r (fun k => proj k x j)
  eig : ∀ i x, A (proj i x) = fun j => eigenvalue i * proj i x j
  dual : ∀ i x, proj i (A x) = fun j => eigenvalue i * proj i x j
  nilpotent : ∀ x, A.pow n (nil x) = fun _ => 0

/-- A rectangular commutator lying in the kernel of the Sylvester
operator vanishes after one fixed stable padding. -/
theorem spectral_align {A : Lin K d d} {B : Lin K e e}
    (P : SemisimpleStable A) (Q : SemisimpleStable B)
    (T H : Lin K d e)
    (hd : ∀ x j, H x j = T (A x) j-B (T x) j)
    (hc : ∀ x, H (A x) = B (H x)) :
    ∀ x, B.pow (P.n+Q.n) (H x) = fun _ => 0 := by
  have pow_comm (n : Nat) (x : V K d) : H (A.pow n x) = B.pow n (H x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Lin.pow_succ,Lin.pow_succ,hc,ih]
  have on_nil (x : V K d) : B.pow (P.n+Q.n) (H (P.nil x)) = fun _ => 0 := by
    rw [Lin.pow_add,← pow_comm,P.nilpotent,Lin.zero,Lin.zero]
  have on_eig (x : V K d) (i : Fin P.r) :
      B.pow Q.n (H (P.proj i x)) = fun _ => 0 := by
    let z := P.proj i x
    have hz : A z = fun j => P.eigenvalue i * z j := P.eig i x
    have η (k : Fin Q.r) (j : Fin e) : Q.proj k (H z) j = 0 := by
      have a : P.eigenvalue i * Q.proj k (H z) j = Q.eigenvalue k * Q.proj k (H z) j := by
        have h₁ := congrFun (Q.dual k (H z)) j
        rw [← hc,hz] at h₁
        rw [show H (fun j => P.eigenvalue i*z j)=_ from funext (H.scale _ _),
          (Q.proj k).scale] at h₁
        exact h₁
      by_cases same : P.eigenvalue i=Q.eigenvalue k
      · have hb := congrFun (Q.dual k (T z)) j
        rw [show H z = _ from funext (hd z),(Q.proj k).sub,hz,
          show T (fun j => P.eigenvalue i*z j)=_ from funext (T.scale _ _),
          (Q.proj k).scale,hb,same]
        grind
      · have hz' : (P.eigenvalue i-Q.eigenvalue k)*Q.proj k (H z) j=0 := by grind
        rcases Field.of_mul_eq_zero hz' with h|h
        · exfalso; apply same; grind
        · exact h
    have eq : H z = Q.nil (H z) := by
      funext j
      have g := Q.split (H z) j
      rw [sum_zero _ (fun k => η k j),Semiring.add_zero] at g
      exact g
    rw [eq,Q.nilpotent]
  intro x
  rw [show x = _ from funext (P.split x)]
  funext j
  rw [show H (fun j => P.nil x j+sum P.r (fun k => P.proj k x j)) = _ from funext (H.add _ _),(B.pow _).add,show H (fun j => sum P.r fun k => P.proj k x j)=_ from
    funext (H.map_sum P.r _),(B.pow _).map_sum]
  have g : ∀ k : Fin P.r, B.pow (P.n+Q.n) (H (P.proj k x))=fun _ => 0 := by
    intro k
    rw [Nat.add_comm,Lin.pow_add,on_eig,Lin.zero]
  rw [sum_zero _ (fun k => congrFun (g k) j),on_nil,Semiring.add_zero]

/-- The conventional stable eigenspace decomposition criterion implies
StableSylvester for the original integer matrices. -/
theorem stableSylvester {A : Mat d d} {B : Mat e e}
    (faithful : ∀ z : Int, (z : K)=0 → z=0)
    (P : SemisimpleStable (extend (K:=K) A))
    (Q : SemisimpleStable (extend (K:=K) B)) : StableSylvester A B := by
  intro D T E R hD hE hR he
  let L : Lin K d e := (extend D).comp (extend R)
  let H : Lin K d e := L.diff (extend E)
  have hc : ∀ x, H (extend A x)=extend B (H x) := by
    have hh : (extend A).comp H = H.comp (extend B) := by
      apply eq_on_units
      intro i
      funext j
      simp only [Lin.comp,H,Lin.diff,L,extend_embed]
      rw [show (fun j => embed K (R (D (unitVec i))) j-embed K (E (unitVec i)) j) =
        embed K (fun j => R (D (unitVec i)) j-E (unitVec i) j) from (embed_sub _ _).symm,
        extend_embed,hD,hR,hE]
      simp only [embed,Mat.add,Mat.neg,Ring.intCast_add,Ring.intCast_neg,
        sub_eq_add_neg]
    intro x
    exact congrArg (fun M : Lin K d e => M x) hh
  have hd : ∀ x j, H x j=extend T (extend A x) j-extend B (extend T x) j := by
    have hh : H = ((extend A).comp (extend T)).diff ((extend T).comp (extend B)) := by
      apply eq_on_units
      intro i
      funext j
      simp only [H,L,Lin.diff,Lin.comp,extend_embed]
      have h := congrFun (congrArg (fun M : Mat d e => M (unitVec i)) he) j
      change T (A (unitVec i)) j+E (unitVec i) j = R (D (unitVec i)) j+B (T (unitVec i)) j at h
      simp only [embed,← Ring.intCast_sub]
      exact congrArg (fun z : Int => (z:K)) (by omega)
    intro x j
    exact congrFun (congrArg (fun M : Lin K d e => M x) hh) j
  refine ⟨P.n+Q.n,Mat.ext (funext fun x => ?_)⟩
  have h := spectral_align P Q (extend (K:=K) T) H hd hc (embed K x)
  have g : H (embed K x) = embed K (fun j => R (D x) j-E x j) := by
    simp only [H,L,Lin.diff,Lin.comp,extend_embed,embed_sub]
  rw [g,extend_pow] at h
  funext j
  have z := faithful _ (congrFun h j)
  change B.pow (P.n+Q.n) (R (D x)) j = B.pow (P.n+Q.n) (E x) j
  rw [show B.pow (P.n+Q.n) (fun j => R (D x) j-E x j) j =
    B.pow (P.n+Q.n) (R (D x)) j-B.pow (P.n+Q.n) (E x) j by
    simp [Int.sub_eq_add_neg,Mat.add,Mat.neg]] at z
  omega


/-- A stable semisimple decomposition over a characteristic-zero field
at the source is enough for the full specified-action bridge reduction.
The target needs only the supplied ordinary SE data. -/
theorem semisimple_bridge_iff [IsCharP K 0] {A : Mat d d} {B : Mat e e}
    {U : Iso A B} {R : Mat d e} {S : Mat e d} {k l : Nat}
    (ha : Primitive A) (hb : Primitive B) (rep : Represents U.act R k)
    (se : SE A B R S (k+l)) (P : SemisimpleStable (extend (K:=K) A)) :
    Strong (BridgeImageEncoding.source A) (BridgeImageEncoding.target A R B) ↔
      Path A B U.act := by
  apply bridge_iff ha hb rep se (BridgeSylvester.transfer_source se (stableSylvester ?_ P P))
  intro z hz
  simpa using (IsCharP.intCast_eq_zero_iff (α:=K) 0 z).mp hz

end SFTDimension.BridgeSpectral
