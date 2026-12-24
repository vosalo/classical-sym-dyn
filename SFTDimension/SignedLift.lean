import SFTDimension.SignedPair
/-!
Every integral shift equivalence lifts to a signed elementary path with
the specified forward factor. The intermediate group consists of the
compatible pairs (v,u) with Rv = Bu and A^k v = Su. One step lowers the
lag by one. No injectivity of A or B is required.
-/
namespace SFTDimension.Signed
variable {d e f k : Nat}

def ZMat.iter (A : ZMat d d) : Nat → ZMat d d
  | 0 => integral (Mat.id _)
  | n+1 => (A.iter n).mul A

theorem ZMat.turn (A : ZMat d d) (n : Nat) (x) : A.iter n (A x) = A (A.iter n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg A.act ih

theorem ZMat.iter_integral (A : Mat d d) (n : Nat) :
    (integral A).iter n = integral (A.pow n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,ih]; rfl

private theorem lift_pair (P : ZMat f d) (Q : ZMat f e)
    (inj : ∀ x y, P x = P y → Q x = Q y → x = y)
    (X : ZMat k d) (Y : ZMat k e)
    (cover : ∀ u, ∃ z, P z = X u ∧ Q z = Y u) :
    ∃ U : ZMat k f, (∀ u, P (U u) = X u) ∧ (∀ u, Q (U u) = Y u) := by
  let c := fun u => Classical.choose (cover u)
  have hc (u) : P (c u) = X u ∧ Q (c u) = Y u := Classical.choose_spec (cover u)
  refine ⟨⟨c,?_⟩,fun u => (hc u).1,fun u => (hc u).2⟩
  intro u v i
  have eq : c (fun j => u j + v j) = fun j => c u j + c v j := by
    apply inj
    · rw [(hc _).1,funext (P.add _ _),(hc u).1,(hc v).1,funext (X.add _ _)]
    · rw [(hc _).2,funext (Q.add _ _),(hc u).2,(hc v).2,funext (Y.add _ _)]
  exact congrFun eq i

structure IntegralSE (A : ZMat d d) (B : ZMat e e) (R : ZMat d e) (S : ZMat e d)
    (k : Nat) : Prop where
  forward : ∀ x, R (A x) = B (R x)
  backward : ∀ y, S (B y) = A (S y)
  rs : ∀ x, S (R x) = A.iter k x
  sr : ∀ y, R (S y) = B.iter k y

namespace IntegralSE
variable {A : ZMat d d} {B : ZMat e e} {R : ZMat d e} {S : ZMat e d}

theorem power (h : IntegralSE A B R S k) (t : Nat) (x) :
    R (A.iter t x) = B.iter t (R x) := by
  induction t with
  | zero => rfl
  | succ n ih => exact (h.forward _).trans (congrArg B.act ih)

theorem power_back (h : IntegralSE A B R S k) (t : Nat) (y) :
    S (B.iter t y) = A.iter t (S y) := by
  induction t with
  | zero => rfl
  | succ n ih => exact (h.backward _).trans (congrArg A.act ih)


theorem shorten (h : IntegralSE A B R S (k+1)) :
    ∃ (m : Nat) (U : ZMat d m) (V : ZMat m d) (W : ZMat m e) (Z : ZMat e m),
      U.mul V = A ∧ U.mul W = R ∧ Z.mul V = S ∧ IntegralSE (V.mul U) B W Z k := by
  let H := fun v u => R v = B u ∧ A.iter k v = S u
  have add : ∀ {v u p q}, H v u → H p q →
      H (fun i => v i + p i) (fun i => u i + q i) := by
    rintro v u p q ⟨a,b⟩ ⟨c,g⟩
    constructor
    · rw [funext (R.add _ _),funext (B.add _ _),a,c]
    · rw [funext ((A.iter k).add _ _),funext (S.add _ _),b,g]
  have neg : ∀ {v u}, H v u → H (fun i => -v i) (fun i => -u i) := by
    rintro v u ⟨a,b⟩
    constructor
    · rw [funext (R.neg _),funext (B.neg _),a]
    · rw [funext ((A.iter k).neg _),funext (S.neg _),b]
  obtain ⟨m,V,W,inj,sp⟩ := pair_basis H (by simp [H]) add neg
  have ok (z) : R (V z) = B (W z) ∧ A.iter k (V z) = S (W z) :=
    (sp _ _).mpr ⟨z,rfl,rfl⟩
  obtain ⟨U,uv,uw⟩ := lift_pair V W inj A R (fun x =>
    (sp _ _).mp ⟨h.forward _,(A.turn k x).trans (h.rs x).symm⟩)
  obtain ⟨Z,zv,zw⟩ := lift_pair V W inj S (B.iter k) (fun y =>
    (sp _ _).mp ⟨h.sr _,(h.power_back k y).symm⟩)
  let C := V.mul U
  have cv (z) : V (C z) = A (V z) := uv _
  have cw (z) : W (C z) = B (W z) := (uw _).trans (ok z).1
  have pv (n z) : V (C.iter n z) = A.iter n (V z) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (cv _).trans (congrArg A.act ih)
  have pw (n z) : W (C.iter n z) = B.iter n (W z) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (cw _).trans (congrArg B.act ih)
  refine ⟨m,U,V,W,Z,ZMat.ext (funext uv),ZMat.ext (funext uw),ZMat.ext (funext zv),
    cw,?_,?_,zw⟩
  · intro y
    change Z (B y) = C (Z y)
    apply inj
    · rw [zv,cv,zv,h.backward]
    · rw [zw,cw,zw,B.turn]
  · intro z
    change Z (W z) = C.iter k z
    apply inj
    · rw [zv,pv,(ok z).2]
    · rw [zw,pw]


end IntegralSE

/-- Only forward elementary factorizations, with both products recorded. -/
inductive Direct : {d e : Nat} → ZMat d d → ZMat e e → ZMat d e → ZMat e d → Nat → Prop
  | one {d e} {A : ZMat d d} {B : ZMat e e} (R : ZMat d e) (S : ZMat e d)
      (rs : R.mul S = A) (sr : S.mul R = B) : Direct A B R S 1
  | cons {d e f k} {A : ZMat d d} {B : ZMat e e} {C : ZMat f f}
      {U : ZMat d e} {V : ZMat e d} {R : ZMat e f} {S : ZMat f e}
      (uv : U.mul V = A) (vu : V.mul U = B)
      (p : Direct B C R S k) : Direct A C (U.mul R) (S.mul V) (k+1)

variable {A : ZMat d d} {B : ZMat e e} {R : ZMat d e} {S : ZMat e d}

theorem Direct.walk (p : Direct A B R S k) : Nonempty (Walk A B R 0) := by
  induction p with
  | one R S h g => exact ⟨.edge _ _ h g⟩
  | cons h g _ ih =>
    obtain ⟨w⟩ := ih
    exact ⟨(Walk.edge _ _ h g).comp w⟩

/-- A positive lag k can be preserved exactly over the integers. -/
theorem IntegralSE.direct (h : IntegralSE A B R S k) (p : 0 < k) : Direct A B R S k := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    by_cases small : k = 0
    · subst k
      exact .one R S (ZMat.ext (funext h.rs)) (ZMat.ext (funext h.sr))
    obtain ⟨_,U,V,W,Z,uv,uw,zv,g⟩ := h.shorten
    rw [← uw,← zv]
    exact .cons uv rfl (ih g (by omega))

theorem IntegralSE.walk (h : IntegralSE A B R S k) : Nonempty (Walk A B R 0) := by
  by_cases p : 0 < k
  · exact (h.direct p).walk
  have eq : k = 0 := by omega
  subst k
  refine ⟨.edge R (S.mul A) ?_ ?_⟩
  · exact ZMat.ext (funext fun x => congrArg A.act (h.rs x))
  · exact ZMat.ext (funext fun x => (h.forward _).trans (congrArg B.act (h.sr x)))

theorem of_positive {X : Mat d d} {Y : Mat e e} {P : Mat d e} {Q : Mat e d}
    (h : SE X Y P Q k) : IntegralSE (integral X) (integral Y) (integral P) (integral Q) k := by
  refine ⟨h.forward,h.backward,?_,?_⟩
  · rw [ZMat.iter_integral]; exact h.rs
  · rw [ZMat.iter_integral]; exact h.sr


def delay (A : ZMat d d) : (t : Nat) → Walk A A (integral (Mat.id _)) t
  | 0 => .nil _
  | n+1 => (delay A n).comp (.back A (integral (Mat.id _)) rfl rfl)

/-- Every ordered time isomorphism, including those between different
presentations, has a signed walk with the prescribed direct-limit action. -/
theorem lift_iso {X : Mat d d} {Y : Mat e e} (U : Iso X Y) :
    ∃ (R : Mat d e) (l : Nat), Represents U.act R l ∧
      Nonempty (Walk (integral X) (integral Y) (integral R) l) := by
  obtain ⟨l,t,R,S,p,_,se⟩ := U.shift_equivalence
  obtain ⟨w⟩ := (of_positive se).walk
  exact ⟨R,l,p,⟨(delay (integral X) l).comp w⟩⟩
end SFTDimension.Signed

