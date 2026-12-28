import SFTDimension.BridgeSylvester
import SFTDimension.TransportCone

/-!
Sharpness of the direct two-block Sylvester step. At a primitive
matrix positivity does not preclude any signed commutator defect:
a fixed positive power lets us move both witnesses into the cone.
-/
namespace SFTDimension.BridgeSylvesterSharp
open Signed Signed.Transport.Cone Bridge BridgeImageEncoding
variable {d : Nat} {A : Mat d d}

/-- Signed version of stable alignment on the endomorphism algebra. -/
def SignedStable (A : Mat d d) : Prop :=
  ∀ (T H : ZMat d d), (∀ x i, H x i = T (A x) i-A (T x) i) →
    (∀ x, H (A x) = A (H x)) → ∃ n, ∀ x, A.pow n (H x)=fun _ => 0

private def diff (X Y : ZMat d d) : ZMat d d where
  act x i := X x i-Y x i
  add x y i := by rw [X.add,Y.add]; omega

private def negate (X : ZMat d d) : ZMat d d where
  act x i := -X x i
  add x y i := by rw [X.add]; omega

private def pad (X : ZMat d d) (P : Mat d d) (c : Int) : ZMat d d where
  act x i := X x i+c*P x i
  add x y i := by rw [X.add,P.add,Int.mul_add]; omega

private def nonnegMatrix (X : ZMat d d) (h : NN X) : Mat d d :=
  Mat.fromRows X.entry h

private theorem nonneg_act (X : ZMat d d) (h : NN X) (x : Vec d) :
    nonnegMatrix X h x = X x := by
  change ZMat.ofRows X.entry x = X x
  rw [ZMat.expand]

/-- Every signed matrix can be made nonnegative by adding a scalar
multiple of a fixed strictly positive matrix. -/
private theorem padded (X : ZMat d d) (P : Mat d d)
    (hp : Strict (integral P)) : ∃ c : Int, 0<c ∧ NN (pad X P c) := by
  obtain ⟨c,hc,g⟩ := some_bound X hp
  refine ⟨c,hc,fun i j => ?_⟩
  have b := (g i j).2
  simp only [Int.one_mul] at b
  change 0 ≤ X.entry i j+c*P (unitVec i) j
  change -(X.entry i j) ≤ c*P (unitVec i) j at b
  omega

private def scaleM (c : Int) (h : 0≤c) (P : Mat d d) : Mat d d where
  act x i := c*P x i
  add x y i := by rw [P.add,Int.mul_add]
  pos x hx j := Int.mul_nonneg h (P.pos x hx j)

private theorem mat_scale (R : Mat d d) (c : Int) (x : Vec d) (i : Fin d) :
    R (fun j => c*x j) i = c*R x i := by
  have aux (n : Nat) : R (fun j => (n:Int)*x j) i = (n:Int)*R x i := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,R.add,ih]
  cases c with
  | ofNat n => exact aux n
  | negSucc n => simpa [Int.negSucc_eq,Int.neg_mul,R.neg] using congrArg Neg.neg (aux (n+1))

private theorem mat_sub (R : Mat d d) (x y : Vec d) (i : Fin d) :
    R (fun j => x j-y j) i = R x i-R y i := by
  simp only [Int.sub_eq_add_neg,R.add,R.neg]

/-- Every positivity-free stable commutator defect of a primitive matrix
would also violate its positive StableSylvester predicate. -/
theorem signed_of_positive (hp : Primitive A) (h : StableSylvester A A) :
    SignedStable A := by
  intro T H hd hc
  obtain ⟨_,m,_,pos⟩ := hp
  let P := A.pow m
  have ppos : Strict (integral P) := pos
  obtain ⟨c,_,ht⟩ := padded T P ppos
  obtain ⟨b,hb,he⟩ := padded (negate H) P ppos
  let V := nonnegMatrix (pad T P c) ht
  let D := scaleM b (by omega) P
  let E := nonnegMatrix (pad (negate H) P b) he
  have hv (x : Vec d) (i : Fin d) : V x i = T x i+c*P x i := by
    exact congrFun (nonneg_act _ ht x) i
  have hD (x : Vec d) (i : Fin d) : D x i = b*P x i := rfl
  have hE (x : Vec d) : E x = fun i => D x i-H x i := by
    funext i
    have e := congrFun (nonneg_act _ he x) i
    change E x i = -H x i+b*P x i at e
    rw [hD]
    omega
  have dc (x : Vec d) : D (A x)=A (D x) := by
    funext i
    change b*P (A x) i=A (fun j => b*P x j) i
    rw [mat_scale]
    exact congrArg (b*·) (congrFun (Mat.pow_turn A m x) i)
  have ec (x : Vec d) : E (A x)=A (E x) := by
    rw [hE,hE,dc,hc]
    funext i
    exact (mat_sub A _ _ i).symm
  have balance : plus (A.thenM V) E = plus (D.thenM (Mat.id d)) (V.thenM A) := by
    apply Mat.ext
    funext x i
    change V (A x) i+E x i = D x i+A (V x) i
    rw [hv,hE,show V x = _ from funext (hv x),A.add,mat_scale]
    have eq := congrFun (Mat.pow_turn A m x) i
    change P (A x) i = A (P x) i at eq
    rw [eq]
    dsimp only
    rw [hd]
    omega
  obtain ⟨n,eq⟩ := h D V E (Mat.id d) dc ec (by intros; rfl) balance
  refine ⟨n,fun x => ?_⟩
  funext i
  have g := congrFun (congrArg (fun M : Mat d d => M x) eq) i
  change A.pow n (D x) i=A.pow n (E x) i at g
  rw [hE,mat_sub] at g
  omega

/-- The converse needs no primitivity: the signed difference DR−E is
an intertwiner exactly when the hypotheses of StableSylvester hold. -/
theorem positive_of_signed (h : SignedStable A) : StableSylvester A A := by
  intro D T E R hD hE hR he
  let H := diff (integral (D.thenM R)) (integral E)
  have hc (x : Vec d) : H (A x)=A (H x) := by
    funext j
    simp [H,diff,integral,Mat.thenM,hD,hE,hR,mat_sub]
  have hd (x : Vec d) (i : Fin d) : H x i=T (A x) i-A (T x) i := by
    have g := congrFun (congrArg (fun M : Mat d d => M x) he) i
    change T (A x) i+E x i = R (D x) i+A (T x) i at g
    change R (D x) i-E x i = _
    omega
  obtain ⟨n,hn⟩ := h (integral T) H hd hc
  refine ⟨n,Mat.ext (funext fun x => ?_)⟩
  funext i
  have g := congrFun (hn x) i
  change A.pow n (fun j => R (D x) j-E x j) i = 0 at g
  rw [mat_sub] at g
  change A.pow n (R (D x)) i=A.pow n (E x) i
  omega

theorem primitive_iff_signed (hp : Primitive A) :
    StableSylvester A A ↔ SignedStable A :=
  ⟨signed_of_positive hp,positive_of_signed⟩


section JordanExample

/-! A concrete primitive three-state matrix with a stable Jordan defect.
It is constructed by hand as I + N + 3J, with N=uv, u=(1,-1,0)^t,
v=(1,1,-2) and J the all-ones matrix. -/

private def u (x : Vec 3) : Int := x 0-x 1
private def v : Vec 3 := fun i => if i.val<2 then 1 else -2
private def w (x : Vec 3) : Int := x 0+x 1-2*x 2
private def total (x : Vec 3) : Int := x 0+x 1+x 2

private theorem indices (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have g : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases g with h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem lower (x : Vec 3) (hx : Pos x) (i : Fin 3) :
    total x ≤ x i + u x*v i + 3*total x := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  rcases indices i with rfl|rfl|rfl <;> simp [u,v,total] <;> omega

/-- Entries are ((5,4,1),(2,3,5),(3,3,4)), with row convention. -/
def jordan : Mat 3 3 where
  act x i := x i+u x*v i+3*total x
  add x y i := by
    have g : u (fun i => x i+y i)=u x+u y := by unfold u; dsimp only; omega
    have h : total (fun i => x i+y i)=total x+total y := by unfold total; dsimp only; omega
    dsimp only
    rw [g,h,Int.add_mul,Int.mul_add]
    omega
  pos x hx i := by
    change 0 ≤ x i + u x*v i + 3*total x
    have h := lower x hx i
    have hz : 0 ≤ total x := by unfold total; have := hx 0; have := hx 1; have := hx 2; omega
    omega

private theorem unit_total (i : Fin 3) : total (unitVec i)=1 := by
  rcases indices i with rfl|rfl|rfl <;> simp [total,unitVec]

theorem jordan_primitive : Primitive jordan := by
  refine ⟨by omega,1,by omega,fun i j => ?_⟩
  have g := lower (unitVec i) (fun k => by by_cases h : i=k <;> simp [unitVec,h]) j
  have h := unit_total i
  change 0<unitVec i j+u (unitVec i)*v j+3*total (unitVec i)
  omega

private def probe : ZMat 3 3 where
  act x i := w x*v i
  add x y i := by
    have g : w (fun i => x i+y i)=w x+w y := by unfold w; dsimp only; omega
    rw [g,Int.add_mul]

private def defect : ZMat 3 3 where
  act x i := 6*u x*v i
  add x y i := by
    have g : u (fun i => x i+y i)=u x+u y := by unfold u; dsimp only; omega
    rw [g,Int.mul_add,Int.add_mul]

private theorem u_jordan (x : Vec 3) : u (jordan x)=u x := by
  simp [u,jordan,v,total]; omega
private theorem w_jordan (x : Vec 3) : w (jordan x)=w x+6*u x := by
  simp [w,u,jordan,v,total]; omega

private theorem eigen_v (a : Int) : jordan (fun i => a*v i)=fun i => a*v i := by
  have h₀ : u (fun i => a*v i)=0 := by simp [u,v]
  have h₁ : total (fun i => a*v i)=0 := by simp [total,v]; omega
  funext i
  simp [jordan,h₀,h₁]

private theorem defect_commute (x : Vec 3) : defect (jordan x)=jordan (defect x) := by
  change (fun i => 6*u (jordan x)*v i)=jordan (fun i => 6*u x*v i)
  rw [u_jordan,eigen_v]

private theorem commutator (x : Vec 3) (i : Fin 3) :
    defect x i=probe (jordan x) i-jordan (probe x) i := by
  change 6*u x*v i = w (jordan x)*v i-jordan (fun j => w x*v j) i
  rw [w_jordan,eigen_v,Int.add_mul]
  dsimp only
  omega

/-- A positive primitive matrix can fail StableSylvester outright;
this is not simply a defect of replacing positive entries by signed ones. -/
theorem jordan_fails : ¬ StableSylvester jordan jordan := by
  intro h
  obtain ⟨n,hn⟩ := signed_of_positive jordan_primitive h probe defect commutator defect_commute
  have fixed (k : Nat) (x : Vec 3) : jordan.pow k (defect x)=defect x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Mat.pow_succ,ih]; exact eigen_v (6*u x)
  have he := hn (unitVec 0)
  rw [fixed] at he
  have g := congrFun he 0
  simp [defect,u,v,unitVec] at g

end JordanExample
end SFTDimension.BridgeSylvesterSharp
