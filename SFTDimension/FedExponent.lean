import SFTDimension.FedClass

/-! Effective detection of finite exponent of the cokernel of P^m - I.
The first test quantifies the exponent and all its witnesses simultaneously.
The second stage extracts the least positive choice only after a positive test. -/
namespace SFTDimension.CycleFire
open Bridge Bipartite LoopTransfer

variable {d m q : Nat} {P : Mat d d}

def scaleId (d q : Nat) : Mat d d where
  act x i := (q : Int) * x i
  add _ _ _ := Int.mul_add _ _ _
  pos _ h i := Int.mul_nonneg (Int.natCast_nonneg _) (h i)

def SquareBound (P : Mat d d) (m q : Nat) : Prop :=
  ∃ U V : Mat d d, plus ((P.pow m).thenM U) V =
    plus (plus U ((P.pow m).thenM V)) (scaleId d q)

private abbrev SqIdx (d : Nat) := Option (Bool × IJ d d)
private def sqVal (x : SqIdx d → Nat) (b : Bool) : Mat d d :=
  Signed.matrix fun i j => x (some (b,i,j))

private theorem sqSum (x y : SqIdx d → Nat) (b : Bool) :
    sqVal (fun i => x i + y i) b = plus (sqVal x b) (sqVal y b) := by
  apply Signed.mat_ext
  intro i j
  change _ = atPos _ (i,j)
  rw [read]
  simp only [atPos,sqVal,Signed.mult_matrix]

private def sqLine (A : Mat d d) (x : SqIdx d → Nat) (j : IJ d d) : Int :=
  let U := sqVal x true
  let V := sqVal x false
  let u := unitVec j.1
  (A.thenM U) u j.2 + V u j.2 - U u j.2 - (A.thenM V) u j.2 - (x none : Int) * u j.2

private theorem sqAdd (A : Mat d d) (x y : SqIdx d → Nat) (j : IJ d d) :
    sqLine A (fun i => x i + y i) j = sqLine A x j + sqLine A y j := by
  simp only [sqLine,sqSum,plus,Mat.thenM,Int.natCast_add,Int.add_mul]
  omega

def finiteExponent (P : Mat d d) (m : Nat) :=
  LoopBinary.check (none :: ([true,false].flatMap fun b =>
    (indices d d).map fun i => some (b,i))) (indices d d) (sqLine (P.pow m))
    (fun j => unitVec j.1 j.2)

theorem finiteExponent_iff :
    finiteExponent P m = true ↔ ∃ q, 0 < q ∧ SquareBound P m q := by
  rw [finiteExponent,LoopBinary.check_iff _ _ _ _ _ mem_indices (sqAdd _)]
  · constructor
    · rintro ⟨x,u⟩
      refine ⟨x none+1,Nat.succ_pos _,sqVal x true,sqVal x false,
        Mat.ext (funext (Mat.by_rows ?_))⟩
      intro i
      funext j
      have h := u (i,j)
      simp only [sqLine,plus,scaleId,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] at h ⊢
      omega
    · rintro ⟨_|q,p,U,V,h⟩
      · contradiction
      let x : SqIdx d → Nat := fun t => match t with
        | none => q
        | some (b,i,j) => mult (if b then U else V) i j
      have a : sqVal x true = U := Signed.mat_ext fun i j => Signed.mult_matrix _ i j
      have b : sqVal x false = V := Signed.mat_ext fun i j => Signed.mult_matrix _ i j
      refine ⟨x,fun j => ?_⟩
      have g := congrArg (fun M => M (unitVec j.1) j.2) h
      simp only [sqLine,a,b,show x none = q from rfl,plus,scaleId,Int.natCast_succ,
        Int.add_mul,Int.one_mul] at g ⊢
      omega
  · intro j
    cases j with
    | none => simp
    | some t =>
      exact List.mem_cons_of_mem none (List.mem_flatMap.mpr ⟨t.1,by cases t.1 <;> simp,
        List.mem_map.mpr ⟨t.2,mem_indices _,rfl⟩⟩)

def squareTest (P : Mat d d) (m q : Nat) :=
  decide (0 < q) && sameTest (P.pow m) (Mat.id d) (zero d d) (scaleId d q)

theorem squareTest_iff : squareTest P m q = true ↔ 0 < q ∧ SquareBound P m q := by
  rw [squareTest,Bool.and_eq_true,decide_eq_true_eq,sameTest_iff]
  apply and_congr_right
  intro _
  unfold Same SquareBound
  apply exists_congr
  intro U
  apply exists_congr
  intro V
  simp only [Balance,times_id,zero_left]
  constructor <;> intro h <;> apply Mat.ext <;> funext x j <;>
    have s := congrArg (fun M => M x j) h <;> simp only [plus] at s ⊢ <;> omega

private theorem exists_sq (h : finiteExponent P m = true) :
    ∃ q, squareTest P m q = true := by
  obtain ⟨q,a⟩ := finiteExponent_iff.mp h
  exact ⟨q,squareTest_iff.mpr a⟩

def exponent (P : Mat d d) (m : Nat) : Option Nat :=
  if h : finiteExponent P m = true then
    some (MinimalRules.least (squareTest P m) (exists_sq h) 0 (by intros; omega)).val
  else none

theorem exponent_none : exponent P m = none ↔ ¬ ∃ q, 0 < q ∧ SquareBound P m q := by
  rw [←finiteExponent_iff,exponent]
  split <;> simp_all

theorem exponent_sound (h : exponent P m = some q) : 0 < q ∧ SquareBound P m q := by
  unfold exponent at h
  split at h
  next b =>
    cases Option.some.inj h
    exact squareTest_iff.mp (MinimalRules.least (squareTest P m) (exists_sq b) 0
      (by intros; omega)).property.1
  next => contradiction

theorem exponent_le (h : exponent P m = some q) {t : Nat} (ht : 0 < t) (u : SquareBound P m t) :
    q ≤ t := by
  unfold exponent at h
  split at h
  next b =>
    cases Option.some.inj h
    exact Nat.le_of_not_gt fun lt => (MinimalRules.least (squareTest P m) (exists_sq b) 0
      (by intros; omega)).property.2 t lt (squareTest_iff.mpr ⟨ht,u⟩)
  next => contradiction

#print axioms exponent
#print axioms exponent_none
#print axioms exponent_sound
#print axioms exponent_le
end SFTDimension.CycleFire
