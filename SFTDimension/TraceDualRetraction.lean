import SFTDimension.OrderGraphNormalization
import SFTDimension.PerronDivision

/-! 26 December 2026.
Finite operator form of the trace-dual retraction. The actual algebra
certificate supplies the three equations in DualData, so no tensor
products or algebra classification are needed by the graph proof.
-/
namespace SFTDimension.TraceDualRetraction
open Lean.Grind Semiring Std
open OrderGraph.Normalization
open IntegralRounding (sum sum_add)
abbrev Vec (n : Nat) := V Rat (Fin n)
variable {n m q : Nat}

def vSum (f : Fin m → Vec n) : Vec n :=
  fun i => sum m (fun j => f j i)

private theorem vSum_zero (f : Fin 0 → Vec n) :
    vSum f = zero := rfl
private theorem vSum_succ (f : Fin (m+1) → Vec n) :
    vSum f = plus (vSum (fun j => f j.castSucc)) (f (Fin.last m)) := rfl

theorem linear_vSum {F : Vec n → Vec n} (h : Linear F)
    (f : Fin m → Vec n) : F (vSum f) = vSum (fun j => F (f j)) := by
  induction m with
  | zero => rw [vSum_zero,vSum_zero,h.zero]
  | succ m ih => rw [vSum_succ,h.add,ih,vSum_succ]

theorem space_vSum {W : Vec n → Prop} (h : Space W)
    (f : Fin m → Vec n) (hf : ∀ j, W (f j)) :
    W (vSum f) := by
  induction m with
  | zero => rw [vSum_zero]; exact h.zero
  | succ m ih =>
    rw [vSum_succ]
    exact h.add (ih _ (fun j => hf j.castSucc)) (hf (Fin.last m))

theorem vSum_add (f g : Fin m → Vec n) :
    vSum (fun j => plus (f j) (g j)) = plus (vSum f) (vSum g) := by
  funext i
  exact sum_add _ _

theorem vSum_scale (a : Rat) (f : Fin m → Vec n) :
    vSum (fun j => scale a (f j)) = scale a (vSum f) := by
  induction m with
  | zero => funext i; simp [vSum,sum,scale]
  | succ m ih =>
    rw [vSum_succ,ih,vSum_succ]
    funext i; simp only [scale,plus]; grind

theorem vSum_swap (f : Fin m → Fin q → Vec n) :
    vSum (fun i => vSum (f i)) =
      vSum (fun j => vSum (fun i => f i j)) := by
  funext x
  exact PerronDivision.sum_swap m q (fun i j => f i j x)

/-- R_i(v)=v*b_i, D_i(v)=v*d_i in a right module.  coeff k j i
is the j-th coordinate of b_k*b_i. Two algebra identities and
the action law imply the three displayed vector identities.
They may also be checked on the actual finite coordinate basis. -/
structure DualData (n m : Nat) where
  R : Fin m → Vec n → Vec n
  D : Fin m → Vec n → Vec n
  coeff : Fin m → Fin m → Fin m → Rat
  rlin : ∀ i, Linear (R i)
  dlin : ∀ i, Linear (D i)
  expand : ∀ k i v, R i (R k v) =
    vSum (fun j => scale (coeff k j i) (R j v))
  balance : ∀ k j v, R k (D j v) =
    vSum (fun i => scale (coeff k j i) (D i v))
  unit : ∀ v, vSum (fun i => D i (R i v)) = v

namespace DualData
variable (S : DualData n m)

def average (P : Vec n → Vec n) (v : Vec n) : Vec n :=
  vSum (fun i => S.D i (P (S.R i v)))

theorem linear {P : Vec n → Vec n} (hp : Linear P) :
    Linear (S.average P) := by
  constructor
  · intro x y
    unfold average
    calc
      vSum (fun i => S.D i (P (S.R i (plus x y)))) =
          vSum (fun i => plus (S.D i (P (S.R i x)))
            (S.D i (P (S.R i y)))) := by
        apply congrArg vSum
        funext i
        rw [(S.rlin i).add,hp.add,(S.dlin i).add]
      _ = _ := vSum_add _ _
  · intro a x
    unfold average
    calc
      vSum (fun i => S.D i (P (S.R i (scale a x)))) =
          vSum (fun i => scale a (S.D i (P (S.R i x)))) := by
        apply congrArg vSum
        funext i
        rw [(S.rlin i).mul,hp.mul,(S.dlin i).mul]
      _ = _ := vSum_scale _ _

theorem image {P : Vec n → Vec n} {W : Vec n → Prop}
    (hw : Space W) (hP : ∀ v, W (P v))
    (hD : ∀ i v, W v → W (S.D i v)) (v : Vec n) :
    W (S.average P v) :=
  space_vSum hw _ (fun i => hD i _ (hP _))

theorem fix {P : Vec n → Vec n} {W : Vec n → Prop}
    (hP : ∀ v, W v → P v = v)
    (hR : ∀ i v, W v → W (S.R i v)) {v : Vec n} (hv : W v) :
    S.average P v = v := by
  unfold average
  have t : (fun i => S.D i (P (S.R i v))) =
      (fun i => S.D i (S.R i v)) := by
    funext i
    rw [hP _ (hR i v hv)]
  rw [t,S.unit]

theorem commute {P : Vec n → Vec n} (hp : Linear P)
    (k : Fin m) (v : Vec n) :
    S.average P (S.R k v) = S.R k (S.average P v) := by
  unfold average
  calc
    vSum (fun i => S.D i (P (S.R i (S.R k v)))) =
        vSum (fun i => vSum (fun j =>
          scale (S.coeff k j i) (S.D i (P (S.R j v))))) := by
      apply congrArg vSum
      funext i
      rw [S.expand,linear_vSum hp]
      simp only [hp.mul]
      rw [linear_vSum (S.dlin i)]
      simp only [(S.dlin i).mul]
    _ = vSum (fun j => vSum (fun i =>
          scale (S.coeff k j i) (S.D i (P (S.R j v))))) :=
      vSum_swap _
    _ = vSum (fun j => S.R k (S.D j (P (S.R j v)))) := by
      apply congrArg vSum
      funext j
      exact (S.balance k j _).symm
    _ = S.R k (vSum (fun j => S.D j (P (S.R j v)))) :=
      (linear_vSum (S.rlin k) _).symm

/-- This is the exact graph input: linearity, image, fixed points and
commutation with all listed action operators. The retraction P
may initially be only rational-linear, not module-linear. -/
theorem retraction {P : Vec n → Vec n} (hp : Linear P)
    {W : Vec n → Prop} (hw : Space W)
    (hP : ∀ v, W (P v)) (hfix : ∀ v, W v → P v = v)
    (hR : ∀ i v, W v → W (S.R i v))
    (hD : ∀ i v, W v → W (S.D i v)) :
    Linear (S.average P) ∧ (∀ v, W (S.average P v)) ∧
    (∀ v, W v → S.average P v = v) ∧
    (∀ k v, S.average P (S.R k v) = S.R k (S.average P v)) :=
  ⟨S.linear hp,S.image hw hP hD,fun _ hv => S.fix hfix hR hv,S.commute hp⟩
end DualData

#print axioms DualData.retraction
end SFTDimension.TraceDualRetraction
