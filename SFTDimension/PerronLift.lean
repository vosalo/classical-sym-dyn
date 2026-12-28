import SFTDimension.StableFactorInverse
import SFTDimension.AnalyticRoots

/-! Bounded cancellation in a singular polynomial presentation.
The determinant need not be a unit of the weighted analytic ring:
only its formal constant term is used for cancellation. Analytic
boundedness of its quotients comes separately from the Perron factor
and the root cancellation. -/
namespace SFTDimension.PerronLift
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [CommRing K] {d h : Nat}

def smul (p : Nat → K) (A : M K d) : M K d := fun i j => mul (A i j) p

theorem smul_comp_left (p : Nat → K) (A B : M K d) :
    compose (smul p A) B=smul p (compose A B) := by
  funext i j n
  unfold smul compose
  rw [distribute]
  apply congrArg (sum d)
  funext k
  rw [SeriesDeterminant.assoc,SeriesInverse.comm p,←SeriesDeterminant.assoc]

theorem smul_comp_right (p : Nat → K) (A B : M K d) :
    compose A (smul p B)=smul p (compose A B) := by
  funext i j n
  unfold smul compose
  rw [distribute]
  apply congrArg (sum d)
  funext k
  rw [SeriesDeterminant.assoc]

theorem smul_add (p : Nat → K) (A B : M K d) :
    smul p (add A B)=add (smul p A) (smul p B) := by
  funext i j n
  unfold smul add
  rw [left_add]

theorem scalar_cancel {p x y : Nat → K} (p0 : p 0=1)
    (e : mul x p=mul y p) : x=y := by
  let v : Nat → K := fun n => p n-unit K n
  have v0 : v 0=0 := by unfold v; simp [p0,unit]; grind
  have pv : plus v=p := by funext n; unfold plus v; grind
  have inv := inverse v0
  rw [pv] at inv
  calc x = mul x (unit K) := (mul_unit _).symm
       _ = mul x (mul p (plus (err v))) := by rw [inv]
       _ = mul (mul x p) (plus (err v)) := (SeriesDeterminant.assoc _ _ _).symm
       _ = mul (mul y p) (plus (err v)) := by rw [e]
       _ = y := by rw [SeriesDeterminant.assoc,inv,mul_unit]

theorem smul_cancel {p : Nat → K} (p0 : p 0=1) {A B : M K d}
    (e : smul p A=smul p B) : A=B := by
  funext i j
  exact scalar_cancel p0 (congrFun (congrFun e i) j)

theorem presentation_cancel {F Adj A B : M K d} {p : Nat → K}
    (p0 : p 0=1) (adj : compose Adj F=smul p I)
    (e : compose F A=compose F B) : A=B := by
  apply smul_cancel p0
  have t := congrArg (compose Adj) e
  rw [←mul_assocM,←mul_assocM,adj,smul_comp_left,smul_comp_left,left_id,left_id] at t
  exact t

/-- Adjugate identities are formal-series identities. After the singular
scalar is cancelled entry by entry in a deviation, the resulting matrix
is an exact solution of the presentation comparison. -/
theorem lift_eq {F Adj C Z : M K d} {p : Nat → K}
    (p0 : p 0=1) (adj : compose F Adj=smul p I)
    (lift : smul p Z=compose Adj (sub C F)) :
    compose F (add I Z)=C := by
  have t := congrArg (compose F) lift
  rw [smul_comp_right,←mul_assocM,adj,smul_comp_left,left_id] at t
  have hx := smul_cancel p0 t
  rw [mul_add_right,right_id,hx,add_sub]

theorem lift_unique {F Adj C X Y : M K d} {p : Nat → K}
    (p0 : p 0=1) (adj : compose Adj F=smul p I)
    (fx : compose F X=C) (fy : compose F Y=C) : X=Y :=
  presentation_cancel p0 adj (fx.trans fy.symm)

section Ordered
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
  [OrderedRing K] [DecidableLE K]
  {r : {x : K // 0≤x}}

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem add_I_deep {Z : M K d} (hd : AnalyticMatrix.Delayed h Z) :
    DeepMatrix h (add I Z) := by
  intro i j k hk
  unfold add I identity
  rw [hd i j k hk,add_zero]
  split <;> rfl

/-- Two scalar-cancelled deviations, in opposite directions, already
form a genuine bounded two-sided series unit. No smallness assumption
on either deviation is necessary. -/
theorem lift_unit {F X Adj A' Z W : M K (d+1)} {p : Nat → K}
    (p0 : p 0=1) (Fadj : compose F Adj=smul p I) (adjF : compose Adj F=smul p I)
    (Xadj : compose X A'=smul p I) (adjX : compose A' X=smul p I)
    (L : Unit K (d+1) r)
    (fwd : smul p Z=compose Adj (sub (compose L.f X) F))
    (bwd : smul p W=compose A' (sub (compose L.g F) X))
    {B C : K} (bp : 0≤B) (cp : 0≤C)
    (bz : NormBound r.val B Z) (cw : NormBound r.val C W)
    (df : DeepMatrix 1 F)
    (dt : det F=p) (ds : det X=p)
    (hd : 0<h) (hl : DeepSL h L)
    (hz : AnalyticMatrix.Delayed h Z) (hw : AnalyticMatrix.Delayed h W) :
    ∃ R : Unit K (d+1) r, R.f=add I Z ∧ R.g=add I W ∧
      compose F R.f=compose L.f X ∧ DeepSL h R ∧ DeepMatrix h R.g := by
  have f := lift_eq p0 Fadj fwd
  have g := lift_eq p0 Xadj bwd
  have l : compose (add I W) (add I Z)=I := by
    apply presentation_cancel p0 adjX
    rw [←mul_assocM,g,mul_assocM,f,←mul_assocM,L.left,left_id,right_id]
  have q : compose (add I Z) (add I W)=I := by
    apply presentation_cancel p0 adjF
    rw [←mul_assocM,f,mul_assocM,g,←mul_assocM,L.right,left_id,right_id]
  let R : Unit K (d+1) r := {
    f := add I Z
    g := add I W
    left := l
    right := q
    bounded := ⟨1+B+C,by grind,
       norm_mono (norm_add r.property (norm_I _) bz) (by grind),
       norm_mono (norm_add r.property (norm_I _) cw) (by grind)⟩ }
  have rd : DeepMatrix h R.f := add_I_deep hz
  have deteq : mul (det F) (det R.f)=mul (det L.f) (det X) := by
    rw [←deep_mul df (by omega),←deep_mul hl.1 hd]
    exact congrArg det f
  rw [dt,ds,hl.2,unit_mul,SeriesInverse.comm p] at deteq
  have de : mul (det R.f) p=mul (unit K) p := by simpa only [unit_mul] using deteq
  exact ⟨R,rfl,rfl,f,⟨rd,scalar_cancel p0 de⟩,add_I_deep hw⟩

end Ordered
section Field
variable {L : Type} [Field L] [LE L] [LT L] [IsLinearOrder L]
  [LawfulOrderLT L] [OrderedRing L] [DecidableLE L]
  {r : {x : L // 0≤x}} {ρ : L}
open StableFactorInverse

def fromLists (P : Fin d → Fin d → List L) : M L d :=
  fun i j => PerronDivision.coeff (P i j)

/-- Division by a normalized determinant with a unique simple Perron
factor has a common row-mass bound, independent of polynomial degrees
and the selected positive delay. The numerator root condition is
essential. -/
theorem matrix_quotient_uniform (arch : Arch L) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → L} (factor : StableFactorization r.val f) :
    ∃ C : L, 0≤C ∧
      ∀ (h : Nat) (P : Fin d → Fin d → List L) (_hh : 0<h),
        (∀ i j, PerronDivision.eval ρ (P i j)=0) →
        AnalyticMatrix.Delayed h (fromLists P) →
        ∃ Z : M L d, smul (normalized ρ f) Z=fromLists P ∧
          AnalyticMatrix.Delayed h Z ∧
          ∀ b, 0≤b → NormBound r.val b (fromLists P) → NormBound r.val (C*b) Z := by
  obtain ⟨B,bp,H⟩ := normalized_quotient_uniform arch hp (by grind : ρ≤r.val) factor
  obtain ⟨J,hJ⟩ := arch.unbounded (r.val-ρ) (by grind) B
  have jp : 0≤(J:L) := OrderedRing.natCast_nonneg
  have dp : 0≤(d:L) := OrderedRing.natCast_nonneg
  refine ⟨(d:L)*(J:L),OrderedRing.mul_nonneg dp jp,?_⟩
  intro h P hh roots late
  have exist (i j : Fin d) := H (P i j) (roots i j) hh (late i j)
  let Z : M L d := fun i j => Classical.choose (exist i j)
  have Zs i j := Classical.choose_spec (exist i j)
  refine ⟨Z,?_,fun i j=> (Zs i j).2.1,?_⟩
  · funext i j
    unfold fromLists smul Z
    rw [SeriesInverse.comm]
    exact (Zs i j).1
  · intro b bn nb
    have entry (n : Nat) (i j : Fin d) : mass r.val (Z i j) n≤(J:L)*b := by
      have pn : PerronDivision.norm r.val (P i j)≤b := by
        rw [←norm_mass_len]
        exact AnalyticRoots.norm_entry nb (P i j).length i j
      have e := (Zs i j).2.2 n
      have g := OrderedRing.mul_le_mul_of_nonneg_right pn bp
      have l := OrderedRing.mul_le_mul_of_nonneg_left (show B≤(J:L)*(r.val-ρ) by grind) bn
      apply Classical.byContradiction
      intro bad
      have t := OrderedRing.mul_lt_mul_of_pos_left
        (show (J:L)*b<mass r.val (Z i j) n by grind) (show 0<r.val-ρ by grind)
      grind
    have en := entry_to_row (A:=Z) (r:=r.val) (b:=(J:L)*b) entry
    simpa only [mul_assoc] using en

end Field
end SFTDimension.PerronLift
