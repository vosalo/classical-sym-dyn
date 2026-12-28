import SFTDimension.PerronPathJoin
import SFTDimension.PerronHomotopy

/-! One inert identity coordinate for the polynomial Perron homotopy.
Spectral data, exact comparison, size estimates and path continuity all
transfer to the enlarged presentation. -/
namespace SFTDimension.PerronAppend
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open AnalyticStableTrack AnalyticSpare PolynomialEval PerronPathLift AnalyticJointError
open IntegralRounding (sum sum_zero sum_pick magnitude)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

theorem skip_append_cast (i : Fin (d+1)) (j : Fin d) :
    skip i.castSucc j.castSucc=(skip i j).castSucc := by
  unfold skip
  by_cases q : j.val<i.val
  · simp [q]
  · simp only [Fin.val_castSucc,q,if_false]
    exact Fin.ext rfl

theorem skip_append_last (i : Fin (d+1)) :
    skip i.castSucc (Fin.last d)=Fin.last (d+1) := by
  unfold skip
  rw [if_neg (by simp; omega)]
  exact Fin.ext rfl

theorem minor_append (A : M K (d+1)) (i : Fin (d+1)) :
    minor (appendSlot A) i.castSucc=appendSlot (minor A i) := by
  funext j k n
  cases j using Fin.lastCases <;> cases k using Fin.lastCases
  · unfold minor
    rw [skip_append_last,show (Fin.last d).succ=Fin.last (d+1) from Fin.ext rfl,appendSlot_ll,appendSlot_ll]
  · rename_i k
    unfold minor
    rw [skip_append_last,show k.castSucc.succ=k.succ.castSucc from Fin.ext rfl,appendSlot_lc,appendSlot_lc]
  · rename_i j
    unfold minor
    rw [skip_append_cast,show (Fin.last d).succ=Fin.last (d+1) from Fin.ext rfl,appendSlot_cl,appendSlot_cl]
  · rename_i j k
    unfold minor
    rw [skip_append_cast,show k.castSucc.succ=k.succ.castSucc from Fin.ext rfl,appendSlot_cc,appendSlot_cc]

theorem append_det (A : M K d) : det (appendSlot A)=det A := by
  induction d with
  | zero =>
    have eq : appendSlot A=(I : M K 1) := by
      funext i j n
      have ei : i=Fin.last 0 := Fin.ext (by omega)
      have ej : j=Fin.last 0 := Fin.ext (by omega)
      subst i; subst j
      rw [appendSlot_ll]
      unfold I identity; rw [if_pos rfl]
    rw [eq,det_I]
    rfl
  | succ d ih =>
    funext n
    change lap (fun i=>appendSlot A i 0) (fun i=>det (minor (appendSlot A) i)) n=
      lap (fun i=>A i 0) (fun i=>det (minor A i)) n
    unfold lap
    rw [sum]
    have e : (0 : Fin (d+2))=(0 : Fin (d+1)).castSucc := Fin.ext rfl
    have x : signed (Fin.last (d+1)).val (mul (appendSlot A (Fin.last (d+1)) 0)
        (det (minor (appendSlot A) (Fin.last (d+1)))) n)=0 := by
      rw [e,appendSlot_lc,zero_left]
      unfold signed; split <;> grind
    rw [x,add_zero]
    apply congrArg (sum (d+1)); funext i
    rw [e]
    dsimp only
    rw [appendSlot_cc,minor_append,ih]
    rfl

theorem append_deep {A : M K d} (a : DeepMatrix h A) : DeepMatrix h (appendSlot A) := by
  intro i j n hn
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · rw [appendSlot_ll,if_pos rfl]
  · rename_i j
    rw [appendSlot_lc,if_neg (Ne.symm (cast_ne_last j))]
  · rename_i i
    rw [appendSlot_cl,if_neg (cast_ne_last i)]
  · rename_i i j
    rw [appendSlot_cc,a i j n hn]
    simp [Fin.castSucc_inj]

theorem append_deepSL {u : Unit K (d+1) r} (a : DeepSL h u) : DeepSL h (appendUnit u) :=
  ⟨append_deep a.1,(append_det u.f).trans a.2⟩

theorem append_poly {A : M K d} (a : Polynomial A) : Polynomial (appendSlot A) := by
  obtain ⟨N,hN⟩ := a
  refine ⟨N+1,fun i j n hn=>?_⟩
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · rw [appendSlot_ll,unit,if_neg (by omega)]
  · rw [appendSlot_lc]
  · rw [appendSlot_cl]
  · rw [appendSlot_cc]; exact hN _ _ _ (by omega)

def rowPad (w : Fin d → K) : Fin (d+1) → K := Fin.lastCases 0 w

def evalPad (V : Fin d → Fin d → K) : Fin (d+1) → Fin (d+1) → K :=
  Fin.lastCases (Fin.lastCases 1 (fun _=>0)) (fun i=>Fin.lastCases 0 (V i))

@[simp] theorem evalPad_cc (V : Fin d → Fin d → K) (i j : Fin d) :
    evalPad V i.castSucc j.castSucc=V i j := by simp [evalPad]
@[simp] theorem evalPad_cl (V : Fin d → Fin d → K) (i : Fin d) :
    evalPad V i.castSucc (Fin.last d)=0 := by simp [evalPad]
@[simp] theorem evalPad_lc (V : Fin d → Fin d → K) (i : Fin d) :
    evalPad V (Fin.last d) i.castSucc=0 := by simp [evalPad]
@[simp] theorem evalPad_ll (V : Fin d → Fin d → K) :
    evalPad V (Fin.last d) (Fin.last d)=1 := by simp [evalPad]
@[simp] theorem rowPad_c (w : Fin d → K) (i : Fin d) : rowPad w i.castSucc=w i := by simp [rowPad]
@[simp] theorem rowPad_l (w : Fin d → K) : rowPad w (Fin.last d)=0 := by simp [rowPad]

theorem append_eval {A : M K d} {V : Fin d → Fin d → K} (a : MatrixEval ρ A V) :
    MatrixEval ρ (appendSlot A) (evalPad V) := by
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · rw [appendSlot_ll,evalPad_ll]; exact Eval.one
  · rw [appendSlot_lc,evalPad_lc]; exact Eval.zero
  · rw [appendSlot_cl,evalPad_cl]; exact Eval.zero
  · rw [appendSlot_cc,evalPad_cc]; exact a _ _

theorem append_fix (u : Unit K d r) : FixSlot (appendUnit u) (Fin.last d) := by
  intro i
  cases i using Fin.lastCases
  · change appendSlot u.f _ _=I _ _ ∧ appendSlot u.f _ _=I _ _ ∧
      appendSlot u.g _ _=I _ _ ∧ appendSlot u.g _ _=I _ _
    rw [appendSlot_ll,appendSlot_ll]; unfold I identity; simp
  · rename_i i
    change appendSlot u.f _ _=I _ _ ∧ appendSlot u.f _ _=I _ _ ∧
      appendSlot u.g _ _=I _ _ ∧ appendSlot u.g _ _=I _ _
    rw [appendSlot_cl,appendSlot_lc,appendSlot_cl,appendSlot_lc]
    unfold I identity; simp [cast_ne_last i,Ne.symm (cast_ne_last i)]

theorem rowPad_mul (w : Fin d → K) (V : Fin d → Fin d → K) :
    PerronDivision.rowMul (rowPad w) (evalPad V)=rowPad (PerronDivision.rowMul w V) := by
  funext j
  unfold PerronDivision.rowMul
  rw [sum]
  cases j using Fin.lastCases
  · simp only [rowPad_c,rowPad_l,evalPad_cl,evalPad_ll,mul_zero,zero_mul,add_zero]
    exact sum_zero _ (fun _=>rfl)
  · simp only [rowPad_c,rowPad_l,evalPad_cc,evalPad_lc,mul_zero,add_zero]

theorem rowPad_zero : rowPad (fun _ : Fin d=>(0:K))=(fun _=>0) := by
  funext i; cases i using Fin.lastCases <;> simp

theorem rowPad_scale (w : Fin d → K) (a : K) : rowPad (fun i=>a*w i)=(fun i=>a*rowPad w i) := by
  funext i; cases i using Fin.lastCases <;> simp [mul_zero]

theorem append_span {V : Fin d → Fin d → K} {w : Fin d → K}
    (span : ∀ z, PerronDivision.rowMul z V=(fun _=>0) → ∃ a : K,z=(fun j=>a*w j)) :
    ∀ z, PerronDivision.rowMul z (evalPad V)=(fun _=>0) → ∃ a : K,z=(fun j=>a*rowPad w j) := by
  intro z hz
  have q := congrFun hz (Fin.last d)
  unfold PerronDivision.rowMul at q
  rw [sum] at q
  simp only [evalPad_cl,evalPad_ll,mul_zero,mul_one] at q
  rw [sum_zero _ (fun _=>rfl)] at q
  simp only [AddCommMonoid.zero_add] at q
  have p : z=rowPad (fun i=>z i.castSucc) := by
    funext j; cases j using Fin.lastCases <;> simp [q]
  rw [p,rowPad_mul] at hz
  have znull : PerronDivision.rowMul (fun i=>z i.castSucc) V=(fun _=>0) := by
    funext j
    have t := congrFun hz j.castSucc
    rwa [rowPad_c] at t
  obtain ⟨a,ha⟩ := span _ znull
  refine ⟨a,?_⟩
  calc
    z = rowPad (fun i=>z i.castSucc) := p
    _ = rowPad (fun i=>a*w i) := congrArg rowPad ha
    _ = (fun j=>a*rowPad w j) := rowPad_scale w a

theorem append_abs {L : K → Unit K d r} (un : UniformAbs L) :
    UniformAbs (fun s=>appendUnit (L s)) := by
  constructor
  · obtain ⟨B,bp,bd⟩ := un.bounded
    exact ⟨B+1,by grind,fun s hs=>⟨appendSlot_norm (by grind) (norm_mono (bd s hs).1 (by grind)),
      appendSlot_norm (by grind) (norm_mono (bd s hs).2 (by grind))⟩⟩
  · intro ε ep
    obtain ⟨η,ηp,mod⟩ := un.uniform ε ep
    exact ⟨η,ηp,fun s t hs ht st=>⟨appendSlot_sub_norm (by grind) (mod s t hs ht st).1,
      appendSlot_sub_norm (by grind) (mod s t hs ht st).2⟩⟩

theorem append_pres (F : M K d) (x y : Unit K d r) :
    presentation (appendSlot F) (appendUnit x) (appendUnit y)=appendSlot (presentation F x y) := by
  unfold presentation
  change compose (appendSlot x.f) (compose (appendSlot F) (appendSlot y.g))=
      appendSlot (compose x.f (compose F y.g))
  simp only [appendSlot_compose]

#print axioms append_det
#print axioms append_span
#print axioms append_abs
end SFTDimension.PerronAppend
