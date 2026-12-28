import SFTDimension.MarkedScalarRange
import SFTDimension.ReturnWidthDecision

/-! Effective positive padding for one prescribed shift equivalence.
The enumeration is justified by realization, never by a lag oracle. -/
namespace SFTDimension.PairedProduct
open ReturnWidth ArithMixReduce Bipartite
variable {d e n H b : Nat} {A : Mat d d} {B : Mat e e} {P : Mat d e} {Q : Mat e d}

private def eqMat (R S : Mat d e) : Decidable (R=S) :=
  if h : ∀ i j, mult R i j = mult S i j then
    isTrue (Mat.ext (funext (Mat.by_rows (fun i => funext (fun j => by
      rw [← mult_cast,← mult_cast,h])))))
  else isFalse (fun eq => h (by rw [eq]; intros; rfl))
local instance : DecidableEq (Mat d e) := eqMat

def base {d e : Nat} (A : Mat d d) (B : Mat e e) (P : Mat d e) (Q : Mat e d) (n : Nat) : Bool := by
  by_cases h : d=e
  · subst e
    exact decide ((A=B ∧ P=Mat.id d ∧ Q=Mat.id d ∧ n=0) ∨ (SE A B P Q 1 ∧ n=1))
  · exact decide (SE A B P Q 1 ∧ n=1)

theorem base_sound (h : base A B P Q n = true) : PairedProduct A B P Q n := by
  by_cases eq : d=e
  · subst e
    simp [base] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨se,rfl⟩
    · exact .nil _
    · exact .edge se
  · simp [base,eq] at h
    exact h.2.symm ▸ edge h.1

def tree (b : Nat) : Nat → {d e : Nat} → Mat d d → Mat e e → Mat d e → Mat e d → Nat → Bool
  | 0,_,_,A,B,P,Q,n => base A B P Q n
  | h+1,d,e,A,B,P,Q,n => base A B P Q n ||
    (List.range (b+1)).any fun r =>
    (mats b r r).any fun C =>
    (mats b d r).any fun X =>
    (mats b r d).any fun Y =>
    (mats b r e).any fun Z =>
    (mats b e r).any fun W =>
    (List.range (n+1)).any fun j =>
      decide (X.thenM Z=P ∧ W.thenM Y=Q) &&
        (tree b h A C X Y j && tree b h C B Z W (n-j))

theorem sound (h : tree b H A B P Q n = true) : PairedProduct A B P Q n := by
  induction H generalizing d e n with
  | zero => exact base_sound h
  | succ H ih =>
    simp only [tree,Bool.or_eq_true,List.any_eq_true,List.mem_range,
      Bool.and_eq_true,decide_eq_true_iff] at h
    rcases h with z|⟨r,_,C,_,X,_,Y,_,Z,_,W,_,j,hj,⟨rfl,rfl⟩,l,t⟩
    · exact base_sound z
    · have p := (ih l).append (ih t)
      rwa [Nat.add_sub_of_le (by omega)] at p

private theorem list_cap (P : Mat d e) (h : cap P ≤ b) : P ∈ mats b d e :=
  listed P (fun i j => Nat.le_trans (le_cap P i j) h)

theorem complete (p : PairedProduct A B P Q n) :
    ∃ c, ∀ b H, c ≤ b → c ≤ H → tree b H A B P Q n = true := by
  induction p with
  | nil A =>
    refine ⟨0,fun b H _ _ => ?_⟩
    cases H <;> simp [tree,base]
  | @edge d e A B P Q h =>
    refine ⟨0,fun b H _ _ => ?_⟩
    have z : base A B P Q 1 = true := by
      by_cases eq : d=e
      · subst e; simp [base,h]
      · simp [base,eq,h]
    cases H <;> simp [tree,z]
  | @append d r e A C B X Y Z W m n _ _ ih jh =>
    obtain ⟨u,l⟩ := ih
    obtain ⟨v,t⟩ := jh
    refine ⟨u+v+r+cap C+cap X+cap Y+cap Z+cap W+1,fun b H hb hh => ?_⟩
    cases H with
    | zero => omega
    | succ H =>
      simp only [tree,Bool.or_eq_true,List.any_eq_true,List.mem_range,
        Bool.and_eq_true,decide_eq_true_iff]
      exact .inr ⟨r,by omega,C,list_cap C (by omega),X,list_cap X (by omega),
        Y,list_cap Y (by omega),Z,list_cap Z (by omega),W,list_cap W (by omega),
        m,by omega,⟨rfl,rfl⟩,l b H (by omega) (by omega),by
          rw [show m+n-m=n by omega];exact t b H (by omega) (by omega)⟩

def stage (A : Mat d d) (B : Mat e e) (P : Mat d e) (Q : Mat e d) (n b : Nat) : Bool :=
  (List.range (b+1)).any fun t =>
    tree b b A B (P.thenM (B.pow t)) (Q.thenM (A.pow t)) (n+t+t)

theorem propagate {i j : Nat} (yes : stage A B P Q n b = true) (hi : b≤i) (hj : b≤j) :
    PairedProduct A B (P.thenM (B.pow i)) (Q.thenM (A.pow j)) (n+i+j) := by
  obtain ⟨t,tm,h⟩ := List.any_eq_true.mp yes
  have ht := List.mem_range.mp tm
  have z := ((sound h).padR (i-t)).padL (j-t)
  have a : (P.thenM (B.pow t)).thenM (B.pow (i-t)) = P.thenM (B.pow i) := by
    apply Mat.ext
    funext x
    exact (B.pow_add t (i-t) (P x)).symm.trans (by rw [Nat.add_sub_of_le (by omega)];rfl)
  have c : (Q.thenM (A.pow t)).thenM (A.pow (j-t)) = Q.thenM (A.pow j) := by
    apply Mat.ext
    funext x
    exact (A.pow_add t (j-t) (Q x)).symm.trans (by rw [Nat.add_sub_of_le (by omega)];rfl)
  rw [a,c,show n+t+t+(i-t)+(j-t)=n+i+j by omega] at z
  exact z

variable {k l : Nat}
theorem termination (h : SE A B P Q (k+l)) (p : Path A B h.iso.act) :
    ∃ b, stage A B P Q (k+l) b = true := by
  obtain ⟨N,z⟩ := (eventual h).mp p
  obtain ⟨c,w⟩ := complete (z N N (Nat.le_refl _) (Nat.le_refl _))
  exact ⟨max c N,List.any_eq_true.mpr ⟨N,List.mem_range.mpr (by omega),
    w _ _ (by omega) (by omega)⟩⟩

/-- Only finite matrices and natural numbers survive proof erasure.
None means the given map cannot be realized. -/
def threshold (A : Mat d d) (B : Mat e e) (P : Mat d e) (Q : Mat e d) (k l : Nat)
    (ok : Signed.Effective.screen A B P Q k l = some true →
      ∃ b, stage A B P Q (k+l) b = true) : Option Nat :=
  if p : Signed.Effective.screen A B P Q k l = some true then
    some (MinimalRules.least (stage A B P Q (k+l)) (ok p) 0 (by intros;omega)).val
  else none

open Lean.Grind Semiring Std AnalyticMatrix PerronRawFactors PreparedActualExistence
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable (arch : Arch K) (compact : ConeAttainment K) (factor : FiniteFactorization K)
include arch compact factor in
theorem supply (pa : Primitive A) (pb : Primitive B) :
    Signed.Effective.screen A B P Q k l = some true →
      ∃ b, stage A B P Q (k+l) b = true := by
  intro yes
  obtain ⟨h,F,eq⟩ := (screen_realization arch compact factor pa pb P Q k l).mp yes
  exact termination h ((realizes_iff_path h.iso).mp ⟨F,eq⟩)

theorem threshold_spec (pa : Primitive A) (pb : Primitive B) (h : SE A B P Q (k+l))
    (ok : Signed.Effective.screen A B P Q k l = some true →
      ∃ b, stage A B P Q (k+l) b = true) :
    match threshold A B P Q k l ok with
    | none => ¬ Path A B h.iso.act
    | some b => ∀ i j, b≤i → b≤j →
        PairedProduct A B (P.thenM (B.pow i)) (Q.thenM (A.pow j)) (k+l+i+j) := by
  unfold threshold
  by_cases p : Signed.Effective.screen A B P Q k l = some true
  · rw [dif_pos p]
    exact fun _ _ hi hj => propagate (MinimalRules.least (stage A B P Q (k+l)) (ok p) 0 (by intros;omega)).property.1 hi hj
  · rw [dif_neg p]
    intro hit
    exact p ((Signed.Effective.accepts pa pb).mpr ⟨h,Signed.necessity _ _ h.iso hit⟩)

#print axioms sound
#print axioms complete
#print axioms termination
#print axioms supply
#print axioms threshold_spec
end SFTDimension.PairedProduct
