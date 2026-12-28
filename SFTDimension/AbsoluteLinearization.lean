import SFTDimension.AbsolutePolynomialBridge
import SFTDimension.NilFlag
import SFTDimension.HubChartSplit

/-!
# Integral Higman linearization of normalized polynomial matrices

Every normalized polynomial matrix with a polynomial inverse reduces,
by explicitly specified rectangular block shears and identity padding,
to the linear matrix of an integral nilpotent. No determinant-one
absolute generation theorem is used here. Padding is not cancellation.
-/
namespace SFTDimension.AbsoluteLinearization
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison SeriesAdjugate AnalyticSpareBounds
open IntegralRounding (sum sum_zero sum_pick)
set_option linter.unusedSectionVars false

abbrev PM (d : Nat) := SeriesDeterminant.Mat Int d

def Degree {a b : Nat} (D : Nat) (A : Rect Int a b) : Prop :=
  ∀ i j n, D<n → A i j n=0

def Constant {a b : Nat} (A : Rect Int a b) (C : Fin a → Fin b → Int) : Prop :=
  ∀ i j, A i j 0=C i j

def mono {a b : Nat} (D : Nat) (C : Fin a → Fin b → Int) : Rect Int a b :=
  fun i j n=>if n=D then C i j else 0

def tI (d : Nat) : PM d := mono 1 fun i j=>if i=j then 1 else 0

theorem mono_degree {a b : Nat} (D : Nat) (C : Fin a→Fin b→Int) :
    Degree D (mono D C) := fun _ _ _ h=>if_neg (by omega)

theorem mono_zero {a b : Nat} {D : Nat} (h : 0<D) (C : Fin a→Fin b→Int) :
    ∀ i j, mono D C i j 0=0 := fun _ _=>if_neg (by omega)

theorem I_degree (d : Nat) : Degree 0 (AnalyticMatrix.I : PM d) := by
  intro i j n hn
  unfold AnalyticMatrix.I identity SeriesInverse.unit
  by_cases e : i=j <;> simp [e,show n≠0 by omega]

theorem mono_shift {a b : Nat} (D : Nat) (C : Fin a→Fin b→Int) :
    rmul (mono D C) (tI b)=mono (D+1) C := by
  funext i j n
  unfold rmul
  rw [←sum_pick j (mono (D+1) C i j n)]
  apply congrArg (sum b)
  funext k
  by_cases e : k=j
  · subst k
    unfold mul total
    by_cases h : 0<n
    · let q : Fin (n+1) := ⟨1,by omega⟩
      simp only [if_true]
      rw [←sum_pick q (mono (D+1) C i j n)]
      apply congrArg (sum (n+1)); funext l
      by_cases eq : l=q
      · subst l
        simp only [if_true]
        unfold tI mono
        simp only [if_true]
        have hq : q.val=1 := rfl
        rw [hq,if_pos rfl,Int.mul_one]
        by_cases et : n=D+1
        · simp [et]
        · simp [et,show n-1≠D by omega]
      · rw [if_neg eq]
        unfold tI mono
        rw [if_neg (show l.val≠1 from fun el=>eq (Fin.ext el)),Int.mul_zero]
    · have h0 : n=0 := by omega
      subst n
      simp [sum,mono,tI]
  · rw [if_neg e]
    have z : tI b k j=fun _=>0 := by funext l; simp [tI,mono,e]
    rw [z,SeriesInverse.comm,zero_left]

theorem block_degree {a b c d N : Nat} {A : Rect Int a c} {B : Rect Int a d}
    {C : Rect Int b c} {D : Rect Int b d}
    (hA : Degree N A) (hB : Degree N B) (hC : Degree N C) (hD : Degree N D) :
    Degree N (block A B C D) := by
  intro i j n hn
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
  · rw [block_ll]; exact hA i j n hn
  · rw [block_lr]; exact hB i j n hn
  · rw [block_rl]; exact hC i j n hn
  · rw [block_rr]; exact hD i j n hn

theorem degree_mono {a b N M : Nat} {A : Rect Int a b}
    (le : N≤M) (h : Degree N A) : Degree M A :=
  fun i j n hn=>h i j n (by omega)

theorem block_deep {a b : Nat} {A : PM a} {D : PM b}
    {B : Rect Int a b} {C : Rect Int b a}
    (hA : DeepMatrix 1 A) (hD : DeepMatrix 1 D)
    (hB : ∀ i j,B i j 0=0) (hC : ∀ i j,C i j 0=0) :
    DeepMatrix 1 (block A B C D) := by
  intro i j n hn
  have hn0 : n=0 := by omega
  subst n
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
  · rw [block_ll,hA i j 0 hn]
    by_cases e : i=j
    · subst j; simp
    · have ne : Fin.castAdd b i≠Fin.castAdd b j := fun z=>e (Fin.ext (show i.val=j.val from congrArg (fun x : Fin (a+b)=>x.val) z))
      simp [e,ne]
  · rw [block_lr,hB]
    have ne : Fin.castAdd b i≠Fin.natAdd a j := fun e=>by
      have := congrArg Fin.val e
      simp at this
      omega
    simp [ne]
  · rw [block_rl,hC]
    have ne : Fin.natAdd a i≠Fin.castAdd b j := fun e=>by
      have := congrArg Fin.val e
      simp at this
      omega
    simp [ne]
  · rw [block_rr,hD i j 0 hn]
    by_cases e : i=j
    · subst j; simp
    · have ne : Fin.natAdd a i≠Fin.natAdd a j := fun z=>e (Fin.ext (by have := congrArg Fin.val z; simp at this; omega))
      simp [e,ne]

theorem block_I (a b : Nat) :
    blockDiag (AnalyticMatrix.I : PM a) (AnalyticMatrix.I : PM b) = AnalyticMatrix.I := by
  funext i j n
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
  · rw [blockDiag,block_ll]
    by_cases e : i=j
    · subst j; simp [AnalyticMatrix.I,identity]
    · have ne : Fin.castAdd b i≠Fin.castAdd b j := fun z=>e (Fin.ext (show i.val=j.val from congrArg (fun x : Fin (a+b)=>x.val) z))
      simp [AnalyticMatrix.I,identity,e,ne]
  · rw [blockDiag,block_lr]
    have ne : Fin.castAdd b i≠Fin.natAdd a j := fun e=>by
      have := congrArg Fin.val e
      simp at this
      omega
    simp [rz,AnalyticMatrix.I,identity,ne]
  · rw [blockDiag,block_rl]
    have ne : Fin.natAdd a i≠Fin.castAdd b j := fun e=>by
      have := congrArg Fin.val e
      simp at this
      omega
    simp [rz,AnalyticMatrix.I,identity,ne]
  · rw [blockDiag,block_rr]
    by_cases e : i=j
    · subst j; simp [AnalyticMatrix.I,identity]
    · have ne : Fin.natAdd a i≠Fin.natAdd a j := fun z=>e (Fin.ext (by have := congrArg Fin.val z; simp at this; omega))
      simp [AnalyticMatrix.I,identity,e,ne]

def upper {a b : Nat} (X : Rect Int a b) : PM (a+b) :=
  block AnalyticMatrix.I X (rz b a) AnalyticMatrix.I

def lower {a b : Nat} (Y : Rect Int b a) : PM (a+b) :=
  block AnalyticMatrix.I (rz a b) Y AnalyticMatrix.I

theorem upper_mul {a b : Nat} (X Y : Rect Int a b) :
    rmul (upper X) (upper Y)=upper (radd X Y) := by
  unfold upper
  rw [block_mul]
  simp only [zero_left_r,zero_right_r,zero_add_r,add_zero_r,SeriesBlockComparison.left_id,SeriesBlockComparison.right_id]
  have e : radd Y X=radd X Y := by funext i j n; unfold radd; omega
  rw [e]

theorem lower_mul {a b : Nat} (X Y : Rect Int b a) :
    rmul (lower X) (lower Y)=lower (radd X Y) := by
  unfold lower
  rw [block_mul]
  simp only [zero_left_r,zero_right_r,zero_add_r,add_zero_r,SeriesBlockComparison.left_id,SeriesBlockComparison.right_id]

theorem upper_inv {a b : Nat} (X : Rect Int a b) :
    rmul (upper X) (upper (rneg X)) = AnalyticMatrix.I ∧
    rmul (upper (rneg X)) (upper X) = AnalyticMatrix.I := by
  have e : radd X (rneg X)=rz a b := by funext i j n; unfold radd rneg rz; omega
  have e' : radd (rneg X) X=rz a b := by funext i j n; unfold radd rneg rz; omega
  rw [upper_mul,upper_mul,e,e']
  exact ⟨block_I a b,block_I a b⟩

theorem lower_inv {a b : Nat} (X : Rect Int b a) :
    rmul (lower X) (lower (rneg X)) = AnalyticMatrix.I ∧
    rmul (lower (rneg X)) (lower X) = AnalyticMatrix.I := by
  have e : radd X (rneg X)=rz b a := by funext i j n; unfold radd rneg rz; omega
  have e' : radd (rneg X) X=rz b a := by funext i j n; unfold radd rneg rz; omega
  rw [lower_mul,lower_mul,e,e']
  exact ⟨block_I a b,block_I a b⟩

def pad {d : Nat} (b : Nat) (A : PM d) : PM (d+b) :=
  blockDiag A AnalyticMatrix.I

theorem pad_mul {d : Nat} (b : Nat) (A B : PM d) :
    rmul (pad b A) (pad b B)=pad b (rmul A B) := by
  unfold pad blockDiag
  rw [block_mul]
  simp only [zero_left_r,zero_right_r,zero_add_r,add_zero_r,SeriesBlockComparison.right_id]

theorem pad_I {d : Nat} (b : Nat) :
    pad b (AnalyticMatrix.I : PM d)=AnalyticMatrix.I := block_I d b

theorem pad_poly {d : Nat} {A : PM d} (b : Nat) (h : Polynomial A) : Polynomial (pad b A) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N+1,?_⟩
  intro i j n hn
  apply block_degree (N:=N) (A:=A) (B:=rz d b) (C:=rz b d) (D:=AnalyticMatrix.I) _ _ _ _ _ _ _ (by omega)
  · exact fun i j n hn=>hN _ _ _ (by omega)
  · exact fun _ _ _ _=>rfl
  · exact fun _ _ _ _=>rfl
  · exact degree_mono (Nat.zero_le _) (I_degree b)

def top {d : Nat} (A : PM d) (D : Nat) : PM d := mono D (fun i j=>A i j D)
def step {d : Nat} (A : PM d) (D : Nat) : PM (d+d) :=
  block (rsub A (top A (D+1))) (top (fun i j _=>A i j (D+1)) D) (rneg (tI d)) AnalyticMatrix.I

/-- Higman step, with degree (D+1) replaced by degree (D).
The order of factors (and the minus in the lower block) is essential. -/
theorem step_eq {d : Nat} (A : PM d) (D : Nat) :
    step A D =
      rmul (upper (mono D (fun i j=>A i j (D+1)))) (rmul (pad d A) (lower (rneg (tI d)))) := by
  unfold step upper lower pad blockDiag
  rw [block_mul,block_mul]
  simp only [zero_left_r,zero_right_r,zero_add_r,add_zero_r,SeriesBlockComparison.left_id,SeriesBlockComparison.right_id]
  rw [rmul_neg_right,mono_shift]
  rfl

theorem step_degree {d : Nat} {A : PM d} {D : Nat}
    (hD : 0<D) (hA : Degree (D+1) A) :
    Degree D (step A D) := by
  unfold step
  apply block_degree
  · intro i j n hn
    by_cases e : n=D+1
    · subst n; simp [rsub,radd,rneg,top,mono]; omega
    · have z := hA i j n (by omega)
      simp [rsub,radd,rneg,top,mono,e,z]
  · exact mono_degree _ _
  · intro i j n hn
    unfold rneg tI mono
    simp [show n≠1 by omega]
  · exact degree_mono (Nat.zero_le _) (I_degree d)

theorem step_deep {d : Nat} {A : PM d} {D : Nat}
    (hD : 0<D) (h : DeepMatrix 1 A) :
    DeepMatrix 1 (step A D) := by
  unfold step
  apply block_deep
  · intro i j n hn
    have e : n=0 := by omega
    subst n
    have z := mono_zero (show 0<D+1 by omega) (fun i j=>A i j (D+1)) i j
    rw [rsub,radd,rneg,top,z,Int.neg_zero,Int.add_zero]
    exact h _ _ _ hn
  · exact identity_deep _
  · exact mono_zero hD _
  · intro i j; simp [rneg,tI,mono]

def stepInv {d : Nat} (A B : PM d) (D : Nat) : PM (d+d) :=
  rmul (lower (tI d)) (rmul (pad d B) (upper (rneg (mono D (fun i j=>A i j (D+1))))))

theorem inv_poly {d : Nat} {A : PM d} (B : PM d) (D : Nat)
    (h : Polynomial B) : Polynomial (stepInv A B D) := by
  unfold stepInv
  apply finite_comp
  · refine ⟨2,fun i j n hn=>?_⟩
    exact block_degree (A:=AnalyticMatrix.I) (D:=AnalyticMatrix.I) (N:=1)
      (degree_mono (by omega) (I_degree d)) (fun _ _ _ _=>rfl)
      (mono_degree 1 _) (degree_mono (by omega) (I_degree d)) i j n (by omega)
  · apply finite_comp (pad_poly d h)
    refine ⟨D+1,fun i j n hn=>?_⟩
    exact block_degree (A:=AnalyticMatrix.I) (D:=AnalyticMatrix.I) (N:=D)
      (degree_mono (Nat.zero_le _) (I_degree d))
      (fun i j n hn=>by simp [rneg,mono,show n≠D by omega])
      (fun _ _ _ _=>rfl) (degree_mono (Nat.zero_le _) (I_degree d)) i j n (by omega)

/-- Polynomial inverse survives the exact degree-reducing operation. -/
theorem step_inverse {d : Nat} {A B : PM d} (D : Nat)
    (inv : rmul A B=AnalyticMatrix.I) :
    rmul (step A D) (stepInv A B D)=AnalyticMatrix.I := by
  rw [step_eq,stepInv]
  let X := mono D (fun i j=>A i j (D+1))
  change rmul (rmul (upper X) (rmul (pad d A) (lower (rneg (tI d)))))
    (rmul (lower (tI d)) (rmul (pad d B) (upper (rneg X))))=_
  rw [rmul_assoc,rmul_assoc (pad d A),←rmul_assoc (lower (rneg (tI d))) (lower (tI d)),
    (lower_inv (tI d)).2,SeriesBlockComparison.left_id,←rmul_assoc (pad d A) (pad d B),
    pad_mul,inv,pad_I,SeriesBlockComparison.left_id,(upper_inv X).1]


/-- Multiplication by one scalar monomial is an exact coefficient shift. -/
theorem scalar_mono_mul (D : Nat) (c : Int) (x : Nat→Int) (n : Nat) :
    mul (fun k=>if k=D then c else 0) x n =
    if D≤n then c*x (n-D) else 0 := by
  unfold mul total
  by_cases hn : D≤n
  · rw [if_pos hn]
    let q : Fin (n+1) := ⟨n-D,by omega⟩
    rw [←sum_pick q (c*x (n-D))]
    apply congrArg (sum (n+1)); funext k
    by_cases e : k=q
    · subst k
      have qv : q.val=n-D := rfl
      dsimp only
      rw [show n-q.val=D by omega,if_pos rfl,if_pos rfl,qv]
    · have nq : k.val≠n-D := fun z=>e (Fin.ext z)
      have ne : n-k.val≠D := by have := k.isLt; omega
      simp only [if_neg e,if_neg ne,Int.zero_mul]
  · rw [if_neg hn]
    apply sum_zero
    intro k
    have ne : n-k.val≠D := by omega
    simp only [if_neg ne,Int.zero_mul]

open Signed

def linear {d : Nat} (N : ZMat d d) : PM d :=
  rsub AnalyticMatrix.I (mono 1 (fun i j=>N.entry j i))

theorem linear_degree {d : Nat} (N : ZMat d d) : Degree 1 (linear N) := by
  intro i j n hn
  unfold linear rsub radd rneg
  rw [I_degree d i j n (by omega),mono_degree 1 _ i j n hn]
  rfl

theorem linear_deep {d : Nat} (N : ZMat d d) : DeepMatrix 1 (linear N) := by
  intro i j n hn
  have e : n=0 := by omega
  subst n
  unfold linear rsub radd rneg
  rw [mono_zero (by omega) _ i j,Int.neg_zero,Int.add_zero]
  exact identity_deep 1 i j 0 hn

theorem degree_one_linear {d : Nat} {A : PM d}
    (deg : Degree 1 A) (deep : DeepMatrix 1 A) :
    A=linear (ZMat.ofRows (fun j i=> -A i j 1)) := by
  funext i j n
  unfold linear rsub radd rneg mono
  simp only [ZMat.entry_ofRows]
  cases n with
  | zero =>
    simp only [Nat.zero_ne_one,if_false,Int.neg_zero,Int.add_zero]
    exact (deep i j 0 (by omega)).trans (identity_deep 1 i j 0 (by omega)).symm
  | succ n =>
    rw [I_degree d i j (n+1) (by omega)]
    by_cases e : n=0
    · subst n; simp
    · rw [if_neg (by omega),Int.neg_zero,Int.add_zero,deg i j _ (by omega)]

theorem signed_action_sum {d e : Nat} (N : ZMat d e) (x : Vec d) (i : Fin e) :
    N x i=sum d (fun j=>N.entry j i*x j) := by
  conv => lhs; rw [←N.expand]
  unfold ZMat.ofRows
  rw [HubChart.sum_finRange_int]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  exact Int.mul_comm _ _

theorem linear_inverse_degree {d : Nat} (N : ZMat d d) {B : PM d}
    (inv : rmul (linear N) B=AnalyticMatrix.I) :
    ∀ j n, (fun i=>B i j n)=N.iter n (unitVec j) := by
  have eq : rsub B (rmul (mono 1 (fun i j=>N.entry j i)) B) = AnalyticMatrix.I := by
    change compose (sub AnalyticMatrix.I (mono 1 (fun i j=>N.entry j i))) B=AnalyticMatrix.I at inv
    rw [mul_sub_left,AnalyticMatrix.left_id] at inv
    exact inv
  intro j n
  induction n with
  | zero =>
    funext i
    have e := congrArg (fun M=>M i j 0) eq
    unfold rsub radd rneg rmul at e
    dsimp only at e
    have z : sum d (fun k=>mul (mono 1 (fun i j=>N.entry j i) i k) (B k j) 0)=0 := by
      apply sum_zero
      intro k
      unfold mono
      exact scalar_mono_mul 1 (N.entry k i) (B k j) 0
    rw [z,Int.neg_zero,Int.add_zero] at e
    rw [e]
    change (AnalyticMatrix.I : PM d) i j 0=unitVec j i
    unfold AnalyticMatrix.I SeriesDeterminant.identity SeriesInverse.unit unitVec
    by_cases h : i=j
    · subst j; simp
    · simp [h,Ne.symm h]
  | succ n ih =>
    funext i
    have e := congrArg (fun M=>M i j (n+1)) eq
    unfold rsub radd rneg rmul at e
    dsimp only at e
    have z : sum d (fun k=>mul (mono 1 (fun i j=>N.entry j i) i k) (B k j) (n+1))=
        sum d (fun k=>N.entry k i*B k j n) := by
      apply congrArg (sum d)
      funext k
      unfold mono
      rw [scalar_mono_mul,if_pos (by omega),Nat.add_sub_cancel]
    rw [z,I_degree d i j _ (by omega)] at e
    change B i j (n+1)=N (N.iter n (unitVec j)) i
    rw [←ih,signed_action_sum]
    omega

/-- Finite polynomial inverse of (I-tN) forces actual nilpotence,
not merely invertibility on a truncation. -/
theorem linear_nilpotent {d : Nat} (N : ZMat d d) {B : PM d}
    (inv : rmul (linear N) B=AnalyticMatrix.I) (p : Polynomial B) :
    ∃ n, ∀ x, N.iter n x=(fun _=>0) := by
  obtain ⟨n,hn⟩ := p
  refine ⟨n,?_⟩
  have z (j : Fin d) : N.iter n (unitVec j)=(fun _=>0) := by
    rw [←linear_inverse_degree N inv j n]
    funext i
    exact hn i j n (by omega)
  intro x
  funext i
  rw [signed_action_sum]
  apply sum_zero
  intro j
  unfold ZMat.entry
  rw [z,Int.zero_mul]

/-- Every input has a finite linearization chain. Rank grows by identity
padding at each degree reduction, and the final linear matrix has a
genuinely nilpotent signed integer coefficient. -/
inductive Reduces : {d : Nat} → PM d → Type
  | nilpotent {d : Nat} (N : ZMat d d) (n : Nat)
      (nil : ∀ x, N.iter n x=(fun _=>0)) : Reduces (linear N)
  | step {d D : Nat} {A : PM d} (next : Reduces (step A D)) : Reduces A

theorem linearize {d D : Nat} (A B : PM d) (deg : Degree D A)
    (deep : DeepMatrix 1 A) (p : Polynomial B) (inv : rmul A B=AnalyticMatrix.I) :
    Nonempty (Reduces A) := by
  induction D generalizing d with
  | zero =>
    have e := degree_one_linear (degree_mono (by omega) deg) deep
    obtain ⟨n,nil⟩ := linear_nilpotent _ (e ▸ inv) p
    rw [e]
    exact ⟨.nilpotent _ n nil⟩
  | succ D ih =>
    by_cases d0 : D=0
    · subst D
      have e := degree_one_linear deg deep
      obtain ⟨n,nil⟩ := linear_nilpotent _ (e ▸ inv) p
      rw [e]
      exact ⟨.nilpotent _ n nil⟩
    · obtain ⟨R⟩ := ih (step A D) (stepInv A B D)
        (step_degree (by omega) deg) (step_deep (by omega) deep) (inv_poly B D p) (step_inverse D inv)
      exact ⟨.step R⟩

theorem normalized_det_one_linearize {d : Nat} {A : PM d}
    (p : Polynomial A) (deep : DeepMatrix 1 A) (detA : det A=SeriesInverse.unit Int) :
    Nonempty (Reduces A) := by
  have inv : rmul A (adjugate A)=AnalyticMatrix.I := by
    change compose A (adjugate A)=AnalyticMatrix.I
    rw [adjugate_left,detA]
    funext i j n
    exact congrFun (mul_unit ((AnalyticMatrix.I : PM d) i j)) n
  have pa := adjugate_finite p
  obtain ⟨D,hD⟩ := p
  exact linearize (D:=D) A (adjugate A) (fun i j n hn=>hD _ _ _ (by omega))
    deep pa inv

#print axioms normalized_det_one_linearize
#print axioms linear_nilpotent

#print axioms step_eq
#print axioms step_degree
#print axioms step_deep
#print axioms step_inverse
end SFTDimension.AbsoluteLinearization
