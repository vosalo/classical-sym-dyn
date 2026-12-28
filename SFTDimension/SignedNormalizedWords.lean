import SFTDimension.SignedPolynomialInterpretation
import SFTDimension.DelaySort

/-! Exact signed polynomial updates on the reflected weighted clock.
The normalization is I - t M(t), not the adjacency itself. Right
multiplication is the transposed column action with reversed word
order. No positivity or truncation assumption. -/
namespace SFTDimension.Signed.Countdown
open LayerSymbol.Poly DelaySort
variable {d : Nat}

abbrev PolynomialMatrix (d : Nat) := Fin d→Fin d→Nat→Int

def presentation (M : Table d) : PolynomialMatrix d :=
  fun i j p=>if p=0 then (if i=j then 1 else 0) else -M i j (p-1)
def unpresent (F : PolynomialMatrix d) : Table d := fun i j h=>-F i j (h+1)
def Normalized (F : PolynomialMatrix d) : Prop :=
  ∀ i j,F i j 0=if i=j then 1 else 0

@[simp] theorem presentation_normalized (M : Table d) : Normalized (presentation M) := by
  intro i j; simp [presentation]
@[simp] theorem unpresent_presentation (M : Table d) : unpresent (presentation M)=M := by
  funext i j h
  simp [unpresent,presentation]
theorem presentation_unpresent (F : PolynomialMatrix d) (h : Normalized F) :
    presentation (unpresent F)=F := by
  funext i j n
  cases n with
  | zero=>exact (h i j).symm
  | succ n=>simp [presentation,unpresent]

def leftApply (w : W (Fin d)) (F : PolynomialMatrix d) : PolynomialMatrix d :=
  fun i j p=>w.act (fun i n=>F i j n) i p

def transpose (F : PolynomialMatrix d) : PolynomialMatrix d := fun i j n=>F j i n

def transposeWord : W (Fin d)→W (Fin d)
  | .one=>1
  | .e i j p s=>.e j i p s
  | .mul u v=>transposeWord v * transposeWord u

def rightApply (w : W (Fin d)) (F : PolynomialMatrix d) : PolynomialMatrix d :=
  transpose (leftApply (transposeWord w) (transpose F))

def leftTable (w : W (Fin d)) (M : Table d) : Table d :=
  unpresent (leftApply w (presentation M))
def rightTable (w : W (Fin d)) (M : Table d) : Table d :=
  unpresent (rightApply w (presentation M))

@[simp] theorem leftApply_one (F : PolynomialMatrix d) : leftApply 1 F=F := rfl
@[simp] theorem leftApply_mul (u v : W (Fin d)) (F : PolynomialMatrix d) :
    leftApply (u*v) F=leftApply u (leftApply v F) := rfl
@[simp] theorem transpose_transpose (F : PolynomialMatrix d) : transpose (transpose F)=F := rfl
@[simp] theorem transposeWord_one : transposeWord (1:W (Fin d))=1 := rfl
@[simp] theorem transposeWord_mul (u v : W (Fin d)) :
    transposeWord (u*v)=transposeWord v*transposeWord u := rfl
@[simp] theorem transposeWord_inv (w : W (Fin d)) : transposeWord w⁻¹=(transposeWord w)⁻¹ := by
  induction w with
  | one=>rfl
  | e=>rfl
  | mul u v hu hv=>
    change transposeWord u⁻¹*transposeWord v⁻¹=(transposeWord u)⁻¹*(transposeWord v)⁻¹
    rw [hu,hv]

@[simp] theorem rightApply_one (F : PolynomialMatrix d) : rightApply 1 F=F := rfl
@[simp] theorem rightApply_mul (u v : W (Fin d)) (F : PolynomialMatrix d) :
    rightApply (u*v) F=rightApply v (rightApply u F) := rfl

theorem delayed_transpose {b : Nat} {w : W (Fin d)} (late : Delayed b w) :
    Delayed b (transposeWord w) := by
  induction late with
  | one=>exact .one
  | e i j p s hp=>exact .e j i p s hp
  | mul _ _ hu hv=>exact .mul hv hu

theorem transpose_normalized {F : PolynomialMatrix d} (h : Normalized F) :
    Normalized (transpose F) := by
  intro i j
  unfold transpose
  rw [h]; simp [eq_comm]

theorem left_normalized {w : W (Fin d)} {b : Nat} (hb : 0<b) (late : Delayed b w)
    {F : PolynomialMatrix d} (h : Normalized F) : Normalized (leftApply w F) := by
  intro i j
  change w.act (fun k n=>F k j n) i 0=_
  rw [late.low _ _ _ hb,h]

theorem right_normalized {w : W (Fin d)} {b : Nat} (hb : 0<b) (late : Delayed b w)
    {F : PolynomialMatrix d} (h : Normalized F) : Normalized (rightApply w F) :=
  transpose_normalized (left_normalized hb (delayed_transpose late) (transpose_normalized h))

theorem left_pres {w : W (Fin d)} {b : Nat} (hb : 0<b) (late : Delayed b w) (M : Table d) :
    presentation (leftTable w M)=leftApply w (presentation M) :=
  presentation_unpresent _ (left_normalized hb late (presentation_normalized M))
theorem right_pres {w : W (Fin d)} {b : Nat} (hb : 0<b) (late : Delayed b w) (M : Table d) :
    presentation (rightTable w M)=rightApply w (presentation M) :=
  presentation_unpresent _ (right_normalized hb late (presentation_normalized M))

@[simp] theorem leftTable_one (M : Table d) : leftTable 1 M=M := unpresent_presentation M
@[simp] theorem rightTable_one (M : Table d) : rightTable 1 M=M := unpresent_presentation M

theorem leftTable_mul {u v : W (Fin d)} {b : Nat} (hb : 0<b) (late : Delayed b v)
    (M : Table d) : leftTable (u*v) M=leftTable u (leftTable v M) := by
  simp only [leftTable,leftApply_mul]
  rw [presentation_unpresent _ (left_normalized hb late (presentation_normalized M))]

theorem rightTable_mul {u v : W (Fin d)} {b : Nat} (hb : 0<b) (late : Delayed b u)
    (M : Table d) : rightTable (u*v) M=rightTable v (rightTable u M) := by
  simp only [rightTable,rightApply_mul]
  rw [presentation_unpresent _ (right_normalized hb late (presentation_normalized M))]

theorem leftApply_inv (w : W (Fin d)) (F : PolynomialMatrix d) :
    leftApply w⁻¹ (leftApply w F)=F := by
  funext i j p
  exact congrFun (congrFun (rev_act w (fun k n=>F k j n)) i) p

theorem rightApply_inv (w : W (Fin d)) (F : PolynomialMatrix d) :
    rightApply w⁻¹ (rightApply w F)=F := by
  unfold rightApply
  rw [transpose_transpose,transposeWord_inv,leftApply_inv,transpose_transpose]

theorem leftTable_inv {w : W (Fin d)} {b : Nat} (hb : 0<b) (late : Delayed b w)
    (M : Table d) : leftTable w⁻¹ (leftTable w M)=M := by
  unfold leftTable
  rw [presentation_unpresent _ (left_normalized hb late (presentation_normalized M)),
    leftApply_inv,unpresent_presentation]

theorem rightTable_inv {w : W (Fin d)} {b : Nat} (hb : 0<b) (late : Delayed b w)
    (M : Table d) : rightTable w⁻¹ (rightTable w M)=M := by
  unfold rightTable
  rw [presentation_unpresent _ (right_normalized hb late (presentation_normalized M)),
    rightApply_inv,unpresent_presentation]

theorem left_positive (M : Table d) (i j : Fin d) {a : Nat} (ha : 0<a) (ne : i≠j) :
    leftTable (.e i j a false) M=LeftRoot.update M i j a := by
  funext u v h
  have eq : h+1-a-1=h-a := by omega
  by_cases q:u=i
  · by_cases k:a≤h
    · have h1 : a≤h+1 := by omega
      have h2 : h+1-a≠0 := by omega
      have h3 : h+1≠a := by omega
      simp [leftTable,unpresent,leftApply,W.act,presentation,LeftRoot.update,ne,q,k,h1,h2,h3,eq] <;> omega
    · by_cases t:h+1=a
      · subst a
        simp [leftTable,unpresent,leftApply,W.act,presentation,LeftRoot.update,ne,q,k,eq_comm] <;> omega
      · have h1 : ¬ a≤h+1 := by omega
        simp [leftTable,unpresent,leftApply,W.act,presentation,LeftRoot.update,ne,q,k,h1,t]
  · simp [leftTable,unpresent,leftApply,W.act,presentation,LeftRoot.update,q]

theorem right_positive (M : Table d) (i j : Fin d) {a : Nat} (ha : 0<a) (ne : i≠j) :
    rightTable (.e i j a false) M=RightRoot.update M i j a := by
  funext u v h
  have eq : h+1-a-1=h-a := by omega
  by_cases q:v=j
  · by_cases k:a≤h
    · have h1 : a≤h+1 := by omega
      have h2 : h+1-a≠0 := by omega
      have h3 : h+1≠a := by omega
      simp [rightTable,unpresent,rightApply,transposeWord,transpose,leftApply,W.act,presentation,RightRoot.update,Ne.symm ne,q,k,h1,h2,h3,eq] <;> omega
    · by_cases t:h+1=a
      · subst a
        simp [rightTable,unpresent,rightApply,transposeWord,transpose,leftApply,W.act,presentation,RightRoot.update,Ne.symm ne,q,k] <;> omega
      · have h1 : ¬ a≤h+1 := by omega
        simp [rightTable,unpresent,rightApply,transposeWord,transpose,leftApply,W.act,presentation,RightRoot.update,Ne.symm ne,q,k,h1,t]
  · simp [rightTable,unpresent,rightApply,transposeWord,transpose,leftApply,W.act,presentation,RightRoot.update,q]

theorem left_diag (M : Table d) (i : Fin d) (a : Nat) (s : Bool) :
    leftTable (.e i i a s) M=M := by
  unfold leftTable
  rw [show leftApply (.e i i a s) (presentation M)=presentation M by
      funext u v h; simp [leftApply,diag_word],unpresent_presentation]

theorem right_diag (M : Table d) (i : Fin d) (a : Nat) (s : Bool) :
    rightTable (.e i i a s) M=M := by
  unfold rightTable
  rw [show rightApply (.e i i a s) (presentation M)=presentation M by
      funext u v h; simp [rightApply,transposeWord,transpose,leftApply,diag_word],unpresent_presentation]

#print axioms left_positive
#print axioms right_positive
#print axioms leftTable_inv
#print axioms rightTable_inv
end SFTDimension.Signed.Countdown
