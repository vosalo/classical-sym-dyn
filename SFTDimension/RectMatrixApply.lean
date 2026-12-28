import SFTDimension.ProtectedRectMass
import SFTDimension.RectPositive

/-!
The matrix equality used by the physical chart proof is the exact
signed-rectangle equality of weighted graphs. Thus the abstract
series algebra no longer needs a supplied stream-action witness.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
open Rectangle Rectangle.Positive.Coeff
variable {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

private theorem list_sum_append (a b : List Int) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp only [List.cons_append,List.sum_cons,ih]; omega

private theorem flat_sum {A B : Type} (l : List A) (f : A → List B) (g : B → Int) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons,List.map_append,list_sum_append,ih]

theorem total_range_int (f : Nat → Int) (n : Nat) :
    total n f = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [last,ih,List.range_succ,List.map_append,list_sum_append]
    simp

theorem product_keys (A Y : Counts d) (N : Nat) (u v : Fin d) (n : Nat) :
    Positive.Coeff.product Y A N ⟨u,v,n⟩ =
      IntegralRounding.sum d (fun j => total N (fun l =>
        if l<n then Y ⟨u,j,l⟩ * A ⟨j,v,n-l-1⟩ else 0)) := by
  unfold Positive.Coeff.product keys
  rw [flat_sum]
  have e (i : Fin d) :
      (((List.finRange d).flatMap fun j =>
        (List.range N).map (fun k => (⟨i,j,k⟩ : Edge d))).map
          (fun i => Y i * produce A i ⟨u,v,n⟩)).sum =
      if i=u then IntegralRounding.sum d (fun j => total N (fun l =>
        if l<n then Y ⟨u,j,l⟩ * A ⟨j,v,n-l-1⟩ else 0)) else 0 := by
    rw [flat_sum,←sum_finRange_int]
    by_cases h : i=u
    · subst i; rw [if_pos rfl]
      apply congrArg (IntegralRounding.sum d)
      funext j
      rw [List.map_map,total_range_int]
      congr 1; apply List.map_congr_left
      intro k _
      simp [produce]
      split <;> simp
    · rw [if_neg h]
      apply sum_zero
      intro j
      rw [List.map_map]
      have hg : ((fun i => Y i * produce A i ⟨u,v,n⟩) ∘
          (fun k => (⟨i,j,k⟩ : Edge d))) = fun _=>0 := by funext l; simp [produce,h]
      rw [hg,←total_range_int]
      exact sum_zero _ (fun _=>rfl)
  simp only [e]
  rw [←sum_finRange_int,sum_pick]

theorem total_zero_tail (f : Nat → Int) (N k : Nat) (h : ∀ l, N≤l → f l=0) :
    total (N+k) f = total N f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,last,ih,h _ (by omega),Int.add_zero]

theorem product_coeff (A Y : Counts d) (N : Nat)
    (bound : ∀ i, N≤i.extra → Y i=0) (u v : Fin d) (n : Nat) :
    (adjacency Y ⊙ adjacency A) u v (n+1) = Positive.Coeff.product Y A N ⟨u,v,n⟩ := by
  rw [product_keys]
  unfold compose
  apply congrArg (IntegralRounding.sum d)
  funext j
  rw [SeriesInverse.comm]
  unfold mul
  let f (l : Nat) := if l<n then Y ⟨u,j,l⟩*A ⟨j,v,n-l-1⟩ else 0
  have eq : total (n+1+1) (fun i => adjacency A j v (n+1-i)*adjacency Y u j i) =
      total n f := by
    rw [first]
    simp only [adjacency,Int.mul_zero,Int.zero_add]
    rw [last]
    have ne : n+1-(n+1)=0 := by omega
    rw [ne]
    simp only [Int.zero_mul,Int.add_zero]
    apply total_congr
    intro l hl
    have e : n+1-(l+1)=n-l-1+1 := by omega
    rw [e]
    simp [f,hl,Int.mul_comm]
  rw [eq]
  change total n f = total N f
  have hN : ∀ l, N≤l → f l=0 := by
    intro l hl; simp [f,bound ⟨u,j,l⟩ hl]
  have hn : ∀ l, n≤l → f l=0 := by
    intro l hl; simp [f,show ¬l<n by omega]
  have h := total_zero_tail f N n hN
  have g := total_zero_tail f n N hn
  rw [Nat.add_comm] at h
  exact g.symm.trans h

theorem adjacency_zero_term (A : Counts d) : ∀ i j, adjacency A i j 0=0 := fun _ _=>rfl

theorem matrix_apply {A B Y : Counts d} {N : Nat}
    (bound : ∀ i, N≤i.extra → Y i=0)
    (h : (I +ₘ adjacency Y) ⊙ (I -ₘ adjacency A) = I -ₘ adjacency B) :
    Apply A B Y N := by
  apply (apply_iff bound).mpr
  rintro ⟨u,v,n⟩
  have e := congrFun (congrFun (congrFun h u) v) (n+1)
  rw [mul_add_left,left_id,mul_sub_right,right_id] at e
  simp only [sub,add,AnalyticMatrix.neg,product_coeff A Y N bound] at e
  change _ + -A ⟨u,v,n⟩ + (Y ⟨u,v,n⟩ + -Positive.Coeff.product Y A N ⟨u,v,n⟩) =
    _ + -B ⟨u,v,n⟩ at e
  omega

/-- Transpose reverses weighted matrix products. The scalar algebra is
commutative, including its polynomial convolution. -/
def transposeM (A : M Int d) : M Int d := fun i j=>A j i

theorem transpose_comp (A B : M Int d) :
    transposeM (A ⊙ B) = transposeM B ⊙ transposeM A := by
  funext i j n
  unfold transposeM compose
  apply congrArg (IntegralRounding.sum d)
  funext k
  rw [SeriesInverse.comm]

theorem transpose_adjacency (R : Counts d) : transposeM (adjacency R) = adjacency (Rectangle.transpose R) := rfl

theorem transpose_I : transposeM (I : M Int d) = I := by
  funext i j n
  by_cases e : i=j
  · subst j; rfl
  · simp [transposeM,I,identity,e,Ne.symm e]

theorem transpose_add (A B : M Int d) :
    transposeM (A +ₘ B) = transposeM A +ₘ transposeM B := rfl

theorem transpose_sub (A B : M Int d) :
    transposeM (A -ₘ B) = transposeM A -ₘ transposeM B := rfl

def read_increment (Y : M Int d) : Counts d := fun i=>Y i.src i.dst (i.extra+1)
def read_presentation (F : M Int d) : Counts d := fun i=>-F i.src i.dst (i.extra+1)

theorem exact_increment {Y : M Int d} (h : ∀ i j, Y i j 0=0) :
    adjacency (read_increment Y) = Y := by
  funext i j n; cases n with
  | zero => exact (h i j).symm
  | succ n => rfl

theorem exact_presentation {F : M Int d} (h : ∀ i j, F i j 0=I i j 0) :
    I -ₘ adjacency (read_presentation F) = F := by
  funext i j n
  cases n with
  | zero => change I i j 0 + -(0:Int)=F i j 0; rw [h]; omega
  | succ n =>
    have eq : (I : M Int d) i j (n+1)=0 := by by_cases e : i=j <;> simp [I,identity,e,SeriesInverse.unit]
    simp only [sub,add,AnalyticMatrix.neg,adjacency,read_presentation,eq]; omega

theorem read_increment_finite {Y : M Int d} (h : Polynomial Y) :
    ∃ n, ∀ i : Edge d, n≤i.extra → read_increment Y i=0 := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,fun i hi=>h _ _ _ (by omega)⟩

theorem read_increment_rect {Y : M Int d} (h : Rectangular Y) :
    SignedRect (read_increment Y) := by
  intro i j hi hj e
  rcases h i.src with l|r
  · exact hi (congrFun (l i.dst) (i.extra+1))
  · exact hj (congrFun (e ▸ r j.src) (j.extra+1))

theorem transpose_rect {Y : M Int d} (h : Rectangular Y) : Rectangular (transposeM Y) := by
  intro i; exact (h i).symm

theorem transpose_poly {Y : M Int d} (h : Polynomial Y) : Polynomial (transposeM Y) := by
  obtain ⟨n,h⟩ := h; exact ⟨n,fun i j k hk => h j i k hk⟩

theorem step_left {A B : Counts d} {Y : M Int d} {s : Fin d}
    (rect : Rectangular Y) (poly : Polynomial Y) (delay : ∀ i j, Y i j 0=0)
    (supplier : ∀ j, Y s j = fun _=>0)
    (eq : (I +ₘ Y) ⊙ (I -ₘ adjacency A) = I -ₘ adjacency B) :
    Rectangle.Positive.Step s A B := by
  obtain ⟨n,hn⟩ := read_increment_finite poly
  have h := exact_increment delay
  rw [←h] at eq
  exact left (matrix_apply hn eq) (read_increment_rect rect)
    (fun i e => congrFun (e ▸ supplier i.dst) (i.extra+1))

theorem step_right {A B : Counts d} {Y : M Int d} {s : Fin d}
    (rect : Rectangular Y) (poly : Polynomial Y) (delay : ∀ i j, Y i j 0=0)
    (supplier : ∀ j, ((I -ₘ adjacency A) ⊙ Y) s j = fun _=>0)
    (eq : (I -ₘ adjacency A) ⊙ (I +ₘ Y) = I -ₘ adjacency B) :
    Rectangle.Positive.Step s A B := by
  have et := congrArg transposeM eq
  rw [transpose_comp,transpose_add,transpose_sub,transpose_sub,transpose_I,
    transpose_adjacency,transpose_adjacency] at et
  have z : ∀ i j, transposeM Y i j 0=0 := fun i j=>delay j i
  rw [←exact_increment z] at et
  obtain ⟨n,hn⟩ := read_increment_finite (transpose_poly poly)
  have st : ∀ i : Edge d, i.src=s → A i=B i := by
    rw [mul_add_right,right_id] at eq
    rintro ⟨i,j,k⟩ e
    change i=s at e; subst i
    have t := congrFun (congrFun (congrFun eq s) j) (k+1)
    rw [show (I -ₘ adjacency A +ₘ (I -ₘ adjacency A) ⊙ Y) s j (k+1) =
      (I -ₘ adjacency A) s j (k+1) + ((I -ₘ adjacency A) ⊙ Y) s j (k+1) from rfl,
      supplier,presentation_column,presentation_column] at t
    simp [SupplierWords.column] at t
    omega
  exact right (matrix_apply hn et) (read_increment_rect (transpose_rect rect)) st

end SFTDimension.HubChart
