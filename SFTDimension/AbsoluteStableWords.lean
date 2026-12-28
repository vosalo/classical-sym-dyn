import SFTDimension.AbsoluteLinearization

/-! Exact elementary generation after stabilization, using the checked
integral nilpotent flag and finite Higman linearizations. Every
elementary factor has a finite integral polynomial label. -/
namespace SFTDimension.AbsoluteStableWords
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesBlockComparison AnalyticSpareBounds AbsoluteLinearization
open IntegralRounding (sum sum_zero sum_pick)
set_option linter.unusedSectionVars false

inductive Elem {d : Nat} : PM d → Prop where
  | one : Elem AnalyticMatrix.I
  | root (i j : Fin d) (ne : i≠j) {x : Nat→Int} (finite : FiniteLabel x) : Elem (shear i j x)
  | mul {A B : PM d} : Elem A → Elem B → Elem (rmul A B)

theorem Elem.pad {d : Nat} {A : PM d} (b : Nat) (h : Elem A) : Elem (pad b A) := by
  induction h with
  | one => rw [pad_I]; exact .one
  | root i j ne fin =>
    rw [←elementary_eq ⟨i,j,ne,_⟩]
    change Elem (blockDiag (addRow AnalyticMatrix.I i j _) (AnalyticMatrix.I : PM b))
    rw [blockDiag_left_shear,block_I]
    have h : Fin.castAdd b i ≠ Fin.castAdd b j := fun z=>ne (Fin.ext (show i.val=j.val from congrArg (fun x : Fin (d+b)=>x.val) z))
    rw [show addRow AnalyticMatrix.I (Fin.castAdd b i) (Fin.castAdd b j) _=
      elementary ⟨_,_,h,_⟩ from rfl,elementary_eq]
    exact .root _ _ h fin
  | mul _ _ hA hB => rw [←pad_mul]; exact hA.mul hB

theorem Elem.prepend {d : Nat} {A : PM d} (b : Nat) (h : Elem A) :
    Elem (blockDiag (AnalyticMatrix.I : PM b) A) := by
  induction h with
  | one => rw [block_I]; exact .one
  | root i j ne fin =>
    rw [←elementary_eq ⟨i,j,ne,_⟩]
    change Elem (blockDiag (AnalyticMatrix.I : PM b) (addRow AnalyticMatrix.I i j _))
    rw [blockDiag_right_shear,block_I]
    have h : Fin.natAdd b i≠Fin.natAdd b j := fun z=>ne (Fin.ext (by have := congrArg (fun x : Fin (b+d)=>x.val) z; simp at this; omega))
    rw [show addRow AnalyticMatrix.I (Fin.natAdd b i) (Fin.natAdd b j) _=
      elementary ⟨_,_,h,_⟩ from rfl,elementary_eq]
    exact .root _ _ h fin
  | @mul A B hA hB ihA ihB =>
    have eq : rmul (blockDiag (AnalyticMatrix.I : PM b) A) (blockDiag AnalyticMatrix.I B) =
        blockDiag AnalyticMatrix.I (rmul A B) := by
      unfold blockDiag
      rw [block_mul]
      simp only [zero_left_r,zero_right_r,zero_add_r,add_zero_r,SeriesBlockComparison.right_id]
    rw [←eq]; exact ihA.mul ihB

theorem add_assoc_r {a b : Nat} (A B C : Rect Int a b) :
    radd (radd A B) C=radd A (radd B C) := by
  funext i j n; unfold radd; omega

theorem near_mul_zeros {d : Nat} {A B : PM d} (h : rmul A B=rz d d) :
    rmul (radd AnalyticMatrix.I A) (radd AnalyticMatrix.I B) =
      radd AnalyticMatrix.I (radd A B) := by
  rw [rmul_add_left,rmul_add_right,rmul_add_right]
  simp only [SeriesBlockComparison.left_id,SeriesBlockComparison.right_id,h,add_zero_r]
  funext i j n; unfold radd; omega

def Supported {d : Nat} (P Q : Fin d→Prop) (A : PM d) : Prop :=
  ∀ i j n, ¬(P i ∧ Q j) → A i j n=0

theorem annihilation {d : Nat} {P Q : Fin d→Prop} {A B : PM d}
    (disj : ∀ i,P i → ¬Q i) (ha : Supported P Q A) (hb : Supported P Q B) :
    rmul A B=rz d d := by
  classical
  funext i j n
  apply sum_zero
  intro k
  by_cases q : Q k
  · have z : B k j=fun _=>0 := funext (fun l=>hb k j l (fun e=>disj k e.1 q))
    rw [z,SeriesInverse.comm,zero_left]
  · have z : A i k=fun _=>0 := funext (fun l=>ha i k l (fun e=>q e.2))
    rw [z,zero_left]

def restrictPairs {d : Nat} (L : List (Fin d × Fin d)) (A : PM d) : PM d :=
  fun i j n=>if (i,j)∈L then A i j n else 0

theorem restricted_support {d : Nat} {P Q : Fin d→Prop} {A : PM d}
    (h : Supported P Q A) (L : List (Fin d×Fin d)) : Supported P Q (restrictPairs L A) := by
  intro i j n hn
  unfold restrictPairs
  split
  · exact h _ _ _ hn
  · rfl

theorem sparse_support {d : Nat} {P Q : Fin d→Prop} {i j : Fin d}
    (p : P i) (q : Q j) (x : Nat→Int) :
    Supported P Q (sparse i j x) := by
  intro k l n hn
  unfold sparse
  split
  · next h => exact (hn ⟨h.1.symm ▸ p,h.2.symm ▸ q⟩).elim
  · rfl

theorem restricted_elementary {d : Nat} {P Q : Fin d→Prop} {A : PM d}
    (disj : ∀ i,P i → ¬Q i) (h : Supported P Q A) (finite : Polynomial A)
    (L : List (Fin d × Fin d)) : Elem (radd AnalyticMatrix.I (restrictPairs L A)) := by
  classical
  obtain ⟨D,hD⟩ := finite
  induction L with
  | nil =>
    have eq : restrictPairs [] A=rz d d := by funext i j n; simp [restrictPairs,rz]
    rw [eq,add_zero_r]; exact .one
  | cons p L ih =>
    obtain ⟨i,j⟩ := p
    by_cases already : (i,j)∈L
    · have eq : restrictPairs ((i,j)::L) A=restrictPairs L A := by
        funext k l n
        simp only [restrictPairs,List.mem_cons]
        by_cases e : (k,l)=(i,j)
        · simp only [e,already,if_true,or_true]
        · simp only [e,false_or]
      rw [eq]; exact ih
    · by_cases s : P i ∧ Q j
      · have ne : i≠j := fun e=>disj i s.1 (e.symm ▸ s.2)
        have eq : restrictPairs ((i,j)::L) A=radd (sparse i j (A i j)) (restrictPairs L A) := by
          funext k l n
          unfold restrictPairs radd sparse
          by_cases e : k=i ∧ l=j
          · obtain ⟨rfl,rfl⟩ := e
            simp [already]
          · have e' : (k,l)≠(i,j) := fun z=>e (Prod.mk.inj z)
            simp [e,e']
        rw [eq,←near_mul_zeros (annihilation disj (sparse_support s.1 s.2 _) (restricted_support h L))]
        exact (Elem.root i j ne ⟨D,hD i j⟩).mul ih
      · have eq : restrictPairs ((i,j)::L) A=restrictPairs L A := by
          funext k l n
          unfold restrictPairs
          by_cases e : (k,l)=(i,j)
          · have ⟨rfl,rfl⟩ := Prod.mk.inj e
            rw [h _ _ n s]
            split <;> rfl
          · simp [e]
        rw [eq]; exact ih

theorem separated_elementary {d : Nat} {P Q : Fin d→Prop} {A : PM d}
    (disj : ∀ i,P i → ¬Q i) (h : Supported P Q A) (finite : Polynomial A) :
    Elem (radd AnalyticMatrix.I A) := by
  let L := (List.finRange d).flatMap (fun i=>(List.finRange d).map (fun j=>(i,j)))
  have eq : restrictPairs L A=A := by
    funext i j n
    have mem : (i,j)∈L := by
      unfold L
      exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩
    simp [restrictPairs,mem]
  rw [←eq]
  exact restricted_elementary disj h finite L

def GradeSupport {d : Nat} (g : Fin d→Nat) (A : PM d) : Prop :=
  ∀ i j n, g j≤g i → A i j n=0

def mask {d : Nat} (g : Fin d→Nat) (k : Nat) (A : PM d) : PM d :=
  fun i j n=>if g i<k then A i j n else 0

def layer {d : Nat} (g : Fin d→Nat) (k : Nat) (A : PM d) : PM d :=
  fun i j n=>if g i=k then A i j n else 0

theorem layer_support {d : Nat} {g : Fin d→Nat} {A : PM d} (h : GradeSupport g A) (k : Nat) :
    Supported (fun i=>g i=k) (fun j=>k<g j) (layer g k A) := by
  intro i j n hn
  unfold layer
  split
  · next e => exact h _ _ _ (by have : ¬k<g j := fun z=>hn ⟨e,z⟩; omega)
  · rfl

theorem mask_add {d : Nat} (g : Fin d→Nat) (k : Nat) (A : PM d) :
    mask g (k+1) A=radd (layer g k A) (mask g k A) := by
  funext i j n
  unfold mask layer radd
  by_cases e : g i=k
  · simp [e]
  · by_cases lt : g i<k
    · simp [e,lt,show g i<k+1 by omega]
    · simp [e,lt,show ¬g i<k+1 by omega]

theorem layer_annihilates_mask {d : Nat} {g : Fin d→Nat} {A : PM d}
    (h : GradeSupport g A) (k : Nat) :
    rmul (layer g k A) (mask g k A)=rz d d := by
  funext i j n
  apply sum_zero
  intro l
  by_cases lt : g l<k
  · have z : layer g k A i l=fun _=>0 := by
      funext n
      apply layer_support h k i l n
      intro c; omega
    rw [z,zero_left]
  · have z : mask g k A l j=fun _=>0 := by
      funext n; exact if_neg lt
    rw [z,SeriesInverse.comm,zero_left]

theorem graded_elementary {d : Nat} {g : Fin d→Nat} {A : PM d} (h : GradeSupport g A)
    (p : Polynomial A) {k : Nat} (bound : ∀ i,g i<k) : Elem (radd AnalyticMatrix.I A) := by
  obtain ⟨D,hD⟩ := p
  have H (k : Nat) : Elem (radd AnalyticMatrix.I (mask g k A)) := by
    induction k with
    | zero =>
      have e : mask g 0 A=rz d d := by funext i j n; simp [mask,rz]
      rw [e,add_zero_r]; exact .one
    | succ k ih =>
      rw [mask_add,←near_mul_zeros (layer_annihilates_mask h k)]
      apply Elem.mul _ ih
      apply separated_elementary (P:=fun i=>g i=k) (Q:=fun j=>k<g j) (fun i hi hq=>by omega)
        (layer_support h k)
      exact ⟨D,fun i j n hn=>by unfold layer; split <;> first | exact hD _ _ _ hn | rfl⟩
  have e : mask g k A=A := by funext i j n; exact if_pos (bound i)
  rw [←e]
  exact H k

theorem upper_elem {a b : Nat} (X : Rect Int a b) (fin : ∃ D, Degree D X) :
    Elem (upper X) := by
  obtain ⟨D,hD⟩ := fin
  let U := block (rz a a) X (rz b a) (rz b b)
  have e : upper X=radd AnalyticMatrix.I U := by
    rw [←block_I a b]
    funext i j n
    refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j <;>
      simp [upper,U,radd,blockDiag,rz]
  rw [e]
  apply separated_elementary (P:=fun i=>i.val<a) (Q:=fun j=>a≤j.val) (by intro i h h'; omega)
  · intro i j n
    unfold U
    refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j hn
    · rw [block_ll]; rfl
    · have a1 : (Fin.castAdd b i).val<a := i.isLt
      have b1 : a≤(Fin.natAdd a j).val := by simp
      exact (hn ⟨a1,b1⟩).elim
    · rw [block_rl]; rfl
    · rw [block_rr]; rfl
  · refine ⟨D+1,?_⟩
    exact fun i j n hn=>block_degree (A:=rz a a) (D:=rz b b)
      (fun _ _ _ _=>rfl) hD (fun _ _ _ _=>rfl) (fun _ _ _ _=>rfl) i j n (by omega)

theorem lower_elem {a b : Nat} (Y : Rect Int b a) (fin : ∃ D, Degree D Y) :
    Elem (lower Y) := by
  obtain ⟨D,hD⟩ := fin
  let L := block (rz a a) (rz a b) Y (rz b b)
  have e : lower Y=radd AnalyticMatrix.I L := by
    rw [←block_I a b]
    funext i j n
    refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j <;>
      simp [AbsoluteLinearization.lower,L,radd,blockDiag,rz]
  rw [e]
  apply separated_elementary (P:=fun i=>a≤i.val) (Q:=fun j=>j.val<a) (by intro i h h'; omega)
  · intro i j n
    unfold L
    refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j hn
    · rw [block_ll]; rfl
    · rw [block_lr]; rfl
    · have a1 : (Fin.castAdd b j).val<a := j.isLt
      have b1 : a≤(Fin.natAdd a i).val := by simp
      exact (hn ⟨b1,a1⟩).elim
    · rw [block_rr]; rfl
  · refine ⟨D+1,?_⟩
    exact fun i j n hn=>block_degree (A:=rz a a) (D:=rz b b)
      (fun _ _ _ _=>rfl) (fun _ _ _ _=>rfl) hD (fun _ _ _ _=>rfl) i j n (by omega)


open Signed

def zMono {a b : Nat} (D : Nat) (R : ZMat b a) : Rect Int a b :=
  mono D (fun i j=>R.entry j i)

theorem zMono_degree {a b : Nat} (D : Nat) (R : ZMat b a) :
    Degree D (zMono D R) := mono_degree _ _

theorem zMono_mul {a b c : Nat} (p q : Nat) (S : ZMat b a) (R : ZMat c b) :
    rmul (zMono p S) (zMono q R) = zMono (p+q) (R.mul S) := by
  funext i j n
  unfold rmul zMono
  have E (k : Fin b) : mul (mono p (fun i j=>S.entry j i) i k) (mono q (fun i j=>R.entry j i) k j) n =
      if n=p+q then S.entry k i*R.entry j k else 0 := by
    unfold mono
    rw [scalar_mono_mul]
    by_cases h : p≤n
    · rw [if_pos h]
      by_cases e : n=p+q
      · simp [e]
      · simp [e,show n-p≠q by omega]
    · simp [h,show n≠p+q by omega]
  simp only [E]
  unfold mono
  by_cases e : n=p+q
  · rw [if_pos e]
    simp only [e,if_true]
    change sum b (fun k=>S.entry k i*R.entry j k)=S (R (unitVec j)) i
    rw [signed_action_sum]
    rfl
  · simp only [if_neg e]
    exact sum_zero _ (fun _=>rfl)

theorem zMono_id {d : Nat} (R : ZMat d d) (id : ∀ x,R x=x) :
    zMono 0 R=AnalyticMatrix.I := by
  funext i j n
  unfold zMono mono ZMat.entry AnalyticMatrix.I SeriesDeterminant.identity SeriesInverse.unit
  simp only [id]
  unfold unitVec
  by_cases z : n=0 <;> by_cases e : i=j <;> simp [z,e,Ne.symm]

theorem zMono_congr {a b : Nat} {R S : ZMat a b} (D : Nat) (h : ∀ x,R x=S x) :
    zMono D R=zMono D S := by
  have e := ZMat.ext (funext h)
  rw [e]

theorem neg_degree {a b D : Nat} {A : Rect Int a b} (h : Degree D A) :
    Degree D (rneg A) := by intro i j n hn; simp [rneg,h i j n hn]

theorem rmul_neg_left {a b c : Nat} (A : Rect Int a b) (B : Rect Int b c) :
    rmul (rneg A) B=rneg (rmul A B) := by
  funext i j n
  unfold rmul rneg
  have H (k : Fin b) : mul (fun n=> -A i k n) (B k j) n= -mul (A i k) (B k j) n := by
    exact congrFun (SeriesDeterminant.left_neg _ _) n
  simp only [H]
  let V : Fin b→Int := fun k=>mul (A i k) (B k j) n
  change sum b (fun k=> -V k)=-sum b V
  clear_value V
  clear A B i j H
  induction b with
  | zero=>rfl
  | succ b ih=>rw [sum,sum,ih]; omega

theorem rmul_sub_left_r {a b c : Nat} (A B : Rect Int a b) (C : Rect Int b c) :
    rmul (rsub A B) C=rsub (rmul A C) (rmul B C) := by
  unfold rsub
  rw [rmul_add_left,rmul_neg_left]

theorem add_neg_r {a b : Nat} (X : Rect Int a b) : radd X (rneg X)=rz a b := by
  funext i j n; unfold radd rneg rz; omega

theorem neg_add_r {a b : Nat} (X : Rect Int a b) : radd (rneg X) X=rz a b := by
  funext i j n; unfold radd rneg rz; omega

theorem neg_neg_r {a b : Nat} (X : Rect Int a b) : rneg (rneg X)=X := by
  funext i j n; unfold rneg; omega

/-- Two inverse rectangular coordinate maps give an elementary block swap.
This avoids assuming that equality of the two (isomorphic) free ranks
has already been proved. -/
def swap {a b : Nat} (B : Rect Int a b) (C : Rect Int b a) : PM (a+b) :=
  rmul (upper B) (rmul (AbsoluteLinearization.lower (rneg C)) (upper B))

theorem swap_eq {a b : Nat} (B : Rect Int a b) (C : Rect Int b a)
    (bc : rmul B C=AnalyticMatrix.I) (cb : rmul C B=AnalyticMatrix.I) :
    swap B C=block (rz a a) B (rneg C) (rz b b) := by
  unfold swap upper AbsoluteLinearization.lower
  rw [block_mul,block_mul]
  simp only [zero_left_r,zero_right_r,zero_add_r,add_zero_r,SeriesBlockComparison.left_id,SeriesBlockComparison.right_id]
  rw [rmul_neg_left,rmul_neg_right,bc,cb,add_neg_r,neg_add_r,zero_right_r,add_zero_r]
  
theorem swap_elem {a b : Nat} (B : Rect Int a b) (C : Rect Int b a)
    (pb : ∃ D,Degree D B) (pc : ∃ D,Degree D C) :
    Elem (swap B C) := by
  obtain ⟨D,hD⟩ := pc
  exact (upper_elem B pb).mul ((lower_elem (rneg C) ⟨D,neg_degree hD⟩).mul (upper_elem B pb))

theorem swap_inv_eq {a b : Nat} (B : Rect Int a b) (C : Rect Int b a)
    (bc : rmul B C=AnalyticMatrix.I) (cb : rmul C B=AnalyticMatrix.I) :
    rmul (swap B C) (swap (rneg B) (rneg C))=AnalyticMatrix.I := by
  rw [swap_eq B C bc cb,swap_eq (rneg B) (rneg C) (by rw [rmul_neg_left,rmul_neg_right,neg_neg_r,bc])
    (by rw [rmul_neg_left,rmul_neg_right,neg_neg_r,cb])]
  rw [block_mul]
  simp only [neg_neg_r,zero_left_r,zero_right_r,zero_add_r,add_zero_r,rmul_neg_left,rmul_neg_right,bc,cb]
  exact block_I a b

theorem nil_late {d : Nat} (N : ZMat d d) (x : Vec d) {k l : Nat}
    (le : k≤l) (nil : N.iter k x=fun _=>0) : N.iter l x=fun _=>0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
  induction s with
  | zero=>exact nil
  | succ s ih=>
    change N (N.iter (k+s) x)=fun _=>0
    rw [ih (by omega),ZMat.zero]

def flagCoord {d t : Nat} {N : ZMat d d} (F : NilFlag N t) : ZMat F.m F.m :=
  (F.B.mul N).mul F.C

theorem flag_coord_support {d t : Nat} {N : ZMat d d} (F : NilFlag N t) :
    ∀ i j, F.grade j≤F.grade i → (flagCoord F).entry j i=0 := by
  intro i j le
  change F.C (N (F.B (unitVec j))) i=0
  apply F.vanish
  apply nil_late _ _ le
  rw [N.turn]
  exact F.killed j

theorem flag_linear_elem {d t : Nat} {N : ZMat d d} (F : NilFlag N t) :
    Elem (linear (flagCoord F)) := by
  unfold linear rsub
  apply graded_elementary (g:=F.grade) _ _ F.lt
  · intro i j n hn
    unfold rneg mono
    simp [flag_coord_support F i j hn]
  · exact ⟨2,fun i j n hn=>neg_degree (mono_degree 1 _) _ _ _ (by omega)⟩

/-- In a kernel-adapted integral basis, the nilpotent factor is generated
by exact polynomial roots. Transfer that generation back to the original
basis by an elementary rectangular swap and identity stabilization. -/
theorem nilpotent_stable_elem {d : Nat} (N : ZMat d d) (t : Nat)
    (nil : ∀ x,N.iter t x=fun _=>0) : ∃ s,Elem (AbsoluteLinearization.pad s (linear N)) := by
  obtain ⟨F⟩ := NilFlag.nonempty t nil
  let B := zMono 0 F.B
  let C := zMono 0 F.C
  let J := flagCoord F
  have bc : rmul B C=AnalyticMatrix.I := by
    unfold B C
    rw [zMono_mul]; exact zMono_id _ F.bc
  have cb : rmul C B=AnalyticMatrix.I := by
    unfold B C
    rw [zMono_mul]; exact zMono_id _ F.cb
  have intertwine : rmul B (linear J)=rmul (linear N) B := by
    change rmul B (rsub AnalyticMatrix.I (zMono 1 J))=rmul (rsub AnalyticMatrix.I (zMono 1 N)) B
    rw [rmul_sub_right,rmul_sub_left_r,SeriesBlockComparison.right_id,SeriesBlockComparison.left_id]
    unfold B
    rw [zMono_mul,zMono_mul]
    congr 1
    apply zMono_congr
    intro x
    change F.B (F.C (N (F.B x)))=N (F.B x)
    exact F.bc _
  have lhs : rmul (swap B C) (blockDiag (AnalyticMatrix.I : PM d) (linear J)) =
      rmul (AbsoluteLinearization.pad F.m (linear N)) (swap B C) := by
    rw [swap_eq B C bc cb]
    unfold AbsoluteLinearization.pad blockDiag
    rw [block_mul,block_mul]
    simp only [zero_left_r,zero_right_r,zero_add_r,add_zero_r,SeriesBlockComparison.left_id,SeriesBlockComparison.right_id,intertwine]
  have e : rmul (rmul (swap B C) (blockDiag (AnalyticMatrix.I : PM d) (linear J)))
      (swap (rneg B) (rneg C)) = AbsoluteLinearization.pad F.m (linear N) := by
    rw [lhs,rmul_assoc,swap_inv_eq B C bc cb,SeriesBlockComparison.right_id]
  refine ⟨F.m,?_⟩
  rw [←e]
  have pb : Degree 0 B := zMono_degree _ _
  have pc : Degree 0 C := zMono_degree _ _
  exact ((swap_elem B C ⟨0,pb⟩ ⟨0,pc⟩).mul ((flag_linear_elem F).prepend d)).mul
    (swap_elem (rneg B) (rneg C) ⟨0,neg_degree pb⟩ ⟨0,neg_degree pc⟩)


def recast {d e : Nat} (h : d=e) (A : PM d) : PM e :=
  fun i j=>A (Fin.cast h.symm i) (Fin.cast h.symm j)

theorem Elem.recast {d e : Nat} {A : PM d} (h : d=e) (p : Elem A) : Elem (recast h A) := by
  cases h
  exact p

theorem pad_code {d b : Nat} (A : PM d) (i j : Fin (d+b)) (n : Nat) :
    AbsoluteLinearization.pad b A i j n =
    if hi : i.val<d then (if hj : j.val<d then A ⟨i.val,hi⟩ ⟨j.val,hj⟩ n else 0)
    else (if i=j then SeriesInverse.unit Int n else 0) := by
  unfold AbsoluteLinearization.pad blockDiag
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
  · rw [block_ll,dif_pos (show (Fin.castAdd b i).val<d from i.isLt),dif_pos (show (Fin.castAdd b j).val<d from j.isLt)]
    rfl
  · rw [block_lr,dif_pos (show (Fin.castAdd b i).val<d from i.isLt),
      dif_neg (show ¬(Fin.natAdd d j).val<d by simp)]
    rfl
  · rw [block_rl,dif_neg (show ¬(Fin.natAdd d i).val<d by simp),
      if_neg (show Fin.natAdd d i≠Fin.castAdd b j from fun e=>by
        have := congrArg Fin.val e
        simp at this
        omega)]
    rfl
  · rw [block_rr,dif_neg (show ¬(Fin.natAdd d i).val<d by simp)]
    unfold AnalyticMatrix.I SeriesDeterminant.identity
    by_cases h : i=j
    · subst j; simp
    · have ne : Fin.natAdd d i≠Fin.natAdd d j := fun z=>h (Fin.ext (by
        have := congrArg (fun x : Fin (d+b)=>x.val) z
        simp at this; omega))
      simp [h,ne]

theorem pad_assoc {d b c : Nat} (A : PM d) :
    recast (Nat.add_assoc d b c) (AbsoluteLinearization.pad c (AbsoluteLinearization.pad b A)) =
      AbsoluteLinearization.pad (b+c) A := by
  funext i j n
  unfold recast
  rw [pad_code,pad_code A]
  have hi : (Fin.cast (Nat.add_assoc d b c).symm i).val=i.val := rfl
  have hj : (Fin.cast (Nat.add_assoc d b c).symm j).val=j.val := rfl
  by_cases it : i.val<d+b
  · rw [dif_pos (show (Fin.cast (Nat.add_assoc d b c).symm i).val<d+b from it)]
    by_cases jt : j.val<d+b
    · rw [dif_pos (show (Fin.cast (Nat.add_assoc d b c).symm j).val<d+b from jt),pad_code]
      simp [Fin.ext_iff]
    · rw [dif_neg (show ¬(Fin.cast (Nat.add_assoc d b c).symm j).val<d+b from jt)]
      by_cases iu : i.val<d
      · rw [dif_pos iu,dif_neg (by omega)]
      · rw [dif_neg iu,if_neg (fun eq=>by subst j; omega)]
  · rw [dif_neg (show ¬(Fin.cast (Nat.add_assoc d b c).symm i).val<d+b from it),dif_neg (by omega)]
    have e : Fin.cast (Nat.add_assoc d b c).symm i=Fin.cast (Nat.add_assoc d b c).symm j ↔ i=j := by
      exact ⟨fun z=>Fin.ext (congrArg (fun x : Fin ((d+b)+c)=>x.val) z),congrArg _⟩
    simp only [e]

theorem Reduces.stable_elem {d : Nat} {A : PM d} (R : Reduces A) :
    ∃ s,Elem (AbsoluteLinearization.pad s A) := by
  induction R with
  | nilpotent N n h => exact nilpotent_stable_elem N n h
  | @step d D A next ih =>
    obtain ⟨s,h⟩ := ih
    let X := mono D (fun i j=>A i j (D+1))
    let Y := tI d
    have e : AbsoluteLinearization.pad d A =
        rmul (upper (rneg X)) (rmul (step A D) (AbsoluteLinearization.lower Y)) := by
      rw [step_eq]
      change _=rmul (upper (rneg X)) (rmul (rmul (upper X) (rmul (AbsoluteLinearization.pad d A)
        (AbsoluteLinearization.lower (rneg Y)))) (AbsoluteLinearization.lower Y))
      rw [rmul_assoc (upper X),rmul_assoc (AbsoluteLinearization.pad d A),
        (lower_inv Y).2,SeriesBlockComparison.right_id,←rmul_assoc,(upper_inv X).2,SeriesBlockComparison.left_id]
    have p : Elem (AbsoluteLinearization.pad s (AbsoluteLinearization.pad d A)) := by
      rw [e,←pad_mul,←pad_mul]
      exact ((upper_elem (rneg X) ⟨D,neg_degree (mono_degree D _)⟩).pad s).mul
        (h.mul ((lower_elem Y ⟨1,mono_degree 1 _⟩).pad s))
    exact ⟨d+s,pad_assoc A ▸ p.recast (Nat.add_assoc d d s)⟩

/-- Stable absolute generation at every normalized determinant-one
integral polynomial matrix. This is a stable result, not fixed-rank
generation. The number of extra identity coordinates may depend on the
given polynomial matrix. -/
theorem normalized_stable_elem {d : Nat} {A : PM d}
    (p : Polynomial A) (deep : DeepMatrix 1 A) (detA : det A=SeriesInverse.unit Int) :
    ∃ s,Elem (AbsoluteLinearization.pad s A) := by
  obtain ⟨R⟩ := normalized_det_one_linearize p deep detA
  exact Reduces.stable_elem R


open LayerSymbol.Poly

/-- Exact ordinary integral word readout, without an ambient ordered
field or norm bound. -/
def wordMatrix {d : Nat} : W (Fin d) → PM d
  | .one=>AnalyticMatrix.I
  | .e i j p s=>if i=j then AnalyticMatrix.I else shear i j (atom p s)
  | .mul u v=>rmul (wordMatrix u) (wordMatrix v)

def columns {d : Nat} (v : Fin d→V (Fin d)) : PM d :=
  fun i j n=>v j i n

theorem atom_mul_int (p n : Nat) (s : Bool) (x : Nat→Int) :
    mul (atom p s) x n=if p≤n then (if s then -(x (n-p)) else x (n-p)) else 0 := by
  unfold atom
  rw [scalar_mono_mul]
  by_cases h : p≤n <;> cases s <;> simp [h]

theorem word_action {d : Nat} (w : W (Fin d)) (v : Fin d→V (Fin d)) :
    rmul (wordMatrix w) (columns v)=columns (fun j=>w.act (v j)) := by
  induction w generalizing v with
  | one => exact SeriesBlockComparison.left_id _
  | e i j p s =>
    by_cases h : i=j
    · rw [wordMatrix,if_pos h]
      subst j
      rw [SeriesBlockComparison.left_id]
      funext a b n
      simp [columns,W.act]
    · rw [wordMatrix,if_neg h,←elementary_eq ⟨i,j,h,atom p s⟩]
      change compose (elementary ⟨i,j,h,atom p s⟩) (columns v)=_
      unfold elementary
      rw [compose_addRow,identity_left]
      funext a b n
      unfold addRow columns W.act
      rw [atom_mul_int]
      by_cases e : a=i <;> by_cases hp : p≤n <;> cases s <;> simp [e,h,hp] <;> omega
  | mul u w ihu ihw =>
    change rmul (rmul (wordMatrix u) (wordMatrix w)) (columns v)=_
    rw [rmul_assoc,ihw,ihu]
    rfl

theorem word_coeff {d : Nat} (w : W (Fin d)) (i j : Fin d) (n : Nat) :
    wordMatrix w i j n=w.act (LayerSymbol.Poly.unit j) i n := by
  have E : columns (fun j : Fin d=>LayerSymbol.Poly.unit j)=AnalyticMatrix.I := by
    funext a b k
    unfold columns LayerSymbol.Poly.unit AnalyticMatrix.I SeriesDeterminant.identity SeriesInverse.unit
    by_cases eq : a=b <;> by_cases zero : k=0 <;> simp [eq,zero]
  have h := word_action w (fun j=>LayerSymbol.Poly.unit j)
  rw [E,SeriesBlockComparison.right_id] at h
  exact congrArg (fun M=>M i j n) h

theorem atomPath_word {d : Nat} (i j : Fin d) (ne : i≠j) {x y : Nat→Int} {N : Nat}
    (h : AtomPath x 0 N y) : ∃ w : W (Fin d),wordMatrix w=shear i j y := by
  induction h with
  | start =>
    refine ⟨1,?_⟩
    change AnalyticMatrix.I=shear i j (fun _=>0)
    funext a b n
    unfold shear add sparse
    split <;> simp
  | @step y py k lo hi negative dom ih =>
    obtain ⟨w,eq⟩ := ih
    refine ⟨w*W.e i j k negative,?_⟩
    change compose (wordMatrix w) (wordMatrix (W.e i j k negative))=_
    rw [eq,wordMatrix,if_neg ne]
    exact AnalyticRoots.shear_sum i j ne _ _

theorem root_word {d : Nat} (i j : Fin d) (ne : i≠j) {x : Nat→Int} (h : FiniteLabel x) :
    ∃ w : W (Fin d),wordMatrix w=shear i j x := by
  obtain ⟨N,hN⟩ := h
  have dx : Delay 0 x := fun _ h=>False.elim (by omega)
  have ix : Integral x := fun n=>⟨x n,rfl⟩
  exact atomPath_word i j ne (atomize dx ix hN)

theorem Elem.word {d : Nat} {A : PM d} (h : Elem A) :
    ∃ w : W (Fin d),wordMatrix w=A := by
  induction h with
  | one=>exact ⟨1,rfl⟩
  | root i j ne finite=>exact root_word i j ne finite
  | mul hA hB ihA ihB =>
    obtain ⟨u,eu⟩ := ihA
    obtain ⟨v,ev⟩ := ihB
    refine ⟨u*v,?_⟩
    change rmul (wordMatrix u) (wordMatrix v)=_
    rw [eu,ev]

/-- Every normalized determinant-one input admits an actual finite
signed-monomial word after identity stabilization. The equality here is
the project’s stream-action equality, not just determinant or jet equality. -/
theorem normalized_stable_word {d : Nat} {A : PM d}
    (p : Polynomial A) (deep : DeepMatrix 1 A) (detA : det A=SeriesInverse.unit Int) :
    ∃ s, ∃ w : W (Fin (d+s)), ∀ i j n,
      w.act (LayerSymbol.Poly.unit j) i n=AbsoluteLinearization.pad s A i j n := by
  obtain ⟨s,h⟩ := normalized_stable_elem p deep detA
  obtain ⟨w,eq⟩ := h.word
  refine ⟨s,w,fun i j n=>?_⟩
  rw [←word_coeff,eq]

#print axioms normalized_stable_word
#print axioms normalized_stable_elem
#print axioms nilpotent_stable_elem
#print axioms graded_elementary
#print axioms upper_elem
#print axioms lower_elem
end SFTDimension.AbsoluteStableWords
