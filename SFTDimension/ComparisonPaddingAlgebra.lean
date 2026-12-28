import SFTDimension.RotorComparisonFlexible
import SFTDimension.SignedStationaryComponent
import SFTDimension.RelativeCardinality

/-! Independent block padding of the *exact* presentation comparison.
The appended clocks are only a measuring device; no claim that an
augmented positive graph descends to an original positive path is made. -/
namespace SFTDimension.Signed.Countdown.ComparisonPadding
open LayerSymbol LayerSymbol.Poly RelativeRankDescent PerronAppendWord
open RelationTail
variable {d a : Nat}

def tableSum (M : Table d) (C : Table a) : Table (d+a) :=
  fun i j => Fin.addCases (fun i => Fin.addCases (M i) (fun _ _=>0) j)
    (fun i => Fin.addCases (fun _ _=>0) (C i) j) i

@[simp] theorem tableSum_ll (M : Table d) (C : Table a) (i j : Fin d) :
    tableSum M C (left i) (left j)=M i j := by simp [tableSum]
@[simp] theorem tableSum_lr (M : Table d) (C : Table a) (i : Fin d) (j : Fin a) :
    tableSum M C (left i) (right j)=fun _=>0 := by simp [tableSum]
@[simp] theorem tableSum_rl (M : Table d) (C : Table a) (i : Fin a) (j : Fin d) :
    tableSum M C (right i) (left j)=fun _=>0 := by simp [tableSum]
@[simp] theorem tableSum_rr (M : Table d) (C : Table a) (i j : Fin a) :
    tableSum M C (right i) (right j)=C i j := by simp [tableSum]

theorem tableSum_bound {M : Table d} {C : Table a} {D E : Nat}
    (m : TableBound M D) (c : TableBound C E) : TableBound (tableSum M C) (max D E) := by
  intro i j h hh
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rw [tableSum_ll]; exact m _ _ _ (by omega)
  · rw [tableSum_lr]
  · rw [tableSum_rl]
  · rw [tableSum_rr]; exact c _ _ _ (by omega)

def mapWord (f : Fin d→Fin a) : W (Fin d)→W (Fin a)
  | .one=>1
  | .e i j p s=>.e (f i) (f j) p s
  | .mul u v=>mapWord f u*mapWord f v

theorem map_comp {b : Nat} (f : Fin d→Fin a) (g : Fin a→Fin b) (w : W (Fin d)) :
    mapWord g (mapWord f w)=mapWord (g∘f) w := by
  induction w <;> simp_all [mapWord]

theorem appendW_map (w : W (Fin d)) : appendW w=mapWord Fin.castSucc w := by
  induction w <;> simp_all [appendW,mapWord]; rfl

theorem padW_map (w : W (Fin d)) (a : Nat) : padW w a=mapWord (left (a:=a)) w := by
  induction a with
  | zero=>
    induction w with
    | one=>rfl
    | e i j p s=>rfl
    | mul u v hu hv=>change u*v=mapWord _ u*mapWord _ v; rw [←hu,←hv]; rfl
  | succ a ih=>
    rw [padW,appendW_map,ih,map_comp]
    rfl

theorem pad_mul (u v : W (Fin d)) (a : Nat) : padW (u*v) a=padW u a*padW v a := by
  simp [padW_map,mapWord]

theorem map_inv (f : Fin d→Fin a) (w : W (Fin d)) : mapWord f w⁻¹=(mapWord f w)⁻¹ := by
  induction w with
  | one=>rfl
  | e=>rfl
  | mul u v hu hv=>change mapWord f v⁻¹*mapWord f u⁻¹=(mapWord f v)⁻¹*(mapWord f u)⁻¹; rw [hu,hv]

theorem pad_inv (w : W (Fin d)) (a : Nat) : padW w⁻¹ a=(padW w a)⁻¹ := by simp [padW_map,map_inv]

theorem map_transpose (f : Fin d→Fin a) (w : W (Fin d)) :
    transposeWord (mapWord f w)=mapWord f (transposeWord w) := by
  induction w with
  | one=>rfl
  | e=>rfl
  | mul u v hu hv=>change transposeWord (mapWord f v)*transposeWord (mapWord f u)=mapWord f (transposeWord v)*mapWord f (transposeWord u); rw [hu,hv]

@[simp] theorem left_ne_right (i : Fin d) (j : Fin a) : left i≠right j := by
  intro h; have z:=congrArg (fun x : Fin (d+a)=>x.val) h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at z
  omega
@[simp] theorem right_ne_left (j : Fin a) (i : Fin d) : right j≠left i := Ne.symm (left_ne_right i j)
@[simp] theorem left_inj (i j : Fin d) : (left (a:=a) i=left j) ↔ i=j := by
  constructor
  · intro h; exact Fin.ext (congrArg (fun x : Fin (d+a)=>x.val) h)
  · intro h; rw [h]
@[simp] theorem right_inj (i j : Fin a) : (right (d:=d) i=right j) ↔ i=j := by
  constructor
  · intro h; have z:=congrArg (fun x : Fin (d+a)=>x.val) h
    apply Fin.ext; simp only [Fin.val_natAdd] at z; omega
  · intro h; rw [h]

theorem pad_act_left (w : W (Fin d)) (v : V (Fin (d+a))) (i : Fin d) (n : Nat) :
    (padW w a).act v (left i) n=w.act (fun i=>v (left i)) i n := by
  rw [padW_map]
  induction w generalizing v i n with
  | one=>rfl
  | e j k p s=>simp [mapWord,W.act]
  | mul x y hx hy=>
    change (mapWord left x).act ((mapWord left y).act v) (left i) n=x.act (y.act (fun i=>v (left i))) i n
    rw [hx]
    have he : (fun i p=>(mapWord left y).act v (left i) p)=y.act (fun i=>v (left i)) := by
      funext i p
      exact hy v i p
    rw [he]

theorem pad_act_right (w : W (Fin d)) (v : V (Fin (d+a))) (i : Fin a) (n : Nat) :
    (padW w a).act v (right i) n=v (right i) n := by
  rw [padW_map]
  induction w generalizing v with
  | one=>rfl
  | e j k p s=>simp [mapWord,W.act]
  | mul x y hx hy=>change (mapWord left x).act ((mapWord left y).act v) (right i) n=_; rw [hx,hy]

theorem presentation_sum (M : Table d) (C : Table a) :
    presentation (tableSum M C)=tableSum (presentation M) (presentation C) := by
  funext i j n
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> cases n <;>
    simp [presentation]

theorem tableSum_transpose (M : Table d) (C : Table a) :
    transpose (tableSum M C)=tableSum (transpose M) (transpose C) := by
  funext i j n
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [transpose]

theorem leftApply_pad (u : W (Fin d)) (F : Table d) (G : Table a) :
    leftApply (padW u a) (tableSum F G)=tableSum (leftApply u F) G := by
  funext i j n
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rw [leftApply,pad_act_left,tableSum_ll,leftApply]; congr 2; funext k p; simp
  · rename_i i j
    rw [leftApply,pad_act_left,tableSum_lr]; have e : (fun k p=>tableSum F G (left k) (right j) p)=fun _ _=>0 := by funext k p; simp
    rw [e,word_zero]
  · rw [leftApply,pad_act_right,tableSum_rl,tableSum_rl]
  · rw [leftApply,pad_act_right,tableSum_rr,tableSum_rr]

theorem rightApply_pad (u : W (Fin d)) (F : Table d) (G : Table a) :
    rightApply (padW u a) (tableSum F G)=tableSum (rightApply u F) G := by
  unfold rightApply
  rw [show transposeWord (padW u a)=padW (transposeWord u) a by simp [padW_map,map_transpose],tableSum_transpose,leftApply_pad,tableSum_transpose,transpose_transpose]

theorem exact_pad {u w : W (Fin d)} {M Q : Table d} (C : Table a)
    (eq : leftApply u (presentation M)=rightApply w (presentation Q)) :
    leftApply (padW u a) (presentation (tableSum M C))=rightApply (padW w a) (presentation (tableSum Q C)) := by
  rw [presentation_sum,presentation_sum,leftApply_pad,rightApply_pad,eq]

#print axioms exact_pad
end SFTDimension.Signed.Countdown.ComparisonPadding
