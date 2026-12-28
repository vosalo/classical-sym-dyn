import SFTDimension.FlexPreparation

/-! Extract an independent family from an arbitrary spanning predicate.
Only coordinate hyperplanes and single-column updates are needed. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.CoordinateClearance FilteredRadical
open OrderGraph.Normalization (zero plus scale minus)
variable {m : Nat}

def shear (i : Fin m) (w : VecQ m) : End m where
  run x := plus x (scale (x i) w)
  lin := by
    constructor
    · intro x y; funext j; simp only [plus,scale]; grind
    · intro c x; funext j; simp only [plus,scale]; grind

theorem shear_inv (i : Fin m) (w : VecQ m) (ne : 1+w i ≠ 0) :
    shear i (scale ((-1)/(1+w i)) w)*shear i w=1 := by
  let c := (-1)/(1+w i)
  have e : (1+w i)*c= -1 := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel ne
  apply End.ext; funext x
  change shear i (scale c w) (shear i w x) = (1:End m) x
  rw [one_eval]
  funext j
  change x j+x i*w j+(x i+x i*w i)*(c*w j)=x j
  rw [show x i+x i*w i=x i*(1+w i) by grind,
    Rat.mul_assoc (x i), ←Rat.mul_assoc (1+w i),e]
  grind

theorem exchange (F : U (End m)) (i : Fin m) (y : VecQ m) (ne : F.val y i ≠ 0) :
    ∃ G : U (End m), G.back (End.basis i)=y ∧
      ∀ j, j≠i→G.back (End.basis j)=F.back (End.basis j) := by
  let w := minus (F.val y) (End.basis i)
  have hw : 1+w i ≠ 0 := by simp only [w,minus,End.basis]; grind
  let C := shear i w
  let B := shear i (scale ((-1)/(1+w i)) w)
  have bc : B*C=1 := shear_inv _ _ hw
  have cb := End.direct_finite C B bc
  let G : U (End m) := ⟨B*F.val,F.back*C,by
    rw [mul_assoc,←mul_assoc C,cb,one_mul,F.l],by
    rw [mul_assoc,←mul_assoc F.val,F.r,one_mul,bc]⟩
  refine ⟨G,?_,?_⟩
  · have c : C (End.basis i)=F.val y := by
      funext j; simp only [C,shear,plus,scale,w,minus,End.basis]; grind
    change F.back (C (End.basis i))=y
    rw [c,unit_back]
  · intro j hj
    have c : C (End.basis j)=End.basis j := by
      funext k; simp only [C,shear,plus,scale,End.basis,if_neg hj]; grind
    exact congrArg F.back.run c

theorem pick_basis (P : VecQ m → Prop)
    (h : ∀ W : Lat m, Normalization.Space W → (∀ x, P x → W x) → ∀ x, W x) :
    ∃ F : U (End m), ∀ i, P (F.back (End.basis i)) := by
  have aux (n : Nat) (hn : n≤m) :
      ∃ F : U (End m), ∀ i : Fin m, i.val<n→P (F.back (End.basis i)) := by
    induction n with
    | zero => exact ⟨⟨1,1,mul_one _,mul_one _⟩,by intros; omega⟩
    | succ n ih =>
      let i : Fin m := ⟨n,by omega⟩
      obtain ⟨F,hF⟩ := ih (by omega)
      have ex : ∃ y, P y ∧ F.val y i≠0 := by
        apply Classical.byContradiction
        intro no
        let W : Lat m := fun x=>F.val x i=0
        have sp : Normalization.Space W := by
          refine ⟨by unfold W; rw [F.val.lin.zero]; rfl,?_,?_⟩
          · intro x y hx hy
            unfold W at *
            rw [F.val.lin.add]
            simp only [plus,hx,hy,add_zero]
          · intro c x hx
            unfold W at *
            rw [F.val.lin.mul]
            simp only [scale,hx,mul_zero]
        have incl : ∀ x, P x→W x := fun x hx=>Classical.byContradiction
          (fun ne=>no ⟨x,hx,ne⟩)
        have u := h W sp incl (F.back (End.basis i))
        unfold W at u
        rw [unit_val,End.basis,if_pos rfl] at u
        contradiction
      obtain ⟨y,hy,ne⟩ := ex
      obtain ⟨G,gi,g⟩ := exchange F i y ne
      refine ⟨G,?_⟩
      intro j hj
      by_cases ji : j=i
      · rw [ji,gi]; exact hy
      · rw [g _ ji]
        exact hF j (by have t : i.val=n := rfl; omega)
  obtain ⟨F,hF⟩ := aux m (Nat.le_refl _)
  exact ⟨F,fun i=>hF i i.isLt⟩

#print axioms pick_basis
end SFTDimension.ClockTrace.Flex.Frame
