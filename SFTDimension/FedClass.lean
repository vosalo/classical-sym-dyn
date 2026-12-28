import SFTDimension.FedGrowth

namespace SFTDimension.CycleFire
open Bridge Bipartite LoopTransfer MultiBridgeImage ArithMixReduce BridgeDecompose

variable {d e r f n : Nat} {P : Mat d d} {Q : Mat r r} {G : Mat f f} {H : Mat e e}
 {X Y Z U V : Mat d e} {D : Mat d r} {E : Mat e f}

/-- Same class modulo the integral Sylvester image. -/
def Same (P : Mat d d) (H : Mat e e) (X Y : Mat d e) := ∃ U V, Balance P H X Y U V

theorem Same.refl (P : Mat d d) (H : Mat e e) (X : Mat d e) : Same P H X X :=
  ⟨zero d e,zero d e,by simp [Balance]⟩

theorem Same.symm (h : Same P H X Y) : Same P H Y X := by
  obtain ⟨U,V,a⟩ := h
  refine ⟨V,U,Mat.ext ?_⟩
  funext x j
  have b := congrArg (fun M => M x j) a
  simp only [plus,Mat.thenM] at b ⊢
  omega

theorem Same.trans (h : Same P H X Y) (g : Same P H Y Z) : Same P H X Z := by
  obtain ⟨U,V,a⟩ := h
  obtain ⟨W,T,b⟩ := g
  refine ⟨plus U W,plus V T,Mat.ext ?_⟩
  funext x j
  have c := congrArg (fun M => M x j) a
  have l := congrArg (fun M => M x j) b
  simp only [plus,Mat.thenM,Mat.add] at c l ⊢
  omega

theorem Same.left {X Y : Mat r e} (h : Same Q H X Y) (c : P.thenM D = D.thenM Q) :
    Same P H (D.thenM X) (D.thenM Y) := by
  obtain ⟨U,V,a⟩ := h
  refine ⟨D.thenM U,D.thenM V,Mat.ext ?_⟩
  funext x j
  have eq : D (P x) = Q (D x) := congrArg (fun M => M x) c
  have b := congrArg (fun M => M (D x) j) a
  simpa only [plus,Mat.thenM,eq] using b

theorem Same.right (h : Same P H X Y) (c : H.thenM E = E.thenM G) :
    Same P G (X.thenM E) (Y.thenM E) := by
  obtain ⟨U,V,a⟩ := h
  refine ⟨U.thenM E,V.thenM E,Mat.ext ?_⟩
  funext x j
  have eq (z) : E (H z) = G (E z) := congrArg (fun M => M z) c
  have b := congrArg (fun M => E (M x) j) a
  simpa only [plus,Mat.thenM,Mat.add,eq] using b

private def rect (x : Bool × IJ d e → Nat) (b : Bool) :=
  Signed.matrix fun i j => x (b,i,j)

private theorem rect_add (x y : Bool × IJ d e → Nat) (b : Bool) :
    rect (fun i => x i + y i) b = plus (rect x b) (rect y b) := by
  apply Signed.mat_ext
  intro i j
  change _ = atPos _ (i,j)
  rw [read]
  simp only [atPos,rect,Signed.mult_matrix]

def equation (P : Mat d d) (H : Mat e e) (x : Bool × IJ d e → Nat) (j : IJ d e) : Int :=
  let U := rect x true
  let V := rect x false
  (P.thenM U) (unitVec j.1) j.2 + (V.thenM H) (unitVec j.1) j.2 -
  (P.thenM V) (unitVec j.1) j.2 - (U.thenM H) (unitVec j.1) j.2

private theorem eq_add (P : Mat d d) (H : Mat e e) (x y : Bool × IJ d e → Nat) (j : IJ d e) :
    equation P H (fun i => x i + y i) j = equation P H x j + equation P H y j := by
  simp only [equation,rect_add,plus,Mat.thenM,Mat.add]
  omega

def sameTest (P : Mat d d) (H : Mat e e) (X Y : Mat d e) :=
  LoopBinary.check ([true,false].flatMap fun b => (indices d e).map (Prod.mk b))
    (indices d e) (equation P H) (fun j => Y (unitVec j.1) j.2 - X (unitVec j.1) j.2)

theorem sameTest_iff : sameTest P H X Y = true ↔ Same P H X Y := by
  rw [sameTest,LoopBinary.check_iff _ _ _ _ _ mem_indices (eq_add _ _)]
  · constructor
    · rintro ⟨x,u⟩
      refine ⟨rect x true,rect x false,Mat.ext (funext (Mat.by_rows ?_))⟩
      intro i
      funext j
      have h := u (i,j)
      simp only [equation,plus] at h ⊢
      omega
    · rintro ⟨U,V,h⟩
      let x : Bool × IJ d e → Nat := fun t => mult (if t.1 then U else V) t.2.1 t.2.2
      have a : rect x true = U := Signed.mat_ext fun i j => Signed.mult_matrix _ i j
      have b : rect x false = V := Signed.mat_ext fun i j => Signed.mult_matrix _ i j
      refine ⟨x,fun j => ?_⟩
      have g := congrArg (fun M => M (unitVec j.1) j.2) h
      simp only [equation,a,b,plus] at g ⊢
      omega
  · intro j
    exact List.mem_flatMap.mpr ⟨j.1,by cases j.1 <;> simp,
      List.mem_map.mpr ⟨j.2,mem_indices _,rfl⟩⟩

end SFTDimension.CycleFire
