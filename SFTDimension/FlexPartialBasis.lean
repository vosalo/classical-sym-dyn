import SFTDimension.FlexPickBasis

/-! Extend a basis drawn from any predicate to a rational frame, with
unused coordinate functionals vanishing on the entire predicate. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.CoordinateClearance FilteredRadical
variable {m : Nat}

/-- If both the old and new vectors at the exchanged slot lie in the
kernel of an old dual coordinate, that coordinate survives unchanged. -/
theorem exchange_preserve (F G : U (End m)) {i j : Fin m}
    (other : ∀ k, k≠i→G.back (End.basis k)=F.back (End.basis k))
    (ji : j≠i) (h : F.val (G.back (End.basis i)) j=0) (x : VecQ m) :
    G.val x j=F.val x j := by
  let R : End m := ⟨fun y _=>y j,⟨by intros; rfl,by intros; rfl⟩⟩
  have e : R*F.val*G.back=R := by
    apply End.eq_basis
    intro k l
    change F.val (G.back (End.basis k)) j=End.basis k j
    by_cases ki : k=i
    · subst k; rw [h,End.basis,if_neg (Ne.symm ji)]
    · rw [other k ki,unit_val]
  have f := congrArg (fun M : End m=>M*G.val) e
  dsimp only at f
  rw [mul_assoc (R*F.val),G.l,mul_one] at f
  exact congrFun (congrFun (congrArg End.run f.symm) x) j

theorem partial_basis (P : VecQ m → Prop) :
    ∃ F : U (End m), ∀ i, P (F.back (End.basis i)) ∨ ∀ x, P x → F.val x i=0 := by
  have aux (n : Nat) (hn : n≤m) :
      ∃ F : U (End m), ∀ i : Fin m, i.val<n→
        P (F.back (End.basis i)) ∨ ∀ x, P x → F.val x i=0 := by
    induction n with
    | zero => exact ⟨⟨1,1,mul_one _,mul_one _⟩,by intros; omega⟩
    | succ n ih =>
      let i : Fin m := ⟨n,by omega⟩
      have vi : i.val=n := rfl
      obtain ⟨F,hF⟩ := ih (by omega)
      by_cases ex : ∃ y, P y ∧ F.val y i≠0
      · obtain ⟨y,hy,ne⟩ := ex
        obtain ⟨G,gi,g⟩ := exchange F i y ne
        refine ⟨G,?_⟩
        intro j hj
        by_cases ji : j=i
        · rw [ji,gi]; exact .inl hy
        · rcases hF j (by omega) with pj|z
          · rw [g _ ji]; exact .inl pj
          · right
            intro x hx
            rw [exchange_preserve F G g ji (by rw [gi]; exact z _ hy),z x hx]
      · refine ⟨F,?_⟩
        intro j hj
        by_cases ji : j=i
        · subst j
          exact .inr fun x hx=>Classical.byContradiction (fun ne=>ex ⟨x,hx,ne⟩)
        · exact hF j (by omega)
  obtain ⟨F,hF⟩ := aux m (Nat.le_refl _)
  exact ⟨F,fun i=>hF i i.isLt⟩

open OrderGraph.Normalization (zero plus scale)
open RationalLatticeBasis (denom compress expand_compress denom_ne_zero expand)
open ShortLayer

theorem frame_clear (F : U (End m)) (y : VecQ m) :
    ∃ (D : Nat) (c : Nat → Int), 0<D ∧
      (∀ i : Fin m, F.val y i=0 → c i.val=0) ∧
      (D:Int) • y = linear (axes F.back) c m := by
  let gs := [F.val y]
  obtain ⟨D,hD⟩ : ∃ D : Nat, denom gs=(D:Rat) := ⟨_,rfl⟩
  have pos : 0<D := by
    have ne := denom_ne_zero gs
    rw [hD] at ne
    exact Nat.pos_of_ne_zero (fun e=>ne (by simp [e]))
  let z := compress (denom gs) (F.val y)
  let c (k : Nat) := if h : k<m then z ⟨k,h⟩ else 0
  have ec : (fun i : Fin m=> c i.val)=z := by funext i; simp [c]
  have ez : End.castVec z=scale (D:Rat) (F.val y) := by
    rw [←hD]
    funext j
    change (z j:Rat) = denom gs * (F.val y j)
    rw [←congrFun (expand_compress gs (x:=F.val y) (by simp [gs])) j]
    change (z j:Rat) = denom gs * ((denom gs)⁻¹*(z j:Rat))
    rw [←mul_assoc,Rat.mul_inv_cancel _ (denom_ne_zero _),one_mul]
  refine ⟨D,c,pos,?_,?_⟩
  · intro i hi
    change (fun j : Fin m=>c j.val) i=0
    rw [ec]
    simp [z,compress,hi]
  · rw [axes_linear,ec,ez,F.back.lin.mul,unit_back]
    change scale ((D:Int):Rat) y=_
    rw [Rat.intCast_natCast]

theorem space_axes {W : Lat m} (hw : Normalization.Space W)
    (F : U (End m)) (incl : ∀ i,W (F.back (End.basis i))) (y : VecQ m) : W y := by
  obtain ⟨D,c,p,_,e⟩ := frame_clear F y
  have aux (n : Nat) (h : n≤m) : W (linear (axes F.back) c n) := by
    induction n with
    | zero => exact hw.zero
    | succ k ih =>
      rw [linear]
      apply hw.add (ih (by omega))
      rw [axes,dif_pos (show k<m by omega)]
      exact hw.mul _ (incl _)
  have w := aux m (Nat.le_refl _)
  rw [←e] at w
  have t := hw.mul (D:Rat)⁻¹ w
  have z : scale (D:Rat)⁻¹ ((D:Int) • y)=y := by
    funext i
    change (D:Rat)⁻¹ * (((D:Int):Rat)*y i)=y i
    rw [Rat.intCast_natCast,←mul_assoc,Rat.mul_comm (D:Rat)⁻¹,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr p)),one_mul]
  rwa [z] at t

theorem span_clear {P W : Lat m} (hw : Normalization.Space W)
    (incl : ∀ x,P x→W x)
    (gen : ∀ Z : Lat m, Normalization.Space Z → (∀ x,P x→Z x) → ∀ x,W x→Z x)
    (out : ∃ x, ¬ W x) {y : VecQ m} (hy : W y) :
    ∃ (w : Nat → VecQ m) (D : Nat) (c : Nat → Int), 0<D ∧
      (∀ i, i<m-1 → P (w i) ∨ w i=zero) ∧
      (D:Int) • y = ShortLayer.linear w c (m-1) := by
  obtain ⟨F,hF⟩ := partial_basis P
  obtain ⟨D,c,p,ec,e⟩ := frame_clear F y
  have live (i : Fin m) (u : c i.val ≠ 0) : P (F.back (End.basis i)) := by
    rcases hF i with h|h
    · exact h
    let Z : Lat m := fun x=>F.val x i=0
    have sp : Normalization.Space Z := by
      refine ⟨by unfold Z; rw [F.val.lin.zero]; rfl,?_,?_⟩
      · intro x z hx hz
        unfold Z at hx hz ⊢
        rw [F.val.lin.add]
        simp only [plus,hx,hz,add_zero]
      · intro b x hx
        unfold Z at hx ⊢
        rw [F.val.lin.mul]
        simp only [scale,hx,mul_zero]
    exact (u (ec i (gen Z sp h _ hy))).elim
  have ex : ∃ i : Fin m, c i.val=0 := by
    apply Classical.byContradiction
    intro no
    obtain ⟨x,hx⟩ := out
    exact hx (space_axes hw F (fun i=>incl _ (live i (fun z=>no ⟨i,z⟩))) x)
  obtain ⟨i,hi⟩ := ex
  let w (k : Nat) := if c k=0 then (zero : VecQ m) else axes F.back k
  have lift (k : Nat) : linear (axes F.back) c k=linear w c k := by
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [linear,linear,ih]
      by_cases a : c n=0
      · rw [a,IntModule.zero_zsmul,IntModule.zero_zsmul]
      · rw [show w n=axes F.back n from if_neg a]
  have ok (k) (hk : k<m) : P (w k) ∨ w k=zero := by
    by_cases a : c k=0
    · exact .inr (if_pos a)
    · rw [show w k=axes F.back k from if_neg a,axes,dif_pos hk]
      exact .inl (live ⟨k,hk⟩ a)
  refine ⟨AtlasHeight.dropAt i.val w,D,AtlasHeight.dropAt i.val c,p,?_,?_⟩
  · intro k hk
    unfold AtlasHeight.dropAt
    split <;> apply ok <;> omega
  · have le : i.val<m-1+1 := by omega
    have t := AtlasHeight.isolate w c le
    rw [show m-1+1=m by omega,hi,IntModule.zero_zsmul,AddCommMonoid.zero_add] at t
    rw [e,lift,t]

#print axioms partial_basis
#print axioms span_clear
end SFTDimension.ClockTrace.Flex.Frame
