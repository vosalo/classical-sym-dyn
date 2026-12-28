import SFTDimension.FlexPartialBasis

/-! A rank function for rational coordinate subspaces. Maximize the
number of distinct basis positions in the predicate. An additional
direction enters by exchange outside the existing positions. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.CoordinateClearance FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale)
variable {m : Nat}

private theorem length_bound (l r : List (Fin m)) (h : l.Nodup)
    (sub : ∀ i∈l, i∈r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons i l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    have mem := sub i List.mem_cons_self
    have t := ih (r.erase i) nd (fun j hj=>
      (List.mem_erase_of_ne (show j≠i by rintro rfl; contradiction)).mpr
        (sub _ (List.mem_cons_of_mem _ hj)))
    rw [List.length_erase_of_mem mem] at t
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]; omega

def slots (W : Lat m) (k : Nat) : Prop :=
  ∃ (F : U (End m)) (l : List (Fin m)), l.Nodup ∧ l.length=k ∧
    ∀ i∈l, W (F.back (End.basis i))

theorem slots_bound {W : Lat m} {k} (h : slots W k) : k≤m := by
  obtain ⟨_,l,nd,rfl,_⟩ := h
  simpa only [List.length_finRange] using
    length_bound l (List.finRange m) nd (fun i _=>List.mem_finRange i)

private theorem largest (P : Nat→Prop) (p : P 0) (n : Nat) :
    ∃ k, P k ∧ ∀ j, j≤n→P j→j≤k := by
  induction n with
  | zero => exact ⟨0,p,fun _ h _=>h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨_,h,fun _ e _=>e⟩
    · obtain ⟨k,hk,b⟩ := ih
      refine ⟨k,hk,?_⟩
      intro j hj pj
      have ne : j≠n+1 := by rintro rfl; contradiction
      exact b j (by omega) pj

private theorem max_slots (W : Lat m) : ∃ k, slots W k ∧ ∀ j, slots W j→j≤k := by
  have p : slots W 0 := ⟨⟨1,1,mul_one _,mul_one _⟩,[],by simp⟩
  obtain ⟨k,s,u⟩ := largest _ p m
  exact ⟨k,s,fun j sj=>u j (slots_bound sj) sj⟩

noncomputable def dim (W : Lat m) := Classical.choose (max_slots W)

theorem dim_slots (W : Lat m) : slots W (dim W) :=
  (Classical.choose_spec (max_slots W)).1

theorem dim_max {W : Lat m} {k : Nat} (h : slots W k) : k≤dim W :=
  (Classical.choose_spec (max_slots W)).2 k h

theorem dim_bound (W : Lat m) : dim W≤m := slots_bound (dim_slots W)

theorem dim_mono {W V : Lat m} (incl : ∀ x,W x→V x) : dim W≤dim V := by
  obtain ⟨F,l,nd,e,w⟩ := dim_slots W
  exact dim_max ⟨F,l,nd,e,fun i h=>incl _ (w i h)⟩

/-- Only coordinates with nonzero coefficient need lie in the subspace. -/
theorem axes_support {W : Lat m} (hw : Normalization.Space W)
    (F : U (End m)) (y : VecQ m)
    (incl : ∀ i, F.val y i≠0→W (F.back (End.basis i))) : W y := by
  obtain ⟨D,c,p,ec,e⟩ := frame_clear F y
  have aux (n : Nat) (h : n≤m) : W (linear (axes F.back) c n) := by
    induction n with
    | zero => exact hw.zero
    | succ k ih =>
      rw [linear]
      apply hw.add (ih (by omega))
      let i : Fin m := ⟨k,by omega⟩
      by_cases z : F.val y i=0
      · have hk : c k=0 := ec i z
        rw [hk,IntModule.zero_zsmul]; exact hw.zero
      · rw [axes,dif_pos (show k<m by omega)]
        exact hw.mul _ (incl i z)
  have w := aux m (Nat.le_refl _)
  rw [←e] at w
  have t := hw.mul (D:Rat)⁻¹ w
  have z : scale (D:Rat)⁻¹ ((D:Int) • y)=y := by
    funext i
    change (D:Rat)⁻¹ * (((D:Int):Rat)*y i)=y i
    rw [Rat.intCast_natCast,←mul_assoc,Rat.mul_comm (D:Rat)⁻¹,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr p)),one_mul]
  rwa [z] at t

theorem dim_strict_of_extra {W V : Lat m} (hw : Normalization.Space W)
    (incl : ∀ x,W x→V x) (ex : ∃ x,V x ∧ ¬W x) : dim W < dim V := by
  obtain ⟨F,l,nd,e,w⟩ := dim_slots W
  obtain ⟨y,vy,ny⟩ := ex
  have u : ∃ i, F.val y i≠0 ∧ i∉l := by
    apply Classical.byContradiction
    intro no
    apply ny
    apply axes_support hw F y
    intro i ne
    exact w i (Classical.byContradiction (fun b=>no ⟨i,ne,b⟩))
  obtain ⟨i,ne,ni⟩ := u
  obtain ⟨G,gi,g⟩ := exchange F i y ne
  apply dim_max (k:=dim W+1)
  refine ⟨G,i::l,List.nodup_cons.mpr ⟨ni,nd⟩,by rw [List.length_cons,e],?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · rw [gi]; exact vy
  · rw [g j (by rintro rfl; contradiction)]
    exact incl _ (w j hj)

theorem dim_strict {W V : Lat m} (hw : Normalization.Space W) (_hv : Normalization.Space V)
    (incl : ∀ x,W x→V x) (ex : ∃ x,V x ∧ ¬W x) : dim W < dim V := by
  exact dim_strict_of_extra hw incl ex

#print axioms dim_bound
#print axioms dim_strict
end SFTDimension.ClockTrace.Flex.Frame
