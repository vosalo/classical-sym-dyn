import SFTDimension.TransportRangeAlgebra

/-!
A subgroup of a finite product of integer lattices admits simultaneous
integral coordinates. Flattening the product uses only the positive
dimension guaranteed by an index into that product, so the proof also
covers empty tuples and lattices of rank zero.
-/
namespace SFTDimension.Signed
variable {d t : Nat}

private def tupleIndex (i : Fin t) (j : Fin d) : Fin (t*d) :=
  ⟨j.val + d*i.val, by
    have le := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul,Nat.mul_comm i.val d] at le
    omega⟩

private def tupleRow (k : Fin (t*d)) : Fin t :=
  ⟨k.val/d, (Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Fin.pos k))).mpr k.isLt⟩

private def tupleCol (k : Fin (t*d)) : Fin d :=
  ⟨k.val%d, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Fin.pos k))⟩

private theorem index_tuple (k : Fin (t*d)) :
    tupleIndex (tupleRow k) (tupleCol k) = k :=
  Fin.ext (Nat.mod_add_div k.val d)

private theorem row_index (i : Fin t) (j : Fin d) : tupleRow (tupleIndex i j) = i := by
  apply Fin.ext
  change (j.val + d*i.val)/d = i.val
  rw [Nat.add_mul_div_left _ _ (Fin.pos j),Nat.div_eq_of_lt j.isLt,Nat.zero_add]

private theorem col_index (i : Fin t) (j : Fin d) : tupleCol (tupleIndex i j) = j := by
  apply Fin.ext
  change (j.val + d*i.val)%d = j.val
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

theorem tuple_basis (H : (Fin t → Vec d) → Prop) (zero : H (fun _ _ => 0))
    (add : ∀ {x y}, H x → H y → H (fun i j => x i j + y i j))
    (neg : ∀ {x}, H x → H (fun i j => -x i j)) :
    ∃ (m : Nat) (P : Fin t → ZMat m d),
      (∀ x y, (∀ i, P i x = P i y) → x = y) ∧
      (∀ x, H x ↔ ∃ z, ∀ i, P i z = x i) := by
  let G : Subgroup (t*d) := {
    has := fun z => H (fun i j => z (tupleIndex i j))
    zero := zero
    add := fun a b => add a b
    neg := fun a => neg a }
  obtain ⟨m,M,inj,sp⟩ := G.basis
  let P (i : Fin t) : ZMat m d :=
    ⟨fun z j => M z (tupleIndex i j),fun x y j => M.add x y (tupleIndex i j)⟩
  refine ⟨m,P,?_,?_⟩
  · intro x y he
    apply inj
    funext k
    rw [← index_tuple k]
    exact congrFun (he _) _
  · intro x
    constructor
    · intro hx
      let v : Vec (t*d) := fun k => x (tupleRow k) (tupleCol k)
      have hv : (fun i j => v (tupleIndex i j)) = x := by
        funext i j
        simp only [v,row_index,col_index]
      have gv : G.has v := by
        change H (fun i j => v (tupleIndex i j))
        rwa [hv]
      obtain ⟨z,hz⟩ := (sp v).mp gv
      refine ⟨z,fun i => ?_⟩
      funext j
      exact (congrFun hz (tupleIndex i j)).trans (congrFun (congrFun hv i) j)
    · rintro ⟨z,hz⟩
      rw [← funext hz]
      exact (sp _).mpr ⟨z,rfl⟩

end SFTDimension.Signed
