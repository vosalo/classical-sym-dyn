import SFTDimension.SignedBoxCompress

/-!
Input-independent size bounds for a graph of signed transports. The
endpoints are counted separately even if already present in the box.
-/
namespace SFTDimension.SignedBox
open LocalDecision Signed Signed.Effective OrbitCount

variable {d e : Nat}

def sizeCap (D H : Nat) := (D+1)*(2*H+1)^(D*D)+2

def lengthCap (d D H : Nat) :=
  let n := d*(d-1)+1
  sizeCap D H * n^n

private theorem vectors_length {α : Type} (l : List α) (n : Nat) :
    (vectors l n).length = l.length^n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    simp only [vectors,List.length_flatMap,List.length_map,ih,List.map_const',
      List.sum_replicate_nat,Nat.pow_succ,Nat.mul_comm]

theorem box_length (H r s : Nat) :
    (box H r s).length = (2*H+1)^(r*s) := by
  simp only [box,List.length_map,vectors_length,List.length_range,← Nat.pow_mul,Nat.mul_comm s r]

theorem size_bound (X : Mat d d) (Y : Mat e e) (D H : Nat) :
    (states X Y D H).length ≤ sizeCap D H := by
  have bound (l : List Nat) (p : ∀ i ∈ l, i ≤ D) :
      (l.flatMap fun i => (box H i i).map node).length ≤ l.length * (2*H+1)^(D*D) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have h := p a (List.mem_cons_self ..)
      have t := ih (fun i hi => p i (List.mem_cons_of_mem _ hi))
      rw [List.flatMap_cons,List.length_append,List.length_map,box_length,
        List.length_cons,Nat.succ_mul l.length,Nat.add_comm]
      exact Nat.add_le_add t (Nat.pow_le_pow_right (Nat.succ_pos (2*H)) (Nat.mul_le_mul h h))
  have g := bound (List.range (D+1)) (fun _ m => Nat.le_of_lt_succ (List.mem_range.mp m))
  rw [List.length_range] at g
  exact Nat.add_le_add_right g 2

theorem length_bound (X : Mat d d) (Y : Mat e e) (D H : Nat) :
    (states X Y D H).length * (counts X).length ^ (counts X).length ≤ lengthCap d D H := by
  simp only [lengthCap,counts,List.length_map,List.length_range]
  exact Nat.mul_le_mul_right _ (size_bound X Y D H)

theorem Chain.bounded_word {X : Mat d d} {Y : Mat e e} {D H : Nat}
    (x : Primitive X) (y : Primitive Y)
    {u : Transport (integral X) (integral Y)} (c : Chain X Y D H (integral Y) u) :
    let M := network X Y D H
    ∃ w, w ⊆ M.sys.letters ∧ w.length < lengthCap d D H ∧
      ∃ g : M.sys.eval w = M.goal, ∀ i, Data.Gap X i →
        ((M.finish w g).normalize x y).val.val i = (u.normalize x y).val.val i := by
  obtain ⟨w,hw,b,e,p⟩ := c.compress x y
  exact ⟨w,hw,Nat.lt_of_lt_of_le b (length_bound X Y D H),e,p⟩

end SFTDimension.SignedBox
