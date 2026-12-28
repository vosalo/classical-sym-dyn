import SFTDimension.ForkLayer

namespace SFTDimension.Shear.Wheel
variable {d e f n : Nat}

def next (i : Fin (n+1)) : Fin (n+1) := ⟨if i.val = n then 0 else i.val+1,by split <;> omega⟩
def prev (i : Fin (n+1)) : Fin (n+1) := ⟨if i.val = 0 then n else i.val-1,by split <;> omega⟩

@[simp] theorem prev_next (i : Fin (n+1)) : prev (next i) = i := by
  apply Fin.ext; simp only [prev,next]; split <;> split <;> omega

@[simp] theorem next_prev (i : Fin (n+1)) : next (prev i) = i := by
  apply Fin.ext; simp only [prev,next]; split <;> split <;> omega

def slot (i : Fin (n+1)) (j : Fin d) : Fin (d*(n+1)) :=
  ⟨(n+1)*j.val + i.val,by
    have := Nat.mul_le_mul_right (n+1) j.isLt
    rw [Nat.succ_mul,Nat.mul_comm j.val] at this
    omega⟩

def row (k : Fin (d*(n+1))) : Fin d :=
  ⟨k.val/(n+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr k.isLt⟩

def phase (k : Fin (d*(n+1))) : Fin (n+1) :=
  ⟨k.val%(n+1),Nat.mod_lt _ (by omega)⟩

@[simp] theorem phase_slot (i : Fin (n+1)) (j : Fin d) : phase (slot i j) = i := by
  apply Fin.ext; simp only [phase,slot,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]

@[simp] theorem row_slot (i : Fin (n+1)) (j : Fin d) : row (slot i j) = j := by
  apply Fin.ext; simp only [row,slot,Nat.mul_add_div (Nat.succ_pos n),Nat.div_eq_of_lt i.isLt,Nat.add_zero]

@[simp] theorem slot_idx (k : Fin (d*(n+1))) : slot (phase k) (row k) = k := by
  apply Fin.ext; simp only [slot,phase,row]; rw [Nat.add_comm,Nat.mod_add_div]

def read (x : Vec (d*(n+1))) (i : Fin (n+1)) : Vec d := fun j => x (slot i j)

theorem ext {x y : Vec (d*(n+1))} (h : ∀ i, read x i = read y i) : x = y := by
  funext k
  have a := congrFun (h (phase k)) (row k)
  simpa only [read,slot_idx] using a

def D (n : Nat) (R : Fin (n+1) → Mat d e) : Mat (d*(n+1)) (e*(n+1)) where
  act x k := R (phase k) (read x (phase k)) (row k)
  add _ _ _ := (R _).add _ _ _
  pos _ h _ := (R _).pos _ (fun j => h (slot _ j)) _

def C (n : Nat) (R : Fin (n+1) → Mat d e) : Mat (d*(n+1)) (e*(n+1)) where
  act x k := R (next (phase k)) (read x (next (phase k))) (row k)
  add _ _ _ := (R _).add _ _ _
  pos _ h _ := (R _).pos _ (fun j => h (slot _ j)) _

def diag (n : Nat) (R : Mat d e) := D n (fun _ => R)
def tower (n : Nat) (A : Mat d d) := C n (fun i => if i.val = 0 then A else Mat.id d)

@[simp] theorem read_D (R : Fin (n+1) → Mat d e) (x : Vec (d*(n+1))) (i : Fin (n+1)) :
    read (D n R x) i = R i (read x i) := by
  funext j; simp only [read,D,phase_slot,row_slot]

@[simp] theorem read_C (R : Fin (n+1) → Mat d e) (x : Vec (d*(n+1))) (i : Fin (n+1)) :
    read (C n R x) i = R (next i) (read x (next i)) := by
  funext j; simp only [read,C,phase_slot,row_slot]

theorem DD (n : Nat) (R : Fin (n+1) → Mat d e) (S : Fin (n+1) → Mat e f) :
    (D n R).thenM (D n S) = D n (fun i => (R i).thenM (S i)) := by
  apply Mat.ext; funext x; apply ext; intro i; simp [Mat.thenM]

theorem DC (n : Nat) (R : Fin (n+1) → Mat d e) (S : Fin (n+1) → Mat e f) :
    (D n R).thenM (C n S) = C n (fun i => (R i).thenM (S i)) := by
  apply Mat.ext; funext x; apply ext; intro i; simp [Mat.thenM]

theorem CD (n : Nat) (R : Fin (n+1) → Mat d e) (S : Fin (n+1) → Mat e f) :
    (C n R).thenM (D n S) = C n (fun i => (R i).thenM (S (prev i))) := by
  apply Mat.ext; funext x; apply ext; intro i; simp [Mat.thenM]

@[simp] theorem diag_id (n d : Nat) : diag n (Mat.id d) = Mat.id (d*(n+1)) := by
  apply Mat.ext; funext x; apply ext; intro i; simp [diag,Mat.id]

end SFTDimension.Shear.Wheel
