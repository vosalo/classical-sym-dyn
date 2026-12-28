import SFTDimension.MarkedDiagonal

/-! Explicit factor transfers at time one, for arbitrary two-vertex
loop multiplicities. No supplied factorization hypothesis. -/
namespace SFTDimension.MarkerBoundary
open Bipartite

def pairVec (a b : Int) : Vec 2 := fun i => if i=0 then a else b

private theorem index2 (i : Fin 2) : i=0 ∨ i=1 := by omega

def mat (s p q r : Nat) : Mat 2 2 where
  act x := pairVec ((s:Int)*x 0+(q:Int)*x 1) ((p:Int)*x 0+(r:Int)*x 1)
  add x y i := by
    rcases index2 i with h|h <;> subst i <;> simp [pairVec,Int.mul_add] <;> omega
  pos x h i := by
    have hs := Int.mul_nonneg (Int.natCast_nonneg s) (h 0)
    have hq := Int.mul_nonneg (Int.natCast_nonneg q) (h 1)
    have hp := Int.mul_nonneg (Int.natCast_nonneg p) (h 0)
    have hr := Int.mul_nonneg (Int.natCast_nonneg r) (h 1)
    rcases index2 i with g|g <;> subst i <;> simp [pairVec] <;> omega

theorem mult_mat (s p q r : Nat) :
    mult (mat s p q r) 0 0 = s ∧ mult (mat s p q r) 0 1 = p ∧
    mult (mat s p q r) 1 0 = q ∧ mult (mat s p q r) 1 1 = r := by
  simp [mult,mat,pairVec,unitVec]

theorem diag_right (d : Nat) : ∀ a : Arrow (mat 1 0 0 d), a.src=a.dst := by
  apply diagonal_of_zero_off
  intro i j h
  rcases index2 i with u|u <;> subst i <;>
    rcases index2 j with v|v <;> subst j
  · contradiction
  · exact (mult_mat 1 0 0 d).2.1
  · exact (mult_mat 1 0 0 d).2.2.1
  · contradiction

theorem diag_left (d : Nat) : ∀ a : Arrow (mat d 0 0 1), a.src=a.dst := by
  apply diagonal_of_zero_off
  intro i j h
  rcases index2 i with u|u <;> subst i <;>
    rcases index2 j with v|v <;> subst j
  · contradiction
  · exact (mult_mat d 0 0 1).2.1
  · exact (mult_mat d 0 0 1).2.2.1
  · contradiction

theorem right_rs (s p q r d : Nat) :
    (mat 1 0 0 d).thenM (mat s p q r) = mat s p (d*q) (d*r) := by
  apply Mat.ext
  funext x i
  rcases index2 i with h|h <;> subst i <;>
    simp [Mat.thenM,mat,pairVec,Int.mul_assoc,Int.mul_comm]

theorem right_sr (s p q r d : Nat) :
    (mat s p q r).thenM (mat 1 0 0 d) = mat s (p*d) q (d*r) := by
  apply Mat.ext
  funext x i
  rcases index2 i with h|h <;> subst i <;>
    simp [Mat.thenM,mat,pairVec,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem left_rs (s p q r d : Nat) :
    (mat d 0 0 1).thenM (mat s p q r) = mat (d*s) (d*p) q r := by
  apply Mat.ext
  funext x i
  rcases index2 i with h|h <;> subst i <;>
    simp [Mat.thenM,mat,pairVec,Int.mul_assoc,Int.mul_comm]

theorem left_sr (s p q r d : Nat) :
    (mat s p q r).thenM (mat d 0 0 1) = mat (d*s) p (q*d) r := by
  apply Mat.ext
  funext x i
  rcases index2 i with h|h <;> subst i <;>
    simp [Mat.thenM,mat,pairVec,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

def MarkedEq (A B : Mat 2 2) : Prop := ∃ F : BlockIso A B, Preserves F

theorem MarkedEq.refl (A : Mat 2 2) : MarkedEq A A :=
  ⟨BlockIso.ident A,fun _ _ => Iff.rfl⟩

theorem MarkedEq.symm {A B : Mat 2 2} : MarkedEq A B → MarkedEq B A := by
  rintro ⟨F,h⟩
  exact ⟨F.flip,flip_preserves h⟩

theorem MarkedEq.trans {A B C : Mat 2 2} : MarkedEq A B → MarkedEq B C → MarkedEq A C := by
  rintro ⟨F,h⟩ ⟨G,g⟩
  exact ⟨F.thenIso G,comp_preserves h g⟩

theorem transfer_right (s p q r d : Nat) :
    MarkedEq (mat s p (d*q) (d*r)) (mat s (p*d) q (d*r)) :=
  ⟨elementary (right_rs s p q r d) (right_sr s p q r d),
    diagonal_preserves _ _ (diag_right d)⟩

theorem transfer_left (s p q r d : Nat) :
    MarkedEq (mat (d*s) p (d*q) r) (mat (d*s) (p*d) q r) := by
  rw [Nat.mul_comm d q,Nat.mul_comm p d]
  exact ⟨(elementary (left_rs s p q r d) (left_sr s p q r d)).flip,
    flip_preserves (diagonal_preserves _ _ (diag_left d))⟩


theorem transfer_of_dvd_right (s p q r d : Nat) (h : d ∣ r) :
    MarkedEq (mat s p (d*q) r) (mat s (p*d) q r) := by
  obtain ⟨k,rfl⟩ := h
  exact transfer_right s p q k d

theorem transfer_of_dvd_left (s p q r d : Nat) (h : d ∣ s) :
    MarkedEq (mat s p (d*q) r) (mat s (p*d) q r) := by
  obtain ⟨k,rfl⟩ := h
  exact transfer_left k p q r d

theorem transfer_of_dvd (s p q r d : Nat) (h : d ∣ s*r) :
    MarkedEq (mat s p (d*q) r) (mat s (p*d) q r) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp h
  rw [Nat.mul_assoc a b q,←Nat.mul_assoc p a b]
  exact (transfer_of_dvd_left s p (b*q) r a ha).trans
    (transfer_of_dvd_right s (p*a) q r b hb)

/-- Transfer any factor dividing a power of the two loop multiplicities.
Each induction step realizes actual marker-preserving elementary moves. -/
theorem transfer_of_pow (s p q r d n : Nat) (h : d ∣ (s*r)^n) :
    MarkedEq (mat s p (d*q) r) (mat s (p*d) q r) := by
  induction n generalizing p q d with
  | zero =>
    have hd : d=1 := Nat.dvd_one.mp (by simpa using h)
    subst d
    simpa using MarkedEq.refl (mat s p q r)
  | succ n ih =>
    rw [Nat.pow_succ'] at h
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp h
    rw [Nat.mul_assoc a b q,←Nat.mul_assoc p a b]
    exact (transfer_of_dvd s p (b*q) r a ha).trans (ih (p:=p*a) (q:=q) b hb)

theorem sufficient (s p q r p' q' : Nat) (hq : 0<q)
    (prod : p*q = p'*q')
    (h : ∃ n, q ∣ q'*(s*r)^n) (h' : ∃ n, q' ∣ q*(s*r)^n) :
    MarkedEq (mat s p q r) (mat s p' q' r) := by
  let g := q.gcd q'
  let u := q/g
  let v := q'/g
  have eg : 0<g := Nat.gcd_pos_of_pos_left _ hq
  have eu : u*g=q := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ev : v*g=q' := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have co : Nat.Coprime u v := Nat.gcd_div_gcd_div_gcd_of_pos_left hq
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := h'
  rw [←eu,←ev, Nat.mul_right_comm v g] at hn
  rw [←ev,←eu, Nat.mul_right_comm u g] at hm
  have hu : u ∣ (s*r)^n := co.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_right eg).mp hn)
  have hv : v ∣ (s*r)^m := co.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_right eg).mp hm)
  have ep : p*u=p'*v := by
    apply Nat.eq_of_mul_eq_mul_right eg
    rw [Nat.mul_assoc, Nat.mul_assoc,eu,ev,prod]
  rw [←eu,←ev]
  exact (transfer_of_pow s p g r u n hu).trans
    (ep ▸ (transfer_of_pow s p' g r v m hv).symm)

end SFTDimension.MarkerBoundary
