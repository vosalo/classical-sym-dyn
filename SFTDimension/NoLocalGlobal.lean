import SFTDimension.NegativeTests
import SFTDimension.NegativeTests
import SFTDimension.UnitDecision
import SFTDimension.ArithMixMod
import SFTDimension.TwoVertex

/-! Strictly positive presentations that become elementarily equivalent modulo
every modulus and after two coprime scalar stabilizations. Their integral
ordered dimension groups with time are nevertheless nonisomorphic. -/
namespace SFTDimension.NoLocalGlobal
open TraceZero ArithMixMod
open Baker (square)
open Bipartite

def L (q : Nat) := square 1 1 (72*q+8) (72*q+9)
def H (q : Nat) := square 2 3 (48*q+5) (72*q+8)

theorem primL (q : Nat) : Primitive (L q) := by
  refine ⟨by decide,1,by decide,fun i j => ?_⟩
  rcases two_cases i with rfl|rfl <;> rcases two_cases j with rfl|rfl <;>
    simp [Mat.pow_succ,L,square,unitVec] <;> omega
theorem primH (q : Nat) : Primitive (H q) := by
  refine ⟨by decide,1,by decide,fun i j => ?_⟩
  rcases two_cases i with rfl|rfl <;> rcases two_cases j with rfl|rfl <;>
    simp [Mat.pow_succ,H,square,unitVec] <;> omega

theorem unitL (q : Nat) : ArithMix.UnitDet (L q) := by
  left
  simp [det,entry,L,square,unitVec]
  <;> omega

private theorem residue (z : Int) :
    ∃ t : Int, z*z = 8*t ∨ z*z = 8*t+1 ∨ z*z = 8*t+4 := by
  let k := z / 4
  have eq : z = 4*k ∨ z = 4*k+1 ∨ z = 4*k+2 ∨ z = 4*k+3 := by unfold k; omega
  rcases eq with e|e|e|e
  · exact ⟨2*k*k, .inl (by rw [e]; grind)⟩
  · exact ⟨2*k*k+k, .inr (.inl (by rw [e]; grind))⟩
  · exact ⟨2*k*k+2*k, .inr (.inr (by rw [e]; grind))⟩
  · exact ⟨2*k*k+3*k+1, .inr (.inl (by rw [e]; grind))⟩

theorem obstruction (q : Nat) (R : Two) (h : (L q).thenM R = R.thenM (H q)) :
    ¬ ArithMix.UnitDet R := by
  have a := congrArg (fun M => entry M 0 0) h
  have b := congrArg (fun M => entry M 0 1) h
  simp only [entry_mul] at a b
  simp [L,H,square,entry,unitVec] at a b
  let x := entry R 0 0
  let y := entry R 0 1
  let z := 3*x + (36*(q:Int)+3)*y
  have eq : 3 * det R = z*z - 8*((9*(q:Int)+1)*(18*(q:Int)+3)*y*y) := by
    unfold z x y det entry
    grind
  obtain ⟨t,ht⟩ := residue z
  unfold ArithMix.UnitDet
  omega

theorem no_se {q k : Nat} {R S : Two} (h : SE (L q) (H q) R S k) : False :=
  obstruction q R (Mat.ext (funext h.forward)) (ArithMix.unit_of_se (unitL q) h)

theorem no_iso (q : Nat) : ¬ Nonempty (Iso (L q) (H q)) := by
  rintro ⟨U⟩
  obtain ⟨_,_,_,_,_,_,h⟩ := U.shift_equivalence
  exact no_se h

theorem no_conjugacy (q : Nat) : ¬ Topology.Conjugate (L q) (H q) := by
  intro c
  obtain ⟨_,_,_,h⟩ := ArithMix.se_of_conjugate c
  exact no_se h

def scalar (r : Nat) (M : Two) :=
  square (r * mult M 0 0) (r * mult M 0 1) (r * mult M 1 0) (r * mult M 1 1)

theorem scalar_entry (r : Nat) (M : Two) (i j) :
    entry (scalar r M) i j = (r:Int) * entry M i j := by
  rcases two_cases i with rfl|rfl <;> rcases two_cases j with rfl|rfl <;>
    simp [entry,scalar,square,unitVec,mult_cast]

def D (q y : Nat) := (24*q+4)*y*y + (72*q+12)*y + 3
def P (q y : Nat) := square (y+1) y ((48*q+6)*y+1) ((72*q+10)*y+3)
def Q (q y : Nat) := square (2*y+3) (y+3)
    ((24*q+2)*y+7+72*q) ((24*q+3)*y+8+72*q)

theorem pq (q y : Nat) : (P q y).thenM (Q q y) = scalar (D q y) (L q) := by
  apply PrefixTwo.ext
  intro i j
  rw [scalar_entry,entry_mul]
  rcases two_cases i with rfl|rfl <;> rcases two_cases j with rfl|rfl <;>
    simp [P,Q,L,entry,square,unitVec,D] <;> grind

theorem qp (q y : Nat) : (Q q y).thenM (P q y) = scalar (D q y) (H q) := by
  apply PrefixTwo.ext
  intro i j
  rw [scalar_entry,entry_mul]
  rcases two_cases i with rfl|rfl <;> rcases two_cases j with rfl|rfl <;>
    simp [P,Q,H,entry,square,unitVec,D] <;> grind

theorem stabilized (q y : Nat) :
    Steps (scalar (D q y) (L q)) (scalar (D q y) (H q)) 1 :=
  .step _ _ (pq q y) (qp q y)


private theorem avoid_three (q y : Nat) (h : y % 3 ≠ 0) : D q y % 3 = 1 := by
  have hh : y % 3 = 1 ∨ y % 3 = 2 := by omega
  unfold D
  rcases hh with v|v <;> simp [Nat.add_mod,Nat.mul_mod,v]

private theorem scalar_unit (m : Nat) (h : 0 < m) (q : Nat) :
    ∃ y s w : Nat, y % 3 ≠ 0 ∧ s % 3 = 1 ∧ s * D q y = 1 + w * m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases g : m % 3 = 0
    · let n := m / 3
      obtain ⟨y,s,w,a,b,c⟩ := ih n (by unfold n; omega) (by unfold n; omega)
      have hd := avoid_three q y a
      let x := s * D q y
      have hx : x % 3 = 1 := by unfold x; rw [Nat.mul_mod,b,hd]
      let z := (x*x+x+1)/3
      have hz : x*x+x+1 = 3*z := by
        have hsq : x*x % 3 = 1 := by rw [Nat.mul_mod,hx]
        unfold z
        omega
      refine ⟨y,x*x*s,w*z,a,?_,?_⟩
      · simp [Nat.mul_mod,b,hx]
      · have hm : m = 3*n := by unfold n; omega
        have hc : x = 1 + w*n := c
        calc
          _ = x*x*x := by rw [Nat.mul_assoc]
          _ = 1 + w*n*(x*x+x+1) := by rw [hc]; grind
          _ = 1 + w*z*m := by rw [hz,hm]; grind
    · obtain ⟨s,t,b,c⟩ : ∃ s t : Nat, s % 3 = 1 ∧ s*3 = 1+t*m := by
        have e : m % 3 = 1 ∨ m % 3 = 2 := by omega
        have aux (r : Nat) : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
        rcases e with e|e
        · let r := (1+2*m)/3
          rcases aux r with f|f|f
          · exact ⟨r+m,5,by omega,by omega⟩
          · exact ⟨r,2,f,by unfold r; omega⟩
          · exact ⟨r+2*m,8,by omega,by omega⟩
        · let r := (1+m)/3
          rcases aux r with f|f|f
          · exact ⟨r+2*m,7,by omega,by omega⟩
          · exact ⟨r,1,f,by unfold r; omega⟩
          · exact ⟨r+m,4,by omega,by omega⟩
      refine ⟨m,s,t+s*((24*q+4)*m+(72*q+12)),g,b,?_⟩
      unfold D
      grind


private theorem scalar_residue {s m D w : Nat} (h : s*D = 1 + w*m)
    (A B C : Two) (eq : A.thenM B = scalar D C) :
    EqM m (A.thenM (scalar s B)) C ∧ EqM m ((scalar s A).thenM B) C := by
  have res (i j) : (s*D*mult C i j) % m = mult C i j % m := by
    rw [h, Nat.add_mul,Nat.one_mul,Nat.mul_right_comm w m _,Nat.add_mul_mod_self_right]
  have ok (T : Two) (t : ∀ i j, entry T i j = (s:Int) * entry (A.thenM B) i j) :
      EqM m T C := by
    intro i j
    have mul : mult T i j = s*D*mult C i j := by
      apply Int.ofNat_inj.mp
      rw [mult_cast, Int.natCast_mul, Int.natCast_mul,mult_cast]
      change entry T i j = _ * entry C i j
      rw [t,eq,scalar_entry,Int.mul_assoc]
    rw [mul,res]
  constructor <;> apply ok <;> intro i j <;> simp only [entry_mul,scalar_entry] <;> grind


/-- A one-step equivalence in the residue ring for every positive modulus. -/
theorem local_step (q m : Nat) (hm : 0 < m) :
    ∃ R S : Two, EqM m (R.thenM S) (L q) ∧ EqM m (S.thenM R) (H q) := by
  obtain ⟨y,s,w,_,_,hw⟩ := scalar_unit m hm q
  exact ⟨P q y,scalar s (Q q y),(scalar_residue hw _ _ _ (pq q y)).1,
    (scalar_residue hw _ _ _ (qp q y)).2⟩

theorem passes (q m : Nat) (hm : 0 < m) : test m (L q) (H q) = true := by
  obtain ⟨R,S,h,g⟩ := local_step q m hm
  exact (test_iff hm).mpr ⟨1,R,S,
    (h.symm.mul (EqM.refl m R)).trans ((EqM.refl m R).mul g),
    (g.symm.mul (EqM.refl m S)).trans ((EqM.refl m S).mul h),h,g⟩


private theorem trace_mod {d m : Nat} {A B : Mat d d} (h : EqM m A B) (n : Nat) :
    MissingPeriod.trace (A.pow n) % m = MissingPeriod.trace (B.pow n) % m := by
  have p : EqM m (A.pow n) (B.pow n) := by
    induction n with
    | zero => exact EqM.refl _ _
    | succ n ih => exact ih.mul h
  unfold MissingPeriod.trace
  induction List.finRange d with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.add_mod,
      Nat.add_mod (mult (B.pow n) i i),p i i,ih]

/-- Passing all one-step residue comparisons forces agreement of all
finite orbit counts, in arbitrary sizes. -/
theorem orbit_agreement {d e : Nat} {A : Mat d d} {B : Mat e e}
    (h : ∀ m : Nat, 0 < m →
      ∃ (R : Mat d e) (S : Mat e d), EqM m (R.thenM S) A ∧ EqM m (S.thenM R) B) :
    ∀ n, OrbitCount.count A n = OrbitCount.count B n := by
  apply NegativeTests.orbit_iff.mp
  intro n hn
  let m := MissingPeriod.trace (A.pow n) + MissingPeriod.trace (B.pow n) + 1
  obtain ⟨R,S,p,r⟩ := h m (by unfold m; omega)
  have c := Topology.of_strong (Strong.step R S rfl rfl)
  have t := (NegativeTests.fixed_iff.mp (NegativeTests.necessary c)) n hn
  have eq := trace_mod p n
  rw [t, trace_mod r n, Nat.mod_eq_of_lt (by unfold m; omega : MissingPeriod.trace (B.pow n) < m),
    Nat.mod_eq_of_lt (by unfold m; omega : MissingPeriod.trace (A.pow n) < m)] at eq
  exact eq.symm

theorem all_periods (q n : Nat) (hn : 0 < n) :
    0 < OrbitCount.count (L q) n ∧ OrbitCount.count (L q) n = OrbitCount.count (H q) n := by
  refine ⟨OrbitCount.positive_iff.mpr ?_,orbit_agreement (local_step q) _⟩
  by_cases h : 2 ≤ n
  · exact TwoVertex.two (primL q) n h
  have eq : n = 1 := by omega
  subst n
  let a : Arrow (L q) := ⟨0,0,⟨0,by simp [mult,L,square,unitVec]⟩⟩
  let x : Point (L q) := ⟨fun _ => a,fun _ => rfl⟩
  exact ⟨x,by decide,rfl,fun _ u v => by omega⟩

end SFTDimension.NoLocalGlobal

