import SFTDimension.ArithMixReduce
import SFTDimension.Cyclic
import SFTDimension.TransportCone

/-!
A uniform entry box for powers of primitive matrices. A shortest positive
walk of prescribed residue mod g never repeats a vertex and residue at
two positive times. Taking g to be a short return at the initial vertex
then supplies every length at least d². Heights use ordinary row sums.
-/
namespace SFTDimension.PowerBox
open Bipartite PeriodBound Signed Signed.Transport.Cone ArithMixReduce

variable {d D a n : Nat} {X : Mat d d} {u v : Fin d}

private theorem ofWalk (p : Walk X u v n) : Cyclic.Reach X u v n := by
  have pref (i : Nat) (hi : i ≤ n) : Cyclic.Reach X u (p.edge i).src i := by
    induction i with
    | zero => rw [p.start]; exact Cyclic.Reach.zero _ _
    | succ i ih =>
      rw [← p.next i hi]
      exact (ih (by omega)).add (m:=1) (Nat.zero_lt_of_lt (p.edge i).copy.isLt)
  simpa only [p.stop] using pref n (Nat.le_refl n)

private theorem shortest (P : Nat → Prop) (h : ∃ t, P t) :
    ∃ t, P t ∧ ∀ j, P j → t ≤ j := by
  obtain ⟨t,ht⟩ := h
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : ∃ j, j < t ∧ P j
    · obtain ⟨j,hj,hp⟩ := small
      exact ih j hj hp
    · exact ⟨t,ht,fun j hp => Nat.le_of_not_gt fun hj => small ⟨j,hj,hp⟩⟩

private theorem fit {α : Type} [DecidableEq α] (f : Nat → α) (l : List α)
    (n : Nat) (all : ∀ i, i < n → f i ∈ l)
    (diff : ∀ i j, i < j → j < n → f i ≠ f j) : n ≤ l.length := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    have hn := all n (by omega)
    have h := ih (l.erase (f n))
      (fun i hi => (List.mem_erase_of_ne (diff i n hi (by omega))).mpr (all i (by omega)))
      (fun i j hij hj => diff i j hij (by omega))
    rw [List.length_erase_of_mem hn] at h
    have := List.length_pos_of_mem hn
    omega

/-- A short positive walk from any u to v, in any requested length class. -/
theorem short_residue (x : Primitive X) (u v : Fin d) (r g : Nat) (hg : 0 < g) :
    ∃ t, 0 < t ∧ t ≤ d*g ∧ t%g = r%g ∧ Cyclic.Reach X u v t := by
  obtain ⟨k,large⟩ := mixing x
  have big : k < r+g*(k+1) := by
    have := Nat.mul_le_mul_right (k+1) hg
    omega
  obtain ⟨t,⟨ht,res,⟨p⟩⟩,minimal⟩ := shortest
    (fun t => 0 < t ∧ t%g = r%g ∧ Nonempty (Walk X u v t))
    ⟨r+g*(k+1),by omega,Nat.add_mul_mod_self_left _ _ _,large _ (by omega) u v⟩
  refine ⟨t,ht,?_,res,ofWalk p⟩
  let row := fun a : Fin d => (List.range g).map (fun b => (a,b))
  have size (l : List (Fin d)) : (l.flatMap row).length = l.length * g := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
      simp [row, Nat.add_comm]
  rw [← List.length_finRange (n:=d), ← size]
  apply fit (fun i => ((p.edge (i+1)).src, (i+1)%g))
  · intro i _
    exact List.mem_flatMap.mpr ⟨_,List.mem_finRange _,List.mem_map.mpr
      ⟨_,List.mem_range.mpr (Nat.mod_lt _ hg),rfl⟩⟩
  · intro i j ij jt eq
    have same : (p.edge (i+1)).src = (p.edge (j+1)).src := congrArg Prod.fst eq
    have modEq : (i+1)%g = (j+1)%g := congrArg Prod.snd eq
    have rem : (i+1+(t-(j+1)))%g = r%g := by
      rw [← Nat.mod_add_mod (i+1),modEq,Nat.mod_add_mod,Nat.add_sub_of_le jt,res]
    have := minimal _ ⟨by omega,rem,⟨p.cut (i+1) (j+1) (by omega) jt same⟩⟩
    omega

theorem reach (x : Primitive X) (hn : d^2 ≤ n) (u v : Fin d) :
    Cyclic.Reach X u v n := by
  obtain ⟨g,hg,bg,_,cycle⟩ := short_residue x u u 0 1 (by decide)
  rw [Nat.mul_one] at bg
  obtain ⟨m,_,bm,res,p⟩ := short_residue x u v n g hg
  have le : m ≤ n := Nat.le_trans bm (Nat.le_trans (Nat.mul_le_mul_left d bg)
    (by simpa only [Nat.pow_two] using hn))
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq res.symm)
  rw [← Nat.sub_add_cancel le, hk]
  exact (cycle.repeat k).add p

theorem height (hd : d ≤ D) (ha : cap X ≤ a) (n : Nat) (i j : Fin d) :
    mult (X.pow n) i j ≤ (D*a)^n := by
  induction n generalizing j with
  | zero =>
    simp [mult,unitVec]
    split <;> simp
  | succ n ih =>
    have hsum (l : List (Fin d)) :
        (l.map (fun k => mult (X.pow n) i k * mult X k j)).sum ≤
        l.length * ((D*a)^n*a) := by
      induction l with
      | nil => simp
      | cons k ks prev =>
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
        exact Nat.add_le_add prev (Nat.mul_le_mul (ih k) (Nat.le_trans (le_cap X k j) ha))
    have step : X.pow (n+1) = (X.pow n).thenM X := rfl
    rw [step,mul_sum]
    have est := hsum (List.finRange d)
    rw [List.length_finRange] at est
    calc
      _ ≤ d*((D*a)^n*a) := est
      _ ≤ D*((D*a)^n*a) := Nat.mul_le_mul_right _ hd
      _ = (D*a)^(n+1) := by rw [Nat.pow_succ]; ac_rfl

theorem bounds_of_le (x : Primitive X) (hd : d ≤ D) (ha : cap X ≤ a) (hn : d^2 ≤ n) :
    Strict ((integral X).iter n) ∧ ∀ i j, ((integral X).iter n).entry i j ≤ (↑((D*a)^n):Int) := by
  rw [ZMat.iter_integral]
  constructor
  · intro i j
    rw [integral_entry]
    have ht : 0 < mult (X.pow n) i j := reach x hn i j
    omega
  · intro i j
    rw [integral_entry]
    exact Int.ofNat_le.mpr (height hd ha n i j)

/-- This clock agrees with the period cutoff used by the uniform lag argument. -/
theorem bounds (x : Primitive X) (hd : d ≤ D) (ha : cap X ≤ a) :
    Strict ((integral X).iter (2*D^2)) ∧ ∀ i j,
      ((integral X).iter (2*D^2)).entry i j ≤ (↑((D*a)^(2*D^2)):Int) :=
  bounds_of_le x hd ha (by have := Nat.pow_le_pow_left hd 2; omega)

end SFTDimension.PowerBox
