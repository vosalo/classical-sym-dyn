import SFTDimension.SignedLocal

/-!
Integer RS triangles. The executable edge cost uses just two residue
matrices, even when the exact signed factors and their products contain
negative entries. The proof of the triangle uses three simultaneous
lifts, with no path-independence assumption over a residue ring.
-/

namespace SFTDimension.Signed
open Periodic PeriodicAction Bipartite LocalCost

@[ext] structure ZMat (d e : Nat) where
  act : Vec d → Vec e
  add : ∀ x y i, act (fun j => x j + y j) i = act x i + act y i

variable {d e f n J : Nat}
instance : CoeFun (ZMat d e) (fun _ => Vec d → Vec e) := ⟨ZMat.act⟩

def integral (R : Mat d e) : ZMat d e := ⟨R.act,R.add⟩

namespace ZMat

def mul (R : ZMat d e) (S : ZMat e f) : ZMat d f where
  act x := S (R x)
  add x y i := by rw [show R (fun j => x j + y j) = _ from funext (R.add x y),S.add]

def entry (R : ZMat d e) (i : Fin d) (j : Fin e) := R (unitVec i) j

def ofRows (x : Fin d → Vec e) : ZMat d e where
  act v j := ((List.finRange d).map (fun i => v i * x i j)).sum
  add v w j := by
    induction List.finRange d with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; rw [Int.add_mul]; omega

@[simp] theorem entry_ofRows (x : Fin d → Vec e) (i j) :
    (ofRows x).entry i j = x i j := by
  have single (l : List (Fin d)) (hl : l.Nodup) :
      (l.map (fun k => unitVec i k * x k j)).sum = if i ∈ l then x i j else 0 := by
    induction l with
    | nil => simp
    | cons k l ih =>
      obtain ⟨hk,ht⟩ := List.nodup_cons.mp hl
      by_cases hi : i = k
      · subst k; rw [List.map_cons, List.sum_cons, ih ht]; simp [hk, unitVec]
      · rw [List.map_cons, List.sum_cons, ih ht]; simp [unitVec, hi]
  simpa [entry,ofRows] using single (List.finRange d)
    (by unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega)

@[simp] theorem zero (R : ZMat d e) : R (fun _ => 0) = fun _ => 0 := by
  funext i
  have h := R.add (fun _ => 0) (fun _ => 0) i
  simp only [Int.add_zero] at h
  omega

theorem neg (R : ZMat d e) (x : Vec d) (i : Fin e) : R (fun j => -x j) i = -R x i := by
  have h := R.add x (fun j => -x j) i
  simp only [Int.add_right_neg,zero] at h
  omega

theorem expand (R : ZMat d e) : ofRows R.entry = R := by
  apply ZMat.ext
  apply funext
  apply vec_ind
  · simp
  · intro i
    funext j
    exact entry_ofRows _ _ _
  · intro x y hx hy
    funext i
    rw [add,add,hx,hy]
  · intro x hx
    funext i
    rw [neg,neg,hx]

theorem formula (R : ZMat d e) (S : ZMat e f) (i j) :
    (R.mul S).entry i j = ((List.finRange e).map (fun k => R.entry i k * S.entry k j)).sum := by
  change S (R (unitVec i)) j = _
  conv => lhs; rw [← S.expand]
  rfl

end ZMat

@[simp] theorem integral_entry (R : Mat d e) (i j) :
    (integral R).entry i j = (mult R i j : Int) := (mult_cast _ _ _).symm

theorem integral_prod (R : Mat d e) (S : Mat e f) :
    (integral R).mul (integral S) = integral (R.thenM S) := rfl

def Cong (J : Nat) (R U : ZMat d e) : Prop :=
  ∀ i j, R.entry i j % (modulus J : Int) = U.entry i j % (modulus J : Int)

variable {R U : ZMat d e} {S V : ZMat e f}

theorem Cong.mul (h : Cong J R U) (g : Cong J S V) :
    Cong J (R.mul S) (U.mul V) := by
  intro i j
  rw [ZMat.formula,ZMat.formula]
  induction List.finRange e with
  | nil => rfl
  | cons k l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.add_emod,
      Int.add_emod (U.entry i k * V.entry k j),ih,Int.mul_emod,
      Int.mul_emod (U.entry i k) (V.entry k j),h,g]

def reduce (J : Nat) (R : ZMat d e) : Mat d e :=
  matrix fun i j => (R.entry i j % (modulus J : Int)).toNat

theorem reduce_spec (J : Nat) (R : ZMat d e) : Cong J R (integral (reduce J R)) := by
  intro i j
  have hi := Int.natCast_pos.mpr (modulus_pos J)
  rw [integral_entry,reduce,mult_matrix,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.emod_emod]

theorem Cong.lower (h : Cong J R U) (hJ : n ≤ J) : Cong n R U := by
  have hd : (modulus n : Int) ∣ (modulus J : Int) :=
    Int.ofNat_dvd.mpr (Nat.mul_dvd_mul (fact_dvd hJ) (fact_dvd (by omega)))
  intro i j
  rw [← Int.emod_emod_of_dvd _ hd,h,Int.emod_emod_of_dvd _ hd]

def cost (R : ZMat d e) (S : ZMat e d) (n : Nat) :=
  posCost (reduce n R) (reduce n S) n

theorem cost_bound (R : ZMat d e) (S : ZMat e d) (hn : 0 < n) : cost R S n < n :=
  Nat.mod_lt _ hn

theorem cost_congr {T W : ZMat e d} (h : Cong J R U) (g : Cong J T W) (hJ : n ≤ J) :
    cost R T n = cost U W n := by
  have a : reduce n R = reduce n U := by simp only [reduce,h.lower hJ _ _]
  have b : reduce n T = reduce n W := by simp only [reduce,g.lower hJ _ _]
  rw [cost,cost,a,b]

theorem cost_integral (P : Mat d e) (Q : Mat e d) (hn : 0 < n) :
    cost (integral P) (integral Q) n = posCost P Q n := by
  apply local_congr (J:=n) _ _ hn (Nat.le_refl n)
  · intro i j
    apply Int.natCast_inj.mp
    rw [Int.natCast_emod,Int.natCast_emod,← integral_entry,← integral_entry,
      ← reduce_spec n (integral P) i j]
  · intro i j
    apply Int.natCast_inj.mp
    rw [Int.natCast_emod,Int.natCast_emod,← integral_entry,← integral_entry,
      ← reduce_spec n (integral Q) i j]

theorem cost_lift {T : ZMat e d} {P : Mat d e} {Q : Mat e d}
    (h : Cong J R (integral P)) (g : Cong J T (integral Q))
    (hn : 0 < n) (hJ : n ≤ J) : cost R T n = posCost P Q n :=
  (cost_congr h g hJ).trans (cost_integral _ _ hn)

theorem triangle (R : ZMat d e) (T : ZMat e f) (W : ZMat f d) (hn : 0 < n) :
    cost (R.mul T) W n = (cost R (T.mul W) n + cost T (W.mul R) n) % n := by
  have a := reduce_spec n R
  have b := reduce_spec n T
  have c := reduce_spec n W
  have ab := a.mul b
  have bc := b.mul c
  have ca := c.mul a
  rw [integral_prod] at ab bc ca
  rw [cost_lift ab c hn (Nat.le_refl _),cost_lift a bc hn (Nat.le_refl _),
    cost_lift b ca hn (Nat.le_refl _)]
  exact TriangleSG.triangle (R:=reduce n R) (T:=reduce n T) (W:=reduce n W)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl n hn

theorem identity (A : ZMat d d) (hn : 0 < n) : cost (integral (Mat.id d)) A n = 0 := by
  let I := integral (Mat.id d)
  have he : cost I A n = (cost I A n + cost I A n) % n := triangle I I A hn
  have hx := cost_bound I A hn
  change cost I A n = 0
  by_cases small : cost I A n + cost I A n < n
  · rw [Nat.mod_eq_of_lt small] at he
    omega
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small),Nat.mod_eq_of_lt (by omega)] at he
  omega

end SFTDimension.Signed
