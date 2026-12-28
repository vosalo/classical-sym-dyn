import SFTDimension.ForkDefs

namespace SFTDimension.Shear
open Bipartite Bridge BridgeTransport BridgeGrowth BridgeSum Signed
variable {d e : Nat} {b : Fin e → Bool} {P : Mat d d} {G : Mat e e}
  {X Y : Mat d e} {T : ZMat d e}

def Limited (b : Fin e → Bool) (T : ZMat d e) := ∀ i j, b j = false → T.entry i j = 0

private theorem zero_sum {R : ZMat d e} {x : Vec d} {j : Fin e}
    (h : ∀ i, x i * R.entry i j = 0) : R x j = 0 := by
  rw [←R.expand]
  change ((List.finRange d).map (fun i => x i * R.entry i j)).sum = 0
  induction List.finRange d with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,List.sum_cons,h,ih,Int.zero_add]

theorem Limited.apply (s : Limited b T) (x : Vec d) (j : Fin e) (u : b j = false) :
    T x j = 0 := zero_sum (fun i => by rw [s i j u,Int.mul_zero])

theorem Limited.left {f : Nat} (s : Limited b T) (D : ZMat f d) : Limited b (D.mul T) :=
  fun i j u => s.apply (D (unitVec i)) j u

theorem Limited.right (s : Limited b T) (cl : Closed b G) : Limited b (T.mul (integral G)) := by
  intro i j u
  change integral G (T (unitVec i)) j = 0
  apply zero_sum
  intro k
  cases h : b k with
  | false => rw [s.apply _ _ h,Int.zero_mul]
  | true =>
    have z : mult G k j = 0 := Nat.eq_zero_of_not_pos fun p => Bool.noConfusion (u.symm.trans (cl k j h p))
    change T (unitVec i) k * G (unitVec k) j = _
    rw [←mult_cast,z]; simp

theorem Limited.pow (s : Limited b T) (cl : Closed b G) (n : Nat) :
    Limited b (T.mul (integral (G.pow n))) := by
  induction n with
  | zero => exact s
  | succ n ih => exact ih.right cl

theorem Limited.opp (s : Limited b T) : Limited b (zneg T) := by
  intro i j h
  change -T.entry i j = 0
  rw [s i j h,Int.neg_zero]

theorem Limited.sum {R : ZMat d e} (s : Limited b T) (t : Limited b R) :
    Limited b (zadd T R) := by
  intro i j h
  change T.entry i j + R.entry i j = 0
  rw [s i j h,t i j h,Int.zero_add]

def active (b : Fin e → Bool) (i : Idx d e) := b i.2

theorem silent_outside (cl : Closed b G) {j : Idx d e} (hj : b j.2 = false) :
    Silent P G (active b) j := by
  intro i
  have s : Limited b (integral (masked (active b) i)) := by
    intro l k g
    unfold masked
    split
    next t =>
      change val (unit i) (l,k) = _
      rw [val_unit,if_neg]
      intro e
      subst i
      exact Bool.noConfusion (g.symm.trans t)
    next => rfl
  exact ⟨s.left (integral P) j.1 j.2 hj, s.right cl j.1 j.2 hj⟩

private theorem rel_arc {j : Idx 1 e} (a : RelFixed b G j.2) (t : b j.2 = true) :
    Arc (Mat.id 1) G (active b) j j j := by
  intro i
  by_cases h : b i.2 = true
  · have eq : unit i (unitVec j.1) = unitVec i.2 := by
      funext k
      change val (unit i) (j.1,k) = _
      have iff : (j.1,k) = i ↔ i.2 = k := ⟨fun z => z ▸ rfl, fun z => Prod.ext (Subsingleton.elim _ _) z.symm⟩
      simp [val_unit,iff,unitVec]
    simp only [masked,active,h,if_true,id_times,val_unit]
    constructor
    · simp [eq_comm]
    · change G ((unit i) (unitVec j.1)) j.2 = _
      rw [eq,←mult_cast,a _ h]
      have iff : i=j ↔ i.2=j.2 := ⟨fun z => z ▸ rfl, fun z => Prod.ext (Subsingleton.elim _ _) z⟩
      by_cases eq : i.2=j.2 <;> simp [iff,eq]
  · have n : i ≠ j := by intro e; subst i; contradiction
    rw [masked,if_neg (show ¬ active b i = true from h),id_times,zero_times,if_neg n]
    exact ⟨rfl,rfl⟩

theorem thin_moves (cl : Closed b G) :
    ∃ B : Nat, ∀ (X Y : Mat 1 e) (T : ZMat 1 e),
      (∀ i j, b j = true → B ≤ mult X i j ∨ (RelFixed b G j ∧ 0 < mult X i j)) →
      (∀ i j, b j = true → B ≤ mult Y i j ∨ (RelFixed b G j ∧ 0 < mult Y i j)) →
      Limited b T → Balanced (Mat.id 1) G X Y T → Moves (Mat.id 1) G X Y T := by
  obtain ⟨M,go⟩ := masked_moves (Mat.id 1) G
  refine ⟨M.toNat+1,?_⟩
  intro X Y T hx hy s h
  let E := fun i j : Idx 1 e => i=j ∧ b j.2 = true ∧ RelFixed b G j.2
  let w := fun _ j : Idx 1 e => val X j
  have pos (j : Idx 1 e) (hj : b j.2 = true) : 0 < val X j := by
    have := hx j.1 j.2 hj
    unfold val; rw [←mult_cast]; omega
  apply go X Y T (active b) (fun j => b j.2 = true ∧ ¬ RelFixed b G j.2) E w
    (fun i z => s i.1 i.2 z) h
  · intro j hj
    have a := (hx j.1 j.2 hj.1).resolve_right (fun k => hj.2 k.1)
    have c := (hy j.1 j.2 hj.1).resolve_right (fun k => hj.2 k.1)
    unfold val; rw [←mult_cast,←mult_cast]; omega
  · intro j hj
    cases t : b j.2 with
    | false => exact .inl (silent_outside cl t)
    | true =>
      have a : RelFixed b G j.2 := Classical.byContradiction (fun g => hj ⟨t,g⟩)
      exact .inr ⟨j,j,⟨rfl,t,a⟩,rfl,rel_arc a t⟩
  · rintro a c ⟨rfl,t,hc⟩
    exact ⟨_,rfl,rel_arc hc t⟩
  · refine ⟨0,?_⟩
    intro i k z
    cases z with
    | start => exact Nat.le_refl _
    | extend _ edge eq => exact False.elim (Int.ne_of_gt (pos _ edge.2.1) eq)

#print axioms thin_moves
end SFTDimension.Shear
