import SFTDimension.WheelUp

/-! A single projection identity suffices even for signed maps and
singular systems. No relation on the remaining phases is assumed. -/
namespace SFTDimension.Shear.Wheel
open Bipartite BridgeTransport Signed Components MultiBridgeImage
variable {d e n p : Nat} {A : Mat d d} {B : Mat e e}
variable {L M : ZMat d e}

def pi0 (c : Layers A p) := project c.phase0 true

theorem project_power (c : Layers A p) (m : Nat) (x : Vec d) :
    pi0 c (A.pow (m*p) x) = A.pow (m*p) (pi0 c x) := by
  suffices z : (A.pow (m*p)).thenM (pi0 c) = (pi0 c).thenM (A.pow (m*p)) from
    congrArg (fun F => F.act x) z
  apply mult_ext; intro i j
  change (if c.phase0 j = true then A.pow (m*p) (unitVec i) j else (0:Int)).toNat =
    (A.pow (m*p) (project c.phase0 true (unitVec i)) j).toNat
  rw [project_unit]
  by_cases a : 0 < mult (A.pow (m*p)) i j
  · have b : c.phase0 j = c.phase0 i := by
      unfold Layers.phase0
      rw [c.advance _ _ _ a,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (c.bound _)]
    rw [b]; split <;> simp [Mat.zero]
  · have z : A.pow (m*p) (unitVec i) j = 0 := by
      rw [←mult_cast,Nat.eq_zero_of_not_pos a]; rfl
    split <;> split <;> simp [Mat.zero,z]

theorem pi0_idem (c : Layers A p) (x : Vec d) : pi0 c (pi0 c x) = pi0 c x := by
  funext j; simp only [pi0,project]; split <;> rfl

theorem power_apply (c : Layers A p) {m : Nat} (hm : 0 < m) (x : Vec d) :
    c.base.pow m x = pi0 c (A.pow (m*p) x) := by
  rw [c.base_pow hm]
  change pi0 c (A.pow (m*p) (pi0 c x)) = _
  rw [←project_power,pi0_idem]

theorem phase_unique (y : ∀ i, Reach B i i) (t u : Layers B p)
    (a : ∀ j, t.color j = 0 → u.color j = 0) (j : Fin e) : t.color j = u.color j := by
  obtain ⟨k,g⟩ := recurrent_row y (p-t.color j) j
  have b := t.advance _ _ _ g
  rw [Nat.add_sub_of_le (Nat.le_of_lt (t.bound j)),Nat.mod_self] at b
  have f := (a k b).symm.trans (u.advance _ _ _ g)
  have := congrArg (fun z => (z + t.color j)%p) f
  simp only [Nat.zero_add,Nat.mod_eq_of_lt (t.bound j),Nat.mod_add_mod,Nat.add_assoc,
    Nat.sub_add_cancel (Nat.le_of_lt (t.bound j)),Nat.add_mod_right,Nat.mod_eq_of_lt (u.bound j)] at this
  exact this

theorem signed_iff (c : Layers A p) (t : Layers B p) (y : ∀ i, Reach B i i)
    (h : ∀ x, L (A x) = B (L x)) (g : ∀ x, M (c.base x) = t.base (M x))
    (eq : ∀ x, M (pi0 c x) = pi0 t (L x)) :
    Attains A B L ↔ Attains c.base t.base M := by
  constructor
  · intro a
    obtain ⟨k,s⟩ := a.late
    let m := k+1
    have hm : 0 < m := Nat.succ_pos _
    obtain ⟨D,r,v⟩ := s (m*p) (Nat.le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_right _ c.pos))
    have vd (x) : B.pow (m*p) (L x) = D x := congrArg (fun z => ZMat.act z x) v
    have key (x) : t.base.pow m (M (pi0 c x)) = pi0 t (D x) := by
      rw [power_apply t hm,eq,←project_power,pi0_idem,vd]
    obtain ⟨S,l,z⟩ := BridgeProducts.shift_equivalence r
    obtain ⟨u,f,_⟩ := color_lag c y z
    have incl (j) (hj : t.color j = 0) : u.color j = 0 := by
      obtain ⟨i,w⟩ := se_column z y j
      rw [f _ _ w]
      by_cases hi : c.color i = 0
      · exact hi
      have q := key (unitVec i)
      have e : pi0 c (unitVec i) = fun _ => 0 := by
        simp [pi0,project_unit,Layers.phase0,hi]
      rw [e,M.zero,Mat.zero] at q
      have b := congrFun q j
      simp only [pi0,project,Layers.phase0,hj,decide_true,if_true] at b
      exact False.elim (by unfold mult at w; omega)
    have fw (i j) (w : 0 < mult D i j) := (phase_unique y t u incl j).trans (f _ _ w)
    refine ⟨g,m,_,slice_product c t y fw r,?_⟩
    intro x
    change t.base.pow m (M x) = pi0 t (D (pi0 c x))
    rw [←key,pi0_idem,←commute g,←commute g,power_apply c hm,power_apply c hm,←project_power c m x,pi0_idem]
  · cases p with
    | zero => exact (Nat.not_lt_zero _ c.pos).elim
    | succ n =>
      apply signed_up c t h _
      intro x; rw [J0,J0]; exact eq x

#print axioms signed_iff
end SFTDimension.Shear.Wheel
