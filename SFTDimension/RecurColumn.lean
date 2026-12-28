import SFTDimension.WatchFinal

/-! A return at a single sufficiently large time suffices for each column. -/
namespace SFTDimension.Shear.Recur
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
variable {d e r f : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

private theorem pad_cycle {j : Fin f} (w : Reach G j j) (m : Nat) :
    ∃ l, 0 < mult (G.pow (l+m)) j j := by
  obtain ⟨p,hp,c⟩ := w.pow
  refine ⟨p*m-m,?_⟩
  rw [Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hp)]
  exact (show Cyclic.Reach G j j p from c).repeat m

theorem signed_column (w : ∀ j, Reach G j j) {a : Fin e → Bool} {b : Fin f → Bool}
    (cl : Closed b G) (u : Arrow H G) (h : Keeps b a u.S)
    {E : Mat e f} (n : Nat) (eq : u.R.mul (integral (G.pow n)) = integral E)
    (j : Fin f) (hj : b j = true) : ∃ i, a i = true ∧ 0 < mult E i j := by
  obtain ⟨l,c⟩ := pad_cycle (w j) (u.k+u.l+n)
  let V := (integral (G.pow l)).mul u.S
  have se : V.mul (integral E) = integral (G.pow (l+(u.k+u.l)+n)) := by
    have e : u.S.mul u.R = integral (G.pow (u.k+u.l)) := by
      rw [←ZMat.iter_integral]; exact ZMat.ext (funext u.se.sr)
    rw [←eq]
    change ((integral (G.pow l)).mul (u.S.mul u.R)).mul (integral (G.pow n)) = _
    rw [e]
    apply ZMat.ext; funext x
    exact ((G.pow_add _ _ x).trans (congrArg (G.pow n) (G.pow_add _ _ x))).symm
  have nz : 0 < (V.mul (integral E)).entry j j := by
    rw [se,integral_entry,Nat.add_assoc l]
    exact Int.natCast_pos.mpr c
  have va (i) (t : a i = false) : V.entry j i = 0 := by
    unfold V; rw [ZMat.formula]
    induction List.finRange f with
    | nil => rfl
    | cons k xs ih =>
      rw [List.map_cons,List.sum_cons,ih,Int.add_zero]
      cases y : b k with
      | true => rw [keeps_iff.mp h k i y t,Int.mul_zero]
      | false => rw [keeps_iff.mp (keeps_nat.mpr (under_pow cl l)) j k hj y,Int.zero_mul]
  apply Classical.byContradiction
  intro no
  apply (Int.ne_of_gt nz)
  rw [ZMat.formula]
  induction List.finRange e with
  | nil => rfl
  | cons k xs ih =>
    rw [List.map_cons,List.sum_cons,ih,Int.add_zero]
    cases t : a k with
    | false => rw [va k t,Int.zero_mul]
    | true =>
      have z := Nat.eq_zero_of_not_pos (show ¬ 0 < mult E k j from fun y => no ⟨k,t,y⟩)
      rw [integral_entry,z]; simp

theorem restrict_exact (w : ∀ j, Reach (upper Q Y G) j j)
    {R : Mat (d+e) (r+f)} (u : Arrow (upper P X H) (upper Q Y G))
    (h : Preserves u) (n : Nat) (eq : advanced u.R Q Y G n = integral R)
    (z : Product (upper P X H) (upper Q Y G) R) :
    ∃ D T E, R = upper D T E ∧ Product P Q D ∧ Product H G E := by
  have t := (parts h.1 Q Y G n).1
  rw [eq] at t
  have fw : Carries (down d e) (down r f) R := by
    intro i j hi hr
    cases i using Fin.addCases with
    | left => simp at hi
    | right i =>
      cases j using Fin.addCases with
      | right => exact down_right _
      | left j =>
        have k := tri_iff.mp t i j
        rw [integral_entry] at k; omega
  have bw : Keeps (down r f) (down d e) u.S := by
    apply keeps_iff.mpr
    intro i j hi hj
    cases i using Fin.addCases with
    | left => simp at hi
    | right i =>
      cases j using Fin.addCases with
      | right => simp at hj
      | left j => exact tri_iff.mp h.2 i j
  obtain ⟨b,hb,cw,masks,V,k,se,cv⟩ := transport z (down d e) (down_closed P X H)
  have he : b = down r f := by
    funext j
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hj
      obtain ⟨l,y⟩ := pad_cycle (w j) k
      have e : (upper Q Y G).pow (l+k) = ((upper Q Y G).pow l).thenM (V.thenM R) := by
        apply Mat.ext; funext x
        rw [Mat.pow_add,←se.sr]; rfl
      rw [e] at y
      obtain ⟨i,a,b'⟩ := split_pos y
      obtain ⟨i',a',b''⟩ := split_pos b'
      exact fw _ _ (cv _ _ (under_pow hb l _ _ hj a) a') b''
    · intro hj
      obtain ⟨i,hi,c⟩ := signed_column w (down_closed Q Y G) u bw n eq j hj
      exact cw _ _ hi c
  subst b
  obtain ⟨D,T,E,rfl⟩ := FlagTriangle.decompose fw
  obtain ⟨a,c⟩ := BridgeUnpad.unpad masks
  exact ⟨D,T,E,rfl,a,c⟩
end SFTDimension.Shear.Recur
