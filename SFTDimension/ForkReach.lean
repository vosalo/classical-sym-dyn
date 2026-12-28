import SFTDimension.ForkDefs
import SFTDimension.ForkProfile
namespace SFTDimension.Shear
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
variable {d e r f m : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

def Wait (A : Mat d d) := ∀ i, ∃ t, ∀ k ≥ t, 0 < mult (A.pow k) i i
def cone (X : Mat d e) (H : Mat e e) (j : Fin e) : Bool :=
  decide (∃ i v, 0 < mult X i v ∧ (v = j ∨ Reach H v j))

theorem cone_hit : Hits (cone X H) X H := by
  intro j hj
  obtain ⟨i,v,u,h⟩ := of_decide_eq_true hj
  rcases h with rfl|a
  · exact ⟨0,i,u⟩
  obtain ⟨n,_,b⟩ := a.pow
  exact ⟨n,i,then_pos u b⟩

theorem cone_has {i j} (h : 0 < mult X i j) : cone X H j = true :=
  decide_eq_true ⟨i,j,h,Or.inl rfl⟩

theorem cone_cl : Closed (cone X H) H := by
  intro i j hi e
  obtain ⟨u,v,h,z⟩ := of_decide_eq_true hi
  have a : Reach H i j := .edge e
  exact decide_eq_true ⟨u,v,h,.inr (z.elim (fun t => t.symm ▸ a) (fun b => b.trans a))⟩

def fan (X : Mat d e) (H : Mat e e) : Fin (d+e) → Bool :=
  Fin.addCases (motive:=fun _ => Bool) (fun _ => true) (cone X H)

@[simp] theorem fan_l (i : Fin d) : fan X H (i.castAdd e) = true := by simp [fan]
@[simp] theorem fan_r (j : Fin e) : fan X H (j.natAdd d) = cone X H j := by simp [fan]

theorem fan_cl : Closed (fan X H) (upper P X H) := by
  intro i j hi h
  cases j using Fin.addCases with
  | left => exact fan_l _
  | right j =>
    rw [fan_r]
    cases i using Fin.addCases with
    | left i => rw [upper_lr] at h; exact cone_has h
    | right i => rw [upper_rr] at h; rw [fan_r] at hi; exact cone_cl i j hi h

theorem fan_min {b : Fin (d+e) → Bool} (cl : Closed b (upper P X H))
    (l : ∀ i : Fin d, b (i.castAdd e) = true) : ∀ i, fan X H i = true → b i = true := by
  intro i h
  cases i using Fin.addCases with
  | left i => exact l i
  | right j =>
    rw [fan_r] at h
    obtain ⟨i,v,u,w⟩ := of_decide_eq_true h
    have a := cl _ (v.natAdd d) (l i) (by rwa [upper_lr])
    rcases w with rfl|t
    · exact a
    obtain ⟨n,s,c⟩ := t.pow
    exact reach_closed cl (positive_power_reach s (by rw [power_upper,upper_rr]; exact c)) a

variable {R : Mat (d+e) (r+f)} {S : Mat (r+f) (d+e)}

theorem fan_carries (p : Primitive P) (a : SE (upper P X H) (upper Q Y G) R S m)
    (c : Carries (down r f) (down d e) S) : Carries (fan X H) (fan Y G) R := by
  have b := closed_push (fan_cl (P:=Q) (X:=Y) (H:=G)) a.backward
  have l (i : Fin d) : BridgeTransport.push (fan Y G) S (i.castAdd e) = true := by
    obtain ⟨u,t⟩ := BridgeProducts.column p (Product.power P m) i
    have eq : R.thenM S = (upper P X H).pow m := Mat.ext (funext a.rs)
    obtain ⟨v,z,k⟩ := split_pos (show 0 < mult (R.thenM S) (u.castAdd e) (i.castAdd e)
      by rwa [eq,power_upper,upper_ll])
    by_cases h : fan Y G v = true
    · exact carries_push _ _ _ _ h k
    have dwn : down r f v = true := by
      cases v using Fin.addCases <;> simp_all only [fan_l,down_right,not_true_eq_false]
    have bad := c _ _ dwn k
    rw [down_left] at bad
    contradiction
  exact fun i j h z => carries_se fan_cl a.flip _ _ (fan_min b l i h) z

def proj (b : Fin d → Bool) := integral (project b true)
def Keeps (a : Fin d → Bool) (b : Fin e → Bool) (L : ZMat d e) :=
  ((proj a).mul L).mul (proj b) = (proj a).mul L

theorem keeps_iff {a : Fin d → Bool} {b : Fin e → Bool} {L : ZMat d e} :
    Keeps a b L ↔ ∀ i j, a i = true → b j = false → L.entry i j = 0 := by
  have entry (i j) : ((proj a).mul L).entry i j = if a i then L.entry i j else 0 := by
    change L (project a true (unitVec i)) j = _
    rw [project_unit]; split <;> simp [ZMat.entry]
  constructor
  · intro h i j ha hb
    have z := congrArg (fun M => M.entry i j) h
    change (if b j = true then ((proj a).mul L).entry i j else 0) = _ at z
    simpa [hb,entry,ha] using z.symm
  · intro h
    unfold Keeps
    apply ZMat.ext
    have eq : (((proj a).mul L).mul (proj b)).entry = ((proj a).mul L).entry := by
      funext i j
      change (if b j = true then ((proj a).mul L).entry i j else 0) = _
      rw [entry]
      cases ha : a i <;> cases hb : b j <;> simp_all
    exact congrArg ZMat.act ((ZMat.expand _).symm.trans ((congrArg ZMat.ofRows eq).trans (ZMat.expand _)))

theorem keeps_nat {a : Fin d → Bool} {b : Fin e → Bool} {D : Mat d e} :
    Keeps a b (integral D) ↔ Carries a b D := by
  rw [keeps_iff]
  simp only [integral_entry,Int.natCast_eq_zero]
  constructor
  · intro h i j u w
    cases t : b j with
    | true => rfl
    | false => have := h i j u t; omega
  · intro h i j u w
    exact Nat.eq_zero_of_not_pos fun v => Bool.false_ne_true (w.symm.trans (h i j u v))

theorem good_proj {a : Fin d → Bool} (h : Closed a P) : Good (integral P) (proj a) := by
  refine ⟨?_,keeps_nat.mpr h⟩
  apply ZMat.ext; funext x i
  by_cases u : a i = true <;> simp [ZMat.mul,proj,integral,project,u]

end SFTDimension.Shear
