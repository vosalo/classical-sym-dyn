import SFTDimension.ProtectedRectangle
import SFTDimension.RectPhysical

/-!
A concrete four-rectangle realization at a protected hub. The supplier
row is the actual row of the prepared polynomial presentation. The
right side is handled directly, not by imposing a left-row zero
condition on the transposed operator.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick)
attribute [local instance] Semiring.natCast Ring.intCast
open Rectangle
variable {d : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

theorem fresh_marks (i j : Fin d) :
    ∃ p q : Fin 4, p≠q ∧ H.marked p≠i ∧ H.marked p≠j ∧ H.marked q≠i ∧ H.marked q≠j := by
  classical
  have pick (i : Fin d) : ∃ a : Fin 4, ∀ b : Fin 4, b≠a → H.marked b≠i := by
    by_cases h : ∃ a : Fin 4, H.marked a=i
    · obtain ⟨a,e⟩ := h
      exact ⟨a,fun b ne eq=>ne (H.distinct (eq.trans e.symm))⟩
    · exact ⟨0,fun b _ e=>h ⟨b,e⟩⟩
  obtain ⟨a,ha⟩ := pick i
  obtain ⟨b,hb⟩ := pick j
  obtain ⟨p,q,pq,pa,pb,qa,qb⟩ := Stream.Physical.twoAway a b
  exact ⟨p,q,pq,ha p pa,hb p pb,ha q qa,hb q qb⟩

theorem marked_supplier_ne (p : Fin 4) : H.bridge.src≠H.marked p := by
  intro e; have h := H.marked_old p; rw [←e,H.new_s] at h; contradiction

theorem marked_distributor_ne (p : Fin 4) : H.bridge.dst≠H.marked p := by
  intro e; have h := H.marked_old p; rw [←e,H.new_r] at h; contradiction

/-- Only the common assigned supplier and distributor entries enter
this row equality; the retained hub departures do not enter it. -/
theorem equal_marked_row (p q : Fin 4)
    (s : V H.bridge.src (H.marked p) = V H.bridge.src (H.marked q))
    (r : V H.bridge.dst (H.marked p) = V H.bridge.dst (H.marked q)) :
    H.physical H.bridge.src (H.marked p) = H.physical H.bridge.src (H.marked q) := by
  have cov := supplier_covector L V H.bridge H.new_s H.new_r
  unfold physical
  rw [show (H.KL ⊙ (I -ₘ L.coarse V)) = leftChart L.C (bridgeMatrix H.bridge) ⊙ (I -ₘ L.coarse V) from rfl]
  have entry (p : Fin 4) :
      ((leftChart L.C (bridgeMatrix H.bridge) ⊙ (I -ₘ L.coarse V)) ⊙ H.TR)
        H.bridge.src (H.marked p) =
      fun n => -V H.bridge.src (H.marked p) n -
        mul (fun n => if n=H.bridge.extra+1 then 1 else 0)
          (V H.bridge.dst (H.marked p)) n := by
    have e : ((leftChart L.C (bridgeMatrix H.bridge) ⊙ (I -ₘ L.coarse V)) ⊙ H.TR)
        H.bridge.src (H.marked p) = ((I +ₘ bridgeMatrix H.bridge) ⊙ H.TR) H.bridge.src (H.marked p) := by
      funext n; unfold compose; apply congrArg (IntegralRounding.sum d); funext k; rw [show (fun n => IntegralRounding.sum d (fun k_1 => mul (leftChart L.C (bridgeMatrix H.bridge) H.bridge.src k_1) ((I -ₘ L.coarse V) k_1 k) n)) = (I +ₘ bridgeMatrix H.bridge) H.bridge.src k from congrFun cov k]
    rw [e,mul_add_left,left_id]
    funext n; simp only [add]
    rw [row_sparse_product]
    dsimp only
    have eq (k : Fin d) (hk : L.old k = false) (ne : k≠H.marked p) :
        H.TR k (H.marked p) = fun n => -V k (H.marked p) n := by
      unfold TR rightChart
      rw [col_fixed (col_add_fixed (H.mark_C_col p))]
      funext n; simp [sub,add,neg,CopyLayout.D,hk,I,identity,ne]
    rw [eq _ H.new_s (H.marked_supplier_ne p),eq _ H.new_r (H.marked_distributor_ne p),
      SeriesInverse.comm (fun n => if n=H.bridge.extra+1 then 1 else 0),SeriesDeterminant.left_neg,
      SeriesInverse.comm (V H.bridge.dst (H.marked p))]
    dsimp only; omega
  rw [entry p,entry q,s,r]

/-- Every active left root has a protected four-rectangle factorization
in the fixed prepared rank. This is an exact endpoint assertion. -/
theorem left_root (i j : Fin d) (hi : T.Active i) (_hj : T.Active j) (ne : i≠j)
    (x y : Nat → Int) :
    ∃ X Y : M Int d, Rectangular X ∧ Rectangular Y ∧
      (∀ a, X H.bridge.src a=fun _=>0) ∧ (∀ a, Y H.bridge.src a=fun _=>0) ∧
      (I +ₘ X) ⊙ (I +ₘ Y) ⊙ (I -ₘ X) ⊙ (I -ₘ Y) =
        I +ₘ H.Pleft ⊙ sparse i j (mul x y) ⊙ H.PleftInv ∧
      ∃ p q : Fin 4, p≠q ∧ X=firstRect H.Pleft i (H.marked p) x ∧
        Y=secondRect H.PleftInv (H.marked p) (H.marked q) j y := by
  obtain ⟨p,q,pq,pi,pj,qi,qj⟩ := H.fresh_marks i j
  let a := H.marked p
  let b := H.marked q
  have pa : H.Pleft a i = fun _=>0 := by
    rw [H.left_marked_row p]
    funext n; simp [I,identity,pi]
  have pb : H.Pleft b i = fun _=>0 := by
    rw [H.left_marked_row q]
    funext n; simp [I,identity,qi]
  have qa : H.PleftInv j a = fun _=>0 := by
    rw [H.leftInv_marked_col p]
    funext n; simp [I,identity,Ne.symm pj]
  have qb : H.PleftInv j b = fun _=>0 := by
    rw [H.leftInv_marked_col q]
    funext n; simp [I,identity,Ne.symm qj]
  have t := four_exact H.Pleft H.PleftInv i j a b ne (fun e => pq (H.distinct e))
    x y H.inverse.2.1 pa pb qa qb
  exact ⟨firstRect H.Pleft i a x,secondRect H.PleftInv a b j y,t.1,t.2.1,
    first_left_protect _ _ _ _ _ (H.left_protection i hi),
    second_left_protect _ _ _ _ _ _ (H.marked_supplier_ne p) (H.marked_supplier_ne q) qa qb,t.2.2,⟨p,q,pq,rfl,rfl⟩⟩

/-- The right analogue fixes the entire supplier row on every factor.
Equality of the two assigned rows on all four marked targets is enough. -/
theorem right_root (i j : Fin d) (hi : T.Active i) (hj : T.Active j) (ne : i≠j)
    (x y : Nat → Int)
    (s : ∀ p q : Fin 4, V H.bridge.src (H.marked p) = V H.bridge.src (H.marked q))
    (r : ∀ p q : Fin 4, V H.bridge.dst (H.marked p) = V H.bridge.dst (H.marked q)) :
    ∃ X Y : M Int d, Rectangular X ∧ Rectangular Y ∧
      (∀ a, (H.physical ⊙ X) H.bridge.src a=fun _=>0) ∧
      (∀ a, (H.physical ⊙ Y) H.bridge.src a=fun _=>0) ∧
      (I +ₘ X) ⊙ (I +ₘ Y) ⊙ (I -ₘ X) ⊙ (I -ₘ Y) =
        I +ₘ H.Pright ⊙ sparse i j (mul x y) ⊙ H.PrightInv ∧
      ∃ p q : Fin 4, p≠q ∧ X=firstRect H.Pright i (H.marked p) x ∧
        Y=secondRect H.PrightInv (H.marked p) (H.marked q) j y := by
  obtain ⟨p,q,pq,pi,pj,qi,qj⟩ := H.fresh_marks i j
  let a := H.marked p
  let b := H.marked q
  have pa : H.Pright a i = fun _=>0 := by
    rw [H.right_marked_row p]
    funext n; simp [I,identity,pi]
  have pb : H.Pright b i = fun _=>0 := by
    rw [H.right_marked_row q]
    funext n; simp [I,identity,qi]
  have qa : H.PrightInv j a = fun _=>0 := by
    rw [H.rightInv_marked_entry j hj p]
    funext n; simp [I,identity,Ne.symm pj]
  have qb : H.PrightInv j b = fun _=>0 := by
    rw [H.rightInv_marked_entry j hj q]
    funext n; simp [I,identity,Ne.symm qj]
  have t := four_exact H.Pright H.PrightInv i j a b ne (fun e => pq (H.distinct e))
    x y H.inverse.2.2.2 pa pb qa qb
  exact ⟨firstRect H.Pright i a x,secondRect H.PrightInv a b j y,t.1,t.2.1,
    first_right_protect _ _ _ _ _ _ (H.right_protection i hi),
    second_right_protect _ _ _ _ _ _ _ (H.equal_marked_row p q (s p q) (r p q)),t.2.2,⟨p,q,pq,rfl,rfl⟩⟩

end ProtectedHub
end SFTDimension.HubChart
