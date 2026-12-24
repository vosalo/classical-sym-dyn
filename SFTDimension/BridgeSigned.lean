import SFTDimension.BridgeProducts
import SFTDimension.BridgeLine
import SFTDimension.BridgeSum

/-!
Turning signed changes of the connecting block into nonnegative elementary
equivalences. After spreading both endpoints the same number of times,
the safety bound for rounding depends only on the two diagonal blocks.
-/
namespace SFTDimension.Bridge
open Bipartite BridgeGrowth BridgeSum
variable {d e : Nat} {P : Mat d d} {Q : Mat e e} {X Y U V : Mat d e}

def decode (Z : Idx d e → Int) : Mat d e :=
  Mat.fromRows (fun i j => ((Z (i,j)).toNat : Int)) (by intro i j; exact Int.natCast_nonneg _)

theorem val_decode {Z : Idx d e → Int} {u : Idx d e} (h : 0 ≤ Z u) :
    val (decode Z) u = Z u := by
  unfold decode val
  rw [Mat.fromRows_unit]
  exact Int.toNat_of_nonneg h

theorem val_ext {X Y : Mat d e} (h : ∀ u, val X u = val Y u) : X = Y := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  exact fun i => funext (fun j => h (i,j))

@[simp] theorem decode_val (X : Mat d e) : decode (val X) = X :=
  val_ext fun u => val_decode (val_nonneg X u)

private theorem add_base (C : Idx d e → Int) (h : ∀ j, 0 ≤ C j) (Z : Mat d e) :
    decode (fun j => C j + val Z j) = plus (decode C) Z := by
  apply val_ext
  intro j
  rw [val_decode (Int.add_nonneg (h j) (val_nonneg Z j))]
  change C j + val Z j = val (decode C) j + val Z j
  rw [val_decode (h j)]


private def changes (d e : Nat) :=
  ((cells d e).map fun i => (true,i)) ++ ((cells d e).map fun i => (false,i))

private def v (P : Mat d d) (Q : Mat e e) (u : Bool × Idx d e) (j : Idx d e) : Int :=
  if u.1 then delta P Q (unit u.2) j else -delta P Q (unit u.2) j

private def counts (U V : Mat d e) (u : Bool × Idx d e) : Nat :=
  if u.1 then (val U u.2).toNat else (val V u.2).toNat

private theorem append_sum (a b : List Int) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons i l ih => simp only [List.cons_append,List.sum_cons,ih,Int.add_assoc]

private theorem sub_sum (l : List (Idx d e)) (U V : Mat d e) (P : Mat d d) (Q : Mat e e)
    (j : Idx d e) :
    (((l.map fun i => (true,i)) ++ (l.map fun i => (false,i))).map
      fun u => (counts U V u : Int) * v P Q u j).sum =
      (l.map fun u => val U u * delta P Q (unit u) j).sum -
      (l.map fun u => val V u * delta P Q (unit u) j).sum := by
  simp only [List.map_append,append_sum,List.map_map,Function.comp_def,counts,v,
    ↓reduceIte,Bool.false_eq_true,Int.toNat_of_nonneg (val_nonneg _ _),Int.mul_neg]
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons,List.sum_cons] at *; omega

private theorem expression (h : Balance P Q X Y U V) (j : Idx d e) :
    val Y j = val X j + ((changes d e).map fun u => (counts U V u : Int) * v P Q u j).sum := by
  rw [changes, sub_sum, ← expand, ← expand]
  have e := congrArg (fun Z => val Z j) h
  change val Y j + val (U.thenM Q) j + val (P.thenM V) j =
         val X j + val (P.thenM U) j + val (V.thenM Q) j at e
  unfold delta
  omega


private theorem finite_bound {α : Type} (l : List α) (F : α → Int) :
    ∃ b : Int, 0 ≤ b ∧ ∀ x ∈ l, F x ≤ b := by
  induction l with
  | nil => exact ⟨0, by omega, by simp⟩
  | cons a t ih =>
    obtain ⟨b,hb,h⟩ := ih
    refine ⟨max b (F a), by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | m
    · omega
    · have := h x m; omega

private theorem reserve (P : Mat d d) (Q : Mat e e) :
    ∃ b : Int, 0 ≤ b ∧ ∀ i j : Idx d e,
      val (P.thenM (unit i)) j ≤ b ∧ val ((unit i).thenM Q) j ≤ b := by
  let l := (cells d e).flatMap fun i => (cells d e).map fun j => (i,j)
  obtain ⟨b,hb,h⟩ := finite_bound l (fun p =>
    max (val (P.thenM (unit p.1)) p.2) (val ((unit p.1).thenM Q) p.2))
  refine ⟨b,hb,?_⟩
  intro i j
  have t := h (i,j) (List.mem_flatMap.mpr ⟨i,mem_cells _,List.mem_map.mpr ⟨j,mem_cells _,rfl⟩⟩)
  dsimp only at t
  omega

private def Rel (P : Mat d d) (Q : Mat e e) (Z W : Idx d e → Int) : Prop :=
  Strong (upper P (decode Z) Q) (upper P (decode W) Q)


private theorem legal (Z : Idx d e → Int) (T : Mat d e)
    (hp : ∀ j, val (P.thenM T) j ≤ Z j) (hq : ∀ j, val (T.thenM Q) j ≤ Z j)
    (s : Bool) : Rel P Q Z (fun j => Z j +
      (if s then delta P Q T j else -delta P Q T j)) := by
  unfold Rel
  cases s
  · let C := fun j => Z j - val (P.thenM T) j
    have hc : ∀ j, 0 ≤ C j := fun j => Int.sub_nonneg.mpr (hp j)
    have a : Z = fun j => C j + val (P.thenM T) j := by
      funext j; simp [C]
    have b : (fun j => Z j + (if false then delta P Q T j else -delta P Q T j)) =
        fun j => C j + val (T.thenM Q) j := by
      funext j; simp only [C,delta,Bool.false_eq_true,↓reduceIte]; omega
    rw [b, a, add_base _ hc, add_base _ hc]
    exact (move P Q _ T).symm
  · let C := fun j => Z j - val (T.thenM Q) j
    have hc : ∀ j, 0 ≤ C j := fun j => Int.sub_nonneg.mpr (hq j)
    have a : Z = fun j => C j + val (T.thenM Q) j := by
      funext j; simp [C]
    have b : (fun j => Z j + (if true then delta P Q T j else -delta P Q T j)) =
        fun j => C j + val (P.thenM T) j := by
      funext j; simp only [C,delta,↓reduceIte]; omega
    rw [b, a, add_base _ hc, add_base _ hc]
    exact move P Q _ T


/-- The required reserve is independent of the sizes of U and V. -/
theorem thick (P : Mat d d) (Q : Mat e e) :
    ∃ M : Int, ∀ X Y U V : Mat d e, Balance P Q X Y U V →
      (∀ j, M ≤ val X j) → (∀ j, M ≤ val Y j) →
      Strong (upper P X Q) (upper P Y Q) := by
  obtain ⟨b,hb,h⟩ := reserve P Q
  have bound : ∀ i ∈ changes d e, ∀ j, -b ≤ v P Q i j ∧ v P Q i j ≤ b := by
    intro i _ j
    have := h i.2 j
    have h₁ := val_nonneg (P.thenM (unit i.2)) j
    have h₂ := val_nonneg ((unit i.2).thenM Q) j
    unfold v delta
    split <;> omega
  obtain ⟨M,go⟩ := BridgeLine.interpolate _ _ _ hb bound
  refine ⟨M,?_⟩
  intro X Y U V bal hx hy
  have step : ∀ Z i, i ∈ changes d e → (∀ j, b ≤ Z j) →
      Rel P Q Z (fun j => Z j + v P Q i j) := by
    intro Z i _ hz
    exact legal Z (unit i.2) (fun j => Int.le_trans (h _ _).1 (hz j))
      (fun j => Int.le_trans (h _ _).2 (hz j)) i.1
  have r := go (Rel P Q) (fun _ => Strong.refl _)
    (fun _ _ _ => Strong.trans) step _ _ (counts U V) hx hy (expression bal)
  simpa only [Rel,decode_val] using r

