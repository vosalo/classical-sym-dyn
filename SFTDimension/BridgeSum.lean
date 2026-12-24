import SFTDimension.AllSFT

/-!
# Entrywise expansion of a transfer between two blocks

The cells of a rectangular matrix are enumerated once each. Expanding
T in the corresponding elementary matrices and distributing the two
products gives an integer linear combination of elementary transfers.
-/

namespace SFTDimension.BridgeSum
open Bipartite

abbrev Idx (d e : Nat) := Fin d × Fin e

def cells (d e : Nat) : List (Idx d e) :=
  (List.finRange d).flatMap fun i => (List.finRange e).map fun j => (i,j)

variable {d e f : Nat}

theorem mem_cells (u : Idx d e) : u ∈ cells d e :=
  List.mem_flatMap.mpr ⟨u.1,List.mem_finRange _,List.mem_map.mpr
    ⟨u.2,List.mem_finRange _,rfl⟩⟩

private theorem indices (d : Nat) : (List.finRange d).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

theorem nodup_cells (d e : Nat) : (cells d e).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ (indices _)
    intro x y ne h
    exact ne (congrArg Prod.snd h)
  · refine List.Pairwise.imp ?_ (indices _)
    intro i j ne x hx y hy eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)

def unit (u : Idx d e) : Mat d e :=
  Mat.fromRows (fun i j => if (i,j) = u then 1 else 0)
    (by intro i j; dsimp only; split <;> omega)

def val (X : Mat d e) (j : Idx d e) : Int := X (unitVec j.1) j.2

def delta (P : Mat d d) (Q : Mat e e) (T : Mat d e) (j : Idx d e) : Int :=
  val (P.thenM T) j - val (T.thenM Q) j

theorem val_unit (u j : Idx d e) : val (unit u) j = if j = u then 1 else 0 := by
  rw [val,unit,Mat.fromRows_unit]

theorem val_nonneg (T : Mat d e) (u : Idx d e) : 0 ≤ val T u := by
  rw [val,← mult_cast]
  exact Int.natCast_nonneg _

theorem val_mul (R : Mat d e) (S : Mat e f) (j : Idx d f) :
    val (R.thenM S) j =
      ((List.finRange e).map fun k => val R (j.1,k) * val S (k,j.2)).sum := by
  rw [val,← mult_cast,mul_sum]
  induction List.finRange e with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_mul,mult_cast,mult_cast,
      ih,List.map_cons,List.sum_cons]
    rfl

theorem basis (T : Mat d e) (j : Idx d e) :
    val T j = ((cells d e).map fun u => val T u * val (unit u) j).sum := by
  have one (l : List (Idx d e)) (h : l.Nodup) :
      (l.map fun u => val T u * val (unit u) j).sum = if j ∈ l then val T j else 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨no,nd⟩ := List.nodup_cons.mp h
      rw [List.map_cons,List.sum_cons,ih nd,val_unit]
      by_cases eq : j = a
      · subst j
        simp [no]
      · simp [eq]
  rw [one _ (nodup_cells _ _),if_pos (mem_cells _)]

variable {α : Type}

private theorem sum_add (l : List α) (x y : α → Int) :
    (l.map x).sum + (l.map y).sum = (l.map fun k => x k + y k).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem scale (T : Mat d e) (j : Idx d e) (c : Int) :
    c * val T j = ((cells d e).map fun u => val T u * (c * val (unit u) j)).sum := by
  rw [basis T j]
  induction cells d e with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons,List.sum_cons,Int.mul_add,ih,List.map_cons,List.sum_cons,
      ← Int.mul_assoc,Int.mul_comm c,Int.mul_assoc]

private theorem linear (T : Mat d e) (l : List α) (coeff : α → Int) (pick : α → Idx d e) :
    (l.map fun i => coeff i * val T (pick i)).sum =
      ((cells d e).map fun u =>
        val T u * (l.map fun i => coeff i * val (unit u) (pick i)).sum).sum := by
  induction l with
  | nil =>
    induction cells d e with
    | nil => simp
    | cons u l ih => simpa using ih
  | cons k l ih =>
    rw [List.map_cons,List.sum_cons,ih,scale T (pick k),sum_add]
    simp only [List.map_cons,List.sum_cons,Int.mul_add]

theorem left (P : Mat d d) (T : Mat d e) (j : Idx d e) :
    val (P.thenM T) j =
      ((cells d e).map fun u => val T u * val (P.thenM (unit u)) j).sum := by
  simp only [val_mul]
  exact linear T _ (fun i => val P (j.1,i)) (fun i => (i,j.2))

private theorem val_right (T : Mat d e) (Q : Mat e e) (j : Idx d e) :
    val (T.thenM Q) j =
      ((List.finRange e).map fun k => val Q (k,j.2) * val T (j.1,k)).sum := by
  rw [val_mul]
  exact congrArg List.sum (List.map_congr_left fun _ _ => Int.mul_comm _ _)

theorem right (Q : Mat e e) (T : Mat d e) (j : Idx d e) :
    val (T.thenM Q) j =
      ((cells d e).map fun u => val T u * val ((unit u).thenM Q) j).sum := by
  simp only [val_right]
  exact linear T _ (fun i => val Q (i,j.2)) (fun i => (j.1,i))

theorem expand (P : Mat d d) (Q : Mat e e) (T : Mat d e) (j : Idx d e) :
    delta P Q T j = ((cells d e).map fun u => val T u * delta P Q (unit u) j).sum := by
  rw [delta,left P T,right Q T]
  induction cells d e with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons,List.sum_cons,delta,Int.mul_sub] at ih ⊢
    omega

end SFTDimension.BridgeSum
