import SFTDimension.PairRange

/-! A trace bound for all entries internal to a recurrent component.
A return avoiding both endpoints closes an off-diagonal edge to a
cycle of length at most the number of vertices. -/
namespace SFTDimension.Peak
open Bipartite Components BridgeSum MultiBridgeImage BridgeTransport
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {u v : Fin e} {l : List (Fin e)}

private theorem drop_last (r : Route B l u v) : Route B (l.erase v) u v := by
  induction r with
  | edge h => exact .edge h
  | @step i j k h m _ ih =>
    by_cases z : k = j
    · subst k; exact .edge h
    exact .step h ((List.mem_erase_of_ne z).mpr m) ih

private theorem restart (r : Route B l u v) (a : Fin e) :
    Route B (l.erase a) u v ∨ Route B (l.erase a) a v := by
  induction r with
  | edge h => exact .inl (.edge h)
  | @step i j k h m _ ih =>
    rcases ih with g|g
    · by_cases z : k = a
      · subst k; exact .inr g
      exact .inl (.step h ((List.mem_erase_of_ne z).mpr m) g)
    · exact .inr g

private theorem short (r : Route B l u v) (w : Nat) (hw : l.length ≤ w) :
    ∃ n, 0 < n ∧ n ≤ w+1 ∧ 0 < mult (B.pow n) u v := by
  induction w generalizing l u with
  | zero =>
    cases r with
    | edge h => exact ⟨1,by omega,by omega,h⟩
    | step _ m _ => have := List.length_pos_of_mem m; omega
  | succ w ih =>
    cases r with
    | edge h => exact ⟨1,by omega,by omega,h⟩
    | @step i j k h m tail =>
      have t := (restart tail k).elim id id
      obtain ⟨n,_,hn,p⟩ := ih t (by rw [List.length_erase_of_mem m];omega)
      have eq : B.thenM (B.pow n) = B.pow (n+1) := Mat.ext (funext fun x => B.pow_turn n x)
      refine ⟨n+1,by omega,by omega,?_⟩
      rw [←eq]
      exact then_pos h p

theorem trace_power (s : Strong A B) (n : Nat) (hn : 0 < n) :
    tr (A.pow n) = tr (B.pow n) := by
  obtain ⟨_,q⟩ := s.product
  obtain ⟨_,_,p⟩ := PairedProduct.enrich q
  obtain ⟨_,u⟩ := Shear.power_exact_length hn p
  exact MultiBridgeAssembly.tr_product u.forget

private theorem diagonal (B : Mat e e) (i : Fin e) : mult B i i ≤ (tr B).toNat := by
  let g (j : Fin e) := val B (j,j)
  have nn (t : List (Fin e)) : 0 ≤ (t.map g).sum := by
    induction t with
    | nil => simp
    | cons j l ih =>
      have : 0 ≤ g j := val_nonneg _ _
      rw [List.map_cons,List.sum_cons];omega
  have le (t : List (Fin e)) (m : i ∈ t) : g i ≤ (t.map g).sum := by
    induction t with
    | nil => simp at m
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp m with rfl|a
      · have := nn l;omega
      · have : 0 ≤ g j := val_nonneg _ _
        have := ih a
        omega
  have q : g i ≤ tr B := le _ (List.mem_finRange i)
  have eq : (mult B i i : Int) = g i := mult_cast _ _ _
  omega

def bound (A : Mat d d) (w : Nat) : Nat :=
  (0 :: (List.range w).map (fun n => (tr (A.pow (n+1))).toNat)).max (by simp)

theorem entry_bound {d e w : Nat} {A : Mat d d} {B : Mat e e}
    (s : Strong A B) (h : e ≤ w) (i j : Fin e) (r : Components.Reach B j i) :
    Bipartite.mult B i j ≤ bound A w := by
  have aux (n : Nat) (hn : n < w) : mult (B.pow (n+1)) i i ≤ bound A w := by
    apply Nat.le_trans (diagonal _ _)
    rw [← trace_power s (n+1) (by omega)]
    have mem : (tr (A.pow (n+1))).toNat ∈ 0 :: (List.range w).map (fun r =>
        (tr (A.pow (r+1))).toNat) := List.mem_cons_of_mem 0
      (List.mem_map.mpr ⟨n,List.mem_range.mpr hn,rfl⟩)
    exact List.le_max_of_mem mem
  by_cases z : j = i
  · subst j
    exact aux 0 (by have := i.isLt; omega)
  have t := (restart (drop_last r) j).elim id id
  have m : j ∈ (List.finRange e).erase i := (List.mem_erase_of_ne z).mpr (List.mem_finRange _)
  obtain ⟨n,_,hn,p⟩ := short t (e-2) (by
    rw [List.length_erase_of_mem m,List.length_erase_of_mem (List.mem_finRange i),
      List.length_finRange]
    omega)
  have ge := List.length_pos_of_mem m
  rw [List.length_erase_of_mem (List.mem_finRange i),List.length_finRange] at ge
  have eq : B.thenM (B.pow n) = B.pow (n+1) := Mat.ext (funext fun x => B.pow_turn n x)
  have le := ArithMixReduce.term_le B (B.pow n) i j i
  rw [eq] at le
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ p)
    (Nat.le_trans le (aux n (by omega)))

#print axioms entry_bound
end SFTDimension.Peak
