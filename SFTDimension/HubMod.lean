import SFTDimension.HubPowers

/-!
## First-return counts via queries of a single adjacency entry

The algorithm takes the adjacency function directly. It never forms rows,
powers, or lists of vertices. The depth parameter b bounds the nested calls
to matrix entries. For n ≤ 2^b this much fuel is sufficient.

The list sums occur only in correctness proofs. Both evaluation and proofs
allow arbitrary edge multiplicities. Take m > 0 for the register bounds.
-/

namespace SFTDimension.Hub.Modular
open Bipartite
variable {d : Nat} {A : Mat d d}

/-- Tail-recursive traversal of the first k vertices in descending order. -/
def scan (m : Nat) (f : Fin d → Nat) : (k : Nat) → k ≤ d → Nat → Nat
  | 0, _, x => x % m
  | k+1, h, x => scan m f k (by omega) ((x + f ⟨k,h⟩) % m)

def sumMod (m d : Nat) (f : Fin d → Nat) : Nat := scan m f d (Nat.le_refl _) 0

theorem scan_eq (m : Nat) (f g : Fin d → Nat)
    (ok : ∀ i, f i % m = g i % m) (k : Nat) (hk : k ≤ d) (x : Nat) :
    scan m f k hk x =
      (x + ((List.finRange k).map fun i => g (Fin.castLE hk i)).sum) % m := by
  induction k generalizing x with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan,ih,List.finRange_succ_last,List.map_append,List.map_map,List.sum_append_nat]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      Function.comp_def,Nat.mod_add_mod]
    rw [Nat.add_comm _ (g _),←Nat.add_assoc]
    exact Nat.add_mod_eq_add_mod_right _ (Nat.add_mod_eq_add_mod_left x (ok ⟨k,hk⟩))

theorem sumMod_eq (m : Nat) (f g : Fin d → Nat) (ok : ∀ i, f i % m = g i % m) :
    sumMod m d f = ((List.finRange d).map g).sum % m := by
  simpa only [sumMod,Nat.zero_add,Fin.castLE_refl] using scan_eq m f g ok d (Nat.le_refl _) 0

theorem sumMod_lt (m : Nat) (hm : 0 < m) (f : Fin d → Nat) : sumMod m d f < m := by
  rw [sumMod_eq m f f (fun _ => rfl)]
  exact Nat.mod_lt _ hm

/-- Each child receives at most half the parent length rounded up. At
depth zero only the identity and the input relation are used. -/
def entry (a : Fin d → Fin d → Nat) (m : Nat) :
    Nat → Nat → Fin d → Fin d → Nat
  | 0, n, i, j => (if n = 0 then (if i = j then 1 else 0) else a i j) % m
  | b+1, n, i, j =>
    sumMod m d (fun k => entry a m b (n/2) i k * entry a m b (n-n/2) k j)

theorem entry_lt (a : Fin d → Fin d → Nat) (m : Nat) (hm : 0 < m)
    (b n : Nat) (i j : Fin d) : entry a m b n i j < m := by
  cases b with
  | zero => rw [entry]; exact Nat.mod_lt _ hm
  | succ b => rw [entry]; exact sumMod_lt _ hm _

theorem entry_eq (A : Mat d d) (m b n : Nat) (hn : n ≤ 2^b) (i j : Fin d) :
    entry (mult A) m b n i j = mult (A.pow n) i j % m := by
  induction b generalizing n i j with
  | zero =>
    rw [Nat.pow_zero] at hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · by_cases eq : i = j
      · subst j; simp [entry,mult,unitVec]
      · simp [entry,mult,unitVec,eq]
    · rfl
  | succ b ih =>
    have h : A.pow n = (A.pow (n/2)).thenM (A.pow (n-n/2)) := by
      apply Mat.ext
      funext x
      exact (congrArg (fun l => A.pow l x) (show n = n/2+(n-n/2) by omega)).trans
        (A.pow_add _ _ x)
    rw [Nat.pow_succ] at hn
    rw [entry,h,mul_sum]
    apply sumMod_eq
    intro k
    rw [ih _ (by omega),ih _ (by omega),Nat.mod_mul_mod,Nat.mul_mod_mod]

def countMod (a : Fin d → Fin d → Nat) (v : Fin d) (m b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    sumMod m d (fun k => (a v k % m) *
      entry (fun i j => if i = v then 0 else a i j) m b n k v)

theorem countMod_lt (a : Fin d → Fin d → Nat) (v : Fin d) (m : Nat) (hm : 0 < m)
    (b n : Nat) : countMod a v m b n < m := by
  cases n with
  | zero => exact hm
  | succ n => rw [countMod]; exact sumMod_lt _ hm _

theorem countMod_eq (H : Hub A) (m b n : Nat) (hn : n ≤ 2^b) :
    countMod (mult A) H.vertex m b n = H.count n % m := by
  cases n with
  | zero => simp [countMod,count_zero]
  | succ n =>
    have hh : (fun i j => if i = H.vertex then 0 else mult A i j) = mult H.stop :=
      funext fun i => funext fun j => (H.mult_stop i j).symm
    rw [countMod,hh,count_power,mul_sum]
    apply sumMod_eq
    intro k
    rw [entry_eq _ _ _ _ (by omega),Nat.mod_mul_mod,Nat.mul_mod_mod]

end SFTDimension.Hub.Modular

