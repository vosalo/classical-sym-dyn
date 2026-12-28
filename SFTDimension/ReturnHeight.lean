import SFTDimension.ReturnBound

namespace SFTDimension.ReturnWidth
open Bipartite MissingPeriod
variable {d e f : Nat} {A : Mat d d} {B : Mat e e}

theorem shortest {u v : Fin e} (m : Nat) (hit : 0 < mult (B.pow m) u v)
    (mi : ∀ i, 0 < mult (B.pow i) u v → m ≤ i) : m+1 ≤ e := by
  let x := fun i (b : Fin e) => (mult (B.pow i) u b : Int)
  let y := fun j (b : Fin e) => (mult (B.pow j) b v : Int)
  have link (i j : Nat) : dot (List.finRange e) (x i) (y j) = (mult (B.pow (i+j)) u v : Int) := by
    have hh : B.pow (i+j) = (B.pow i).thenM (B.pow j) := Mat.ext (funext (B.pow_add i j))
    rw [hh,mul_sum]
    generalize List.finRange e = l
    induction l with
    | nil => simp [dot]
    | cons a l ih =>
      simp only [dot,List.map_cons,List.sum_cons,Int.natCast_add] at *
      rw [ih]; simp [x,y]
  have lt (i j : Nat) (ij : i+j<m) : dot (List.finRange e) (x i) (y j) = 0 := by
    rw [link]
    have := mi (i+j)
    omega
  have eq (i j : Nat) (ij : i+j=m) : dot (List.finRange e) (x i) (y j) ≠ 0 := by
    rw [link,ij]; omega
  simpa using triangular m _ x y lt eq

def height (A : Mat d d) (r : Nat) :=
  mass (List.range (r+1)) (fun n => trace (A.pow n))

theorem entry (h : Strong A B) (pb : Primitive B) (u v : Fin e) {r : Nat} (re : e ≤ r) :
    mult B u v ≤ height A r := by
  obtain ⟨_,m,_,pm⟩ := pb
  have any : ∃ n, 0<mult (B.pow n) v u := ⟨m,by have := pm v u; unfold mult; omega⟩
  have least : ∃ n, 0<mult (B.pow n) v u ∧ ∀ j, 0<mult (B.pow j) v u → n ≤ j := by
    obtain ⟨n,hn⟩ := any
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : ∃ j, j<n ∧ 0<mult (B.pow j) v u
      · obtain ⟨j,hj,hp⟩ := small
        exact ih j hj hp
      · exact ⟨n,hn,fun j hj => Nat.le_of_not_gt fun lt => small ⟨j,lt,hj⟩⟩
  obtain ⟨n,hn,mi⟩ := least
  have nr := shortest n hn mi
  have multBound : mult B u v ≤ mult (B.pow (n+1)) u u := by
    rw [Nat.add_comm,diag]
    apply Nat.le_trans _ (pointLe (List.mem_finRange v) (fun b => term B 1 n (u,b)))
    change mult B u v ≤ mult B u v * mult (B.pow n) v u
    exact Nat.le_mul_of_pos_right _ hn
  have tr : mult (B.pow (n+1)) u u ≤ trace (B.pow (n+1)) :=
    pointLe (List.mem_finRange u) (fun b => mult (B.pow (n+1)) b b)
  rw [transport h _ (by omega)] at tr
  exact Nat.le_trans (Nat.le_trans multBound tr)
    (pointLe (List.mem_range.mpr (by omega : n+1 < r+1)) (fun j => trace (A.pow j)))

theorem factor_entry {C : Mat f f} (R : Mat e f) (S : Mat f e)
    (rs : R.thenM S = B) (sr : S.thenM R = C)
    (h : Strong A B) (pb : Primitive B) (pc : Primitive C)
    (u : Fin e) (v : Fin f) {r : Nat} (re : e ≤ r) :
    mult R u v ≤ height A r := by
  obtain ⟨_,m,hp,hm⟩ := pc
  cases m with
  | zero => omega
  | succ m =>
    have eq : C.pow (m+1) = S.thenM (R.thenM (C.pow m)) := by
      rw [← MissingPeriod.factor,← sr]
      rfl
    have pos : 0 < mult (C.pow (m+1)) v v := by
      have := hm v v
      unfold mult; omega
    rw [eq,mul_sum] at pos
    obtain ⟨w,_,hw⟩ := hasPos (l:=List.finRange e)
      (f:=fun a => mult S v a * mult (R.thenM (C.pow m)) a v) pos
    have sw : 0 < mult S v w := (Nat.pos_of_mul_pos_right hw)
    apply Nat.le_trans _ (entry h pb u w re)
    rw [← rs,mul_sum]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ sw)
      (pointLe (List.mem_finRange v) (fun a => mult R u a * mult S a w))

#print axioms shortest
#print axioms entry
#print axioms factor_entry
end SFTDimension.ReturnWidth
