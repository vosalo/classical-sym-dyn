import SFTDimension.SignedReps
import SFTDimension.SignedSupport

/-!
The actual observables are sums of weights over pairs of source orbits.
For phase sums only the diagonal contributes. The entry for an inversion
uses the strict order on both bases. Both weights are unchanged on
retained pairs.
-/
namespace SFTDimension.Signed
open Periodic PeriodicAction OrbitCount Bipartite
variable {d e m n : Nat} {A A' : Mat d d} {B B' : Mat e e}

def score (parity : Bool) (x y u v t : Nat) : Nat :=
  if parity then (if x < y ∧ v < u then 1 else 0)
  else if x = y then t else 0

def stats (parity : Bool) (p : Periodic.Perm (Points m n)) (hn : 0 < n) :=
  if parity then inversions (extend (fun i => (p.act (atZero hn i)).1.val)) m
  else phaseSum p

def pairs (m : Nat) := (List.finRange m).flatMap (fun j =>
  (List.finRange m).map fun i => (i,j))

def value (parity : Bool) (p : Periodic.Perm (Points m n)) (hn : 0 < n)
    (xy : Fin m × Fin m) :=
  score parity xy.1.val xy.2.val (p.act (atZero hn xy.1)).1.val
    (p.act (atZero hn xy.2)).1.val (p.act (atZero hn xy.1)).2.val

private theorem sum_range (f : Nat → Nat) (k) :
    sumFirst f k = ((List.range k).map f).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumFirst, ih, List.range_succ, List.map_append, List.sum_append_nat]
    simp

private theorem count_col (q : Bool) (f g : Nat → Nat) (j m : Nat) (h : j < m) :
    ((List.range m).map (fun i => score q i j (f i) (f j) (g i))).sum =
      if q then larger f (f j) j else g j := by
  have aux (k : Nat) (hk : k ≤ j) :
      ((List.range k).map (fun i => score q i j (f i) (f j) (g i))).sum =
        if q then larger f (f j) k else 0 := by
    induction k with
    | zero => cases q <;> rfl
    | succ k ih =>
      rw [List.range_succ,List.map_append,List.sum_append_nat,ih (by omega)]
      cases q <;> simp [score,larger,show k < j by omega,show k ≠ j by omega]
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append_nat]
    by_cases hm : m = j
    · subst m
      rw [aux j (by omega)]
      cases q <;> simp [score]
    rw [ih (by omega)]
    simp [score,hm,show ¬ m < j by omega]

theorem stats_sum (q : Bool) (p : Periodic.Perm (Points m n)) (hn : 0 < n) :
    stats q p hn = ((pairs m).map (value q p hn)).sum := by
  let f := extend (fun i => (p.act (atZero hn i)).1.val)
  let g := extend (fun i => (p.act (atZero hn i)).2.val)
  let r := fun j => if q then larger f (f j) j else g j
  have eq : stats q p hn = ((List.range m).map r).sum := by
    rw [← sum_range]
    cases q with
    | false => simp [stats,r,phaseSum,hn,g]
    | true =>
      change inversions f m = sumFirst (fun j => larger f (f j) j) m
      generalize m = k
      induction k with
      | zero => rfl
      | succ k ih => rw [inversions,sumFirst,ih]
  have en : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem <;> simp
  rw [eq,← en,List.map_map,pairs,List.map_flatMap]
  have col (j : Fin m) :
      (((List.finRange m).map (fun i => (i,j))).map (value q p hn)).sum = r j.val := by
    have hc := count_col q f g j.val m j.isLt
    rw [← en,List.map_map] at hc
    rw [List.map_map]
    refine Eq.trans ?_ hc
    apply congrArg List.sum
    exact List.map_congr_left (fun i _ => by simp [value,f,g,extend])
  generalize List.finRange m = l at *
  have aux (ys : List (Fin m)) : (ys.map (r ∘ Fin.val)).sum =
      (ys.flatMap (fun j => (l.map (fun i => (i,j))).map (value q p hn))).sum := by
    induction ys with
    | nil => rfl
    | cons j ys ih => rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.sum_append_nat,col,ih]; rfl
  exact aux l

def support (L : Arrow A → List Nat) (n : Nat) (i : Fin (count A n)) :=
  (List.finRange n).flatMap fun t => L ((representative A n i).word t.val)

def terms (q : Bool) (F : BlockIso A B) (hn : 0 < n) (L : Arrow A → List Nat) : Terms :=
  (pairs (count A n)).map fun xy => (support L n xy.1 ++ support L n xy.2,
    value q (action F n) hn xy)

theorem terms_small (q : Bool) (F : BlockIso A B) (hn : 0 < n) (L : Arrow A → List Nat)
    (h : ∀ a, (L a).length ≤ 2) :
    ∀ t ∈ terms q F hn L, t.1.length ≤ 4*n := by
  have bound (i : Fin (count A n)) : (support L n i).length ≤ 2*n := by
    have aux (l : List (Fin n)) :
        (l.flatMap fun t => L ((representative A n i).word t.val)).length ≤ 2*l.length := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.flatMap_cons,List.length_append,List.length_cons]
        have := h ((representative A n i).word a.val)
        omega
    simpa [support] using aux (List.finRange n)
  intro t ht
  obtain ⟨xy,_,rfl⟩ := List.mem_map.mp ht
  simp only [List.length_append]
  have := bound xy.1
  have := bound xy.2
  omega

private theorem read_eq {α : Type} (p : Test) (l : List α) (s : α → List Nat)
    (v : α → Nat) :
    read (l.map (fun x => (s x, v x))) p =
      ((l.filter (fun x => (s x).all p)).map v).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : (s x).all p <;> simp only [read,List.map_cons,List.sum_cons,weight,h,
      Bool.false_eq_true,List.filter_cons,↓reduceIte,Nat.zero_add] at * <;> omega

theorem stats_read (q : Bool) (F : BlockIso A B) (G : BlockIso A' B') (hn : 0 < n)
    (E : Embed A A') (D : Embed B B') (square : ∀ x, G.act (E.point x) = D.point (F.act x))
    (p : Test) (L : Arrow A' → List Nat) (hl : ∀ a, E.keep a = (L a).all p) :
    stats q (action F n) hn = read (terms q G hn L) p := by
  obtain ⟨a,ha,oa,ra⟩ := E.labels n
  obtain ⟨b,_,ob,rb⟩ := D.labels n
  have eq (i : Fin (count A n)) :
      image G n (atZero hn (a i)) =
        (b (image F n (atZero hn i)).1,(image F n (atZero hn i)).2) := by
    apply decode_injective B' n
    apply Subtype.ext
    rw [decode_image]
    change G.act ((representative A' n (a i)).shift 0) = (representative B' n _).shift _
    rw [← ra,← rb,← E.shift,← D.shift,square]
    exact congrArg D.point (decode_image F n (atZero hn i)).symm
  have val (xy : Fin (count A n) × Fin (count A n)) :
      value q (action G n) hn (a xy.1,a xy.2) = value q (action F n) hn xy := by
    simp only [value,action,reindex,Fin.val_cast,eq,score]
    have o₁ : (a xy.1).val < (a xy.2).val ↔ xy.1.val < xy.2.val := oa _ _
    have o₂ : (b (image F n (atZero hn xy.2)).1).val <
        (b (image F n (atZero hn xy.1)).1).val ↔
        (image F n (atZero hn xy.2)).1.val < (image F n (atZero hn xy.1)).1.val := ob _ _
    have o₃ : (a xy.1).val = (a xy.2).val ↔ xy.1.val = xy.2.val := by
      have := oa xy.2 xy.1
      omega
    simp only [o₁,o₂,o₃]
  have pairMap : (pairs (count A n)).map (fun xy => (a xy.1,a xy.2)) =
      (pairs (count A' n)).filter (fun xy => (support L n xy.1 ++ support L n xy.2).all p) := by
    apply product_filter ha ha (fun i j => (j,i)) (fun i j => (j,i)) _ _ (by intros; rfl)
    intro i j
    have eq (k : Fin (count A' n)) : (support L n k).all p = E.active n (representative A' n k) := by
      rw [Bool.eq_iff_iff]
      simp only [support,List.all_flatMap,List.all_eq_true,List.mem_finRange,Embed.active,
        Embed.accepts,decide_eq_true_eq,hl,true_implies]
    simp [eq,Bool.and_comm]
  rw [stats_sum,terms,read_eq,← pairMap,List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun xy _ => (val xy).symm))

end SFTDimension.Signed
