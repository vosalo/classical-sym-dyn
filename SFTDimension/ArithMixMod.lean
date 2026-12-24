import SFTDimension.LocalDecision

/-!
Shift equivalence over a finite residue ring for arbitrary presentation
sizes. An individual row of a power has at most m^d residues. Every row
has become periodic by then, with no bound on a common period needed
by the test. Padding the inverse intertwiner brings every witness to
the same computable lag. The criterion is exact over the residue ring
and gives a necessary condition over the nonnegative integers.
-/
namespace SFTDimension.ArithMixMod
open Bipartite LocalDecision

variable {m d e f k l : Nat} {A : Mat d d} {B : Mat e e}
  {R R' : Mat d e} {S S' : Mat e d}

/-- Equality of every entry in the quotient by m. -/
def EqM (m : Nat) (R S : Mat d e) : Prop :=
  ∀ i j, mult R i j % m = mult S i j % m

instance (m : Nat) (R S : Mat d e) : Decidable (EqM m R S) := by
  unfold EqM
  infer_instance

theorem EqM.refl (m : Nat) (R : Mat d e) : EqM m R R := fun _ _ => rfl

theorem EqM.symm (h : EqM m R R') : EqM m R' R := fun i j => (h i j).symm

theorem EqM.trans {T : Mat d e} (h : EqM m R R') (g : EqM m R' T) : EqM m R T :=
  fun i j => (h i j).trans (g i j)

private theorem row_mul {X X' : Mat e f} {i : Fin d}
    (p : ∀ j, mult R i j % m = mult R' i j % m) (q : EqM m X X') (j : Fin f) :
    mult (R.thenM X) i j % m = mult (R'.thenM X') i j % m := by
  rw [mul_sum, mul_sum]
  induction List.finRange e with
  | nil => rfl
  | cons u us ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.add_mod,
      Nat.add_mod (mult R' i u * mult X' u j),ih,Nat.mul_mod,
      Nat.mul_mod (mult R' i u), p u, q u j]

theorem EqM.mul {X X' : Mat e f} (p : EqM m R R') (q : EqM m X X') :
    EqM m (R.thenM X) (R'.thenM X') :=
  fun i => row_mul (p i) q

private theorem powers (A : Mat d d) (k l : Nat) :
    A.pow (k+l) = (A.pow k).thenM (A.pow l) := Mat.ext (funext (A.pow_add k l))

private theorem repeat_in {α : Type} [DecidableEq α] (xs : List α)
    (u : Nat → α) (all : ∀ i, u i ∈ xs) :
    ∃ i j, i < j ∧ j ≤ xs.length ∧ u i = u j := by
  have fit (n : Nat) (l : List α) (mem : ∀ i, i < n → u i ∈ l)
      (inj : ∀ i j, i < j → j < n → u i ≠ u j) : n ≤ l.length := by
    induction n generalizing l with
    | zero => omega
    | succ n ih =>
      have hn := mem n (by omega)
      have h := ih (l.erase (u n))
        (fun i hi => (List.mem_erase_of_ne (inj i n hi (by omega))).mpr (mem i (by omega)))
        (fun i j hij hj => inj i j hij (by omega))
      rw [List.length_erase_of_mem hn] at h
      have := List.length_pos_of_mem hn
      omega
  apply Classical.byContradiction
  intro no
  have bad := fit (xs.length+1) xs (fun i _ => all i)
    (fun i j hij hj e => no ⟨i,j,hij,by omega,e⟩)
  omega

private theorem vector_count {α : Type} (xs : List α) (d : Nat) :
    (vectors xs d).length = xs.length ^ d := by
  induction d with
  | zero => simp [vectors]
  | succ d ih =>
    simp only [vectors,List.length_flatMap,List.length_map,ih,List.map_const',
      List.sum_replicate_nat,Nat.pow_succ]
    rw [Nat.mul_comm]

private def row (hm : 0 < m) (R : Mat d e) (i : Fin d) : Fin e → Fin m :=
  fun j => ⟨mult R i j % m, Nat.mod_lt _ hm⟩

private theorem row_periodic (hm : 0 < m) (A : Mat d d) (i : Fin d)
    (large : m^d ≤ l) : ∃ p, 0 < p ∧ ∀ j,
      mult (A.pow l) i j % m = mult (A.pow (l+p)) i j % m := by
  obtain ⟨a,b,lt,le,eq⟩ := repeat_in (vectors (List.finRange m) d)
    (fun t => row hm (A.pow t) i) (fun _ => mem_vectors List.mem_finRange _)
  rw [vector_count, List.length_finRange] at le
  have h (j : Fin d) : mult (A.pow a) i j % m = mult (A.pow b) i j % m :=
    congrArg Fin.val (congrFun eq j)
  refine ⟨b-a,by omega,fun j => ?_⟩
  have step := row_mul h (EqM.refl m (A.pow (l-a))) j
  rw [← powers,← powers, show a+(l-a)=l by omega,
    show b+(l-a)=l+(b-a) by omega] at step
  exact step

private theorem row_repeat (A : Mat d d) {i : Fin d} {p : Nat}
    (h : ∀ j, mult (A.pow l) i j % m = mult (A.pow (l+p)) i j % m)
    (a : Nat) (j : Fin d) :
    mult (A.pow l) i j % m = mult (A.pow (l+p*a)) i j % m := by
  induction a generalizing j with
  | zero => simp
  | succ a ih =>
    have step := row_mul ih (EqM.refl m (A.pow p)) j
    rw [← powers,← powers] at step
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (h j).trans step

/-- All rows may have different eventual periods. Taking products of
periods gives a simultaneous recurrence at the fixed initial time l. -/
theorem periodic (hm : 0 < m) (A : Mat d d) (large : m^d ≤ l) :
    ∃ p, 0 < p ∧ EqM m (A.pow l) (A.pow (l+p)) := by
  have aux (xs : List (Fin d)) : ∃ p, 0 < p ∧ ∀ i ∈ xs, ∀ j,
      mult (A.pow l) i j % m = mult (A.pow (l+p)) i j % m := by
    induction xs with
    | nil => exact ⟨1,by decide,by simp⟩
    | cons i xs ih =>
      obtain ⟨p,hp,a⟩ := row_periodic hm A i large
      obtain ⟨q,hq,b⟩ := ih
      refine ⟨p*q,Nat.mul_pos hp hq,fun r hr j => ?_⟩
      rcases List.mem_cons.mp hr with rfl|hr
      · exact row_repeat A a q j
      · rw [Nat.mul_comm]
        exact row_repeat A (b r hr) p j
  obtain ⟨p,hp,h⟩ := aux (List.finRange d)
  exact ⟨p,hp,fun i => h i (List.mem_finRange i)⟩

/-- The four ordinary equations interpreted modulo m. Factors are
arbitrary natural lifts of residue matrices. -/
structure ModSE (m : Nat) (A : Mat d d) (B : Mat e e)
    (R : Mat d e) (S : Mat e d) (k : Nat) : Prop where
  forward : EqM m (A.thenM R) (R.thenM B)
  backward : EqM m (B.thenM S) (S.thenM A)
  rs : EqM m (R.thenM S) (A.pow k)
  sr : EqM m (S.thenM R) (B.pow k)

instance (m : Nat) (A : Mat d d) (B : Mat e e)
    (R : Mat d e) (S : Mat e d) (k : Nat) : Decidable (ModSE m A B R S k) :=
  decidable_of_iff (EqM m (A.thenM R) (R.thenM B) ∧ EqM m (B.thenM S) (S.thenM A) ∧
    EqM m (R.thenM S) (A.pow k) ∧ EqM m (S.thenM R) (B.pow k))
    ⟨fun ⟨p,q,r,s⟩ => ⟨p,q,r,s⟩,fun h => ⟨h.forward,h.backward,h.rs,h.sr⟩⟩

theorem of_se (m : Nat) (h : SE A B R S k) : ModSE m A B R S k := by
  have lift {u v} {X Y : Mat u v} (h : ∀ x, X x = Y x) : EqM m X Y := by
    rw [Mat.ext (funext h)]
    exact EqM.refl _ _
  exact ⟨lift h.forward,lift h.backward,lift h.rs,lift h.sr⟩

theorem ModSE.change (h : ModSE m A B R S k) (p : EqM m R R') (q : EqM m S S') :
    ModSE m A B R' S' k :=
  ⟨((EqM.refl _ _).mul p.symm).trans (h.forward.trans (p.mul (EqM.refl _ _))),
   ((EqM.refl _ _).mul q.symm).trans (h.backward.trans (q.mul (EqM.refl _ _))),
   (p.symm.mul q.symm).trans h.rs, (q.symm.mul p.symm).trans h.sr⟩

theorem ModSE.pad (h : ModSE m A B R S k) (n : Nat) :
    ModSE m A B R (S.thenM (A.pow n)) (k+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ⟨h.forward,ih.backward.mul (EqM.refl m A),ih.rs.mul (EqM.refl m A),?_⟩
    exact ((EqM.refl m (S.thenM (A.pow n))).mul h.forward).trans
      (ih.sr.mul (EqM.refl m B))

/-- The uniform lag depends on the number of row residues only. -/
def lag (m d e : Nat) : Nat := max (m^d) (m^e)

theorem ModSE.reduce (hm : 0 < m) (h : ModSE m A B R S k) :
    ∃ T, ModSE m A B R T (lag m d e) := by
  let L := lag m d e
  obtain ⟨p,hp,a⟩ := periodic hm A (show m^d ≤ L from Nat.le_max_left _ _)
  obtain ⟨q,hq,b⟩ := periodic hm B (show m^e ≤ L from Nat.le_max_right _ _)
  let t := p*q*k
  have big : k ≤ L+t := Nat.le_trans (Nat.le_mul_of_pos_left k (Nat.mul_pos hp hq))
    (Nat.le_add_left _ _)
  have a' : EqM m (A.pow L) (A.pow (L+t)) := by
    unfold t
    rw [Nat.mul_assoc]
    exact fun i => row_repeat A (a i) _
  have b' : EqM m (B.pow L) (B.pow (L+t)) := by
    unfold t
    rw [Nat.mul_comm p q, Nat.mul_assoc]
    exact fun i => row_repeat B (b i) _
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le big
  have step := h.pad w
  rw [← hw] at step
  exact ⟨_,step.forward,step.backward,step.rs.trans a'.symm,step.sr.trans b'.symm⟩

private def lift (w : Fin d → Fin e → Fin m) : Mat d e :=
  Mat.fromRows (fun i j => (w i j).val) (fun _ _ => Int.natCast_nonneg _)

/-- Enumerate exactly m^(d e) entry arrays. -/
def candidates (m d e : Nat) : List (Mat d e) :=
  (vectors (vectors (List.finRange m) e) d).map lift

theorem candidates_size (m d e : Nat) : (candidates m d e).length = m^(d*e) := by
  rw [candidates, List.length_map, vector_count, vector_count, List.length_finRange,
    Nat.mul_comm, Nat.pow_mul]

theorem covers (hm : 0 < m) (R : Mat d e) : ∃ T ∈ candidates m d e, EqM m R T := by
  refine ⟨lift (row hm R),List.mem_map.mpr ⟨_,mem_vectors (mem_vectors List.mem_finRange) _,rfl⟩,?_⟩
  intro i j
  rw [mult, lift, mult, Mat.fromRows_unit, Int.toNat_natCast]
  exact (Nat.mod_mod _ _).symm

/-- Return actual factors at the guaranteed lag. The two lists are
enumerated separately, so a table of all pairs is unnecessary. -/
def solve (m : Nat) (A : Mat d d) (B : Mat e e) : Option (Mat d e × Mat e d) :=
  let ys := candidates m e d
  (candidates m d e).findSome? fun X =>
    (ys.find? fun Y => decide (ModSE m A B X Y (lag m d e))).map (Prod.mk X)

theorem solve_sound (h : solve m A B = some (R,S)) :
    ModSE m A B R S (lag m d e) := by
  obtain ⟨_,X,_,_,hp,_⟩ := List.findSome?_eq_some_iff.mp h
  obtain ⟨Y,hy,eq⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have pass := List.find?_some hy
  exact of_decide_eq_true pass

def test (m : Nat) (A : Mat d d) (B : Mat e e) : Bool := (solve m A B).isSome

/-- Exact, unbounded-lag shift equivalence test over Z/m. -/
theorem test_iff (hm : 0 < m) :
    test m A B = true ↔ ∃ k R S, ModSE m A B R S k := by
  constructor
  · intro pass
    obtain ⟨⟨R,S⟩,h⟩ := Option.isSome_iff_exists.mp pass
    exact ⟨_,_,_,solve_sound h⟩
  · rintro ⟨_,R,_,h⟩
    obtain ⟨T,st⟩ := h.reduce hm
    obtain ⟨X,hx,p⟩ := covers hm R
    obtain ⟨Y,hy,q⟩ := covers hm T
    simp only [test,solve,List.findSome?_isSome_iff,Option.isSome_map,
      List.find?_isSome,decide_eq_true_eq]
    exact ⟨X,hx,Y,hy,st.change p q⟩

theorem necessary_se (hm : 0 < m) (h : SE A B R S k) : test m A B = true :=
  (test_iff hm).mpr ⟨_,_,_,of_se m h⟩

theorem necessary_iso (hm : 0 < m) (U : Iso A B) : test m A B = true := by
  obtain ⟨_,_,_,_,_,_,h⟩ := U.shift_equivalence
  exact necessary_se hm h

theorem necessary_strong (hm : 0 < m) (h : Strong A B) : test m A B = true := by
  obtain ⟨U,_⟩ := strong_iff_path.mp h
  exact necessary_iso hm U

theorem necessary (hm : 0 < m) (h : Topology.Conjugate A B) : test m A B = true :=
  necessary_strong hm (AllSFT.conjugate_iff.mp h)

theorem reject (hm : 0 < m) (h : test m A B = false) : ¬ Topology.Conjugate A B :=
  fun c => Bool.noConfusion (h.symm.trans (necessary hm c))

end SFTDimension.ArithMixMod
