import SFTDimension.CycleRestriction
import SFTDimension.Cyclic

/-! Countability is expressed by an injection of the full two-sided point
space into Nat. The classification therefore includes finite and empty shifts. -/
namespace SFTDimension.CycleFire
open Bipartite Components OrbitCount PeriodBound TwoWindows Defect
variable {d e p : Nat} {A : Mat d d} {B : Mat e e}

def Countable (A : Mat d d) := ∃ f : Point A → Nat, Function.Injective f

private theorem cantor (f : (Nat → Bool) → Nat) (u : Function.Injective f) : False := by
  classical
  let g (n : Nat) := if h : ∃ b, f b = n then Classical.choose h else fun _ => false
  let t (i : Nat) := !(g i i)
  have e : g (f t) = t := by
    have h : ∃ b, f b = f t := ⟨_,rfl⟩
    unfold g
    rw [dif_pos h]
    exact u (Classical.choose_spec h)
  have c : t (f t) = !(g (f t) (f t)) := rfl
  rw [e] at c
  cases b : t (f t) <;> rw [b] at c <;> contradiction

theorem finite_of_countable (h : Countable A) : FinitePeriodic A := by
  obtain ⟨f,u⟩ := h
  apply (finite_iff A).mpr
  refine ⟨d,fun n hn => ?_⟩
  have one (i : Fin d) : mult (A.pow n) i i ≤ 1 := by
    apply Nat.le_of_not_gt
    intro two
    let x (b : Nat → Bool) : Point (A.pow n) :=
      ⟨fun j => ⟨i,i,⟨if b j.toNat then 1 else 0,by split <;> omega⟩⟩,fun _ => rfl⟩
    apply cantor (fun b => f (Cyclic.concatenate hn (x b)))
    intro a b eq
    have t : x a = x b := Cyclic.concatenate_injective hn (u eq)
    funext j
    have v := congrArg (fun z : Point (A.pow n) => (z.word j).copy.val) t
    simp only [x,Int.toNat_natCast] at v
    cases ea : a j <;> cases eb : b j <;> simp_all only [Bool.false_eq_true,
      if_false,if_true,Nat.zero_ne_one,Nat.one_ne_zero]
  have bound (l : List (Fin d)) : (l.map (fun i => mult (A.pow n) i i)).sum ≤ l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      have := one i
      omega
  simpa [MissingPeriod.trace] using bound (List.finRange d)

private theorem common_period (a : FinitePeriodic A) :
    ∃ p : Nat, 0 < p ∧ ∀ x : Point A, PeriodicPoint x → x.shift p = x := by
  obtain ⟨l,h⟩ := a
  suffices ∃ p : Nat, 0 < p ∧ ∀ x ∈ l, PeriodicPoint x → x.shift p = x by
    obtain ⟨p,hp,f⟩ := this
    exact ⟨p,hp,fun x px => f x (h x px) px⟩
  clear h
  induction l with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons x l ih =>
    obtain ⟨p,hp,f⟩ := ih
    by_cases q : PeriodicPoint x
    · obtain ⟨m,hm,c⟩ := q
      refine ⟨p*m,Nat.mul_pos hp hm,?_⟩
      intro y u py
      rcases List.mem_cons.mp u with rfl|b
      · rw [Nat.mul_comm]; exact multiple c p
      · exact multiple (f y b py) m
    exact ⟨p,hp,fun y u py => f y ((List.mem_cons.mp u).resolve_left
      (fun e => q (e ▸ py))) py⟩

private theorem return_limit (fixed : ∀ x : Point A, PeriodicPoint x → x.shift p = x)
    (x : Point A) {i j : Int}
    (b : Bad p x i) (e : vertex x i = vertex x j) : j ≤ i + p := by
  apply Int.le_of_not_gt
  intro lt
  let n := (j-i).toNat
  have hi : p < n := by unfold n;omega
  let w : Walk A (vertex x i) (vertex x i) n :=
    { segment x i n with
      stop := by
        change vertex x (i+n) = _
        rw [show i+(n:Int) = j by unfold n;omega,e] }
  have hn : 0 < n := by omega
  have eq := fixed (w.repeatPoint hn) ⟨n,hn,w.shift_repeat hn⟩
  have z := congrArg (fun u : Point A => u.word 0) eq
  change (w.repeatPoint hn).word ((p:Int)+0) = (w.repeatPoint hn).word 0 at z
  rw [Int.add_zero,w.symbol hn p hi,← Int.natCast_zero,w.symbol hn 0 hn] at z
  change x.word (i+p) = x.word (i+((0:Nat):Int)) at z
  exact b (by simpa using z.symm)

def Tails (p w : Nat) (x : Point A) :=
  ∀ i : Int, i < -(w:Int) ∨ (w:Int) < i → x.word i = x.word (i+p)

private theorem tails (fixed : ∀ x : Point A, PeriodicPoint x → x.shift p = x) (x : Point A) :
    ∃ w, Tails p w x := by
  have aux (l : List (Fin d)) : ∃ w : Nat, ∀ i, vertex x i ∈ l → Bad p x i →
      -(w:Int) ≤ i ∧ i ≤ w := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons v l ih =>
      obtain ⟨w,h⟩ := ih
      by_cases a : ∃ i, vertex x i = v ∧ Bad p x i
      · obtain ⟨i,rfl,b⟩ := a
        refine ⟨w+i.natAbs+p,?_⟩
        intro j t c
        rcases List.mem_cons.mp t with q|q
        · have := return_limit fixed x b q.symm
          have := return_limit fixed x c q
          omega
        · have := h j q c
          omega
      exact ⟨w,fun i t b => h i ((List.mem_cons.mp t).resolve_left (fun u => a ⟨i,u,b⟩)) b⟩
  obtain ⟨w,h⟩ := aux (List.finRange d)
  exact ⟨w,fun i g => Classical.byContradiction fun c => by
    have := h i (List.mem_finRange _) c
    omega⟩

private theorem determined {w : Nat} {x y : Point A} (hp : 0 < p)
    (b : Tails p w x) (c : Tails p w y)
    (e : ∀ i : Int, -((w+p:Nat):Int) ≤ i → i ≤ ((w+p:Nat):Int) → x.word i = y.word i) :
    x = y := by
  have extend (n : Nat) (i : Int) (l : -((w+p+n:Nat):Int) ≤ i) (r : i ≤ ((w+p+n:Nat):Int)) :
      x.word i = y.word i := by
    induction n generalizing i with
    | zero => exact e i l r
    | succ n ih =>
      by_cases neg : i < -((w+p:Nat):Int)
      · rw [b i (by omega),c i (by omega)]
        exact ih _ (by omega) (by omega)
      by_cases pos : ((w+p:Nat):Int) < i
      · have u : i-p < -(w:Int) ∨ (w:Int) < i-p := by omega
        have q := (b (i-p) u).symm.trans
          ((ih (i-p) (by omega) (by omega)).trans (c (i-p) u))
        rwa [Int.sub_add_cancel] at q
      exact e _ (by omega) (by omega)
  apply Point.ext
  funext i
  exact extend i.natAbs i (by omega) (by omega)

private def base (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => base f n + f n

private theorem before (f : Nat → Nat) {i j : Nat} (h : i < j) : base f i + f i ≤ base f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [base]
    by_cases e : i = j
    · rw [e]; omega
    have := ih (by omega)
    omega

theorem countable_of_finite (a : FinitePeriodic A) : Countable A := by
  obtain ⟨p,hp,h⟩ := common_period a
  let w (x : Point A) := Classical.choose (tails h x)
  let l (r : Nat) := PointSamples.samples A (r+p)
  have sample (x : Point A) : ∃ i : Fin (l (w x)).length, ∀ t : Int,
      -((w x+p:Nat):Int) ≤ t → t ≤ ((w x+p:Nat):Int) → (l (w x))[i].word t = x.word t := by
    obtain ⟨y,m,b⟩ := PointSamples.covers (w x+p) x 0
    obtain ⟨i,rfl⟩ := List.get_of_mem m
    exact ⟨i,by simpa [l] using b⟩
  let i (x : Point A) := Classical.choose (sample x)
  let f (r : Nat) := (l r).length
  refine ⟨fun x => base f (w x) + (i x).val,?_⟩
  intro x y he
  change base f (w x) + (i x).val = base f (w y) + (i y).val at he
  have r : w x = w y := by
    have ux : (i x).val < f (w x) := (i x).isLt
    have uy : (i y).val < f (w y) := (i y).isLt
    by_cases b : w x < w y
    · have := before f b; omega
    by_cases c : w y < w x
    · have := before f c; omega
    omega
  have eq : (i x).val = (i y).val := by have := congrArg (base f) r; omega
  have same : (l (w x))[i x] = (l (w y))[i y] := by
    have aux (a b : Nat) (v : Fin (l a).length) (u : Fin (l b).length) (s : a = b) (t : v.val = u.val) : (l a).get v = (l b).get u := by
      subst b
      rw [Fin.ext t]
    exact aux _ _ _ _ r eq
  have tx : Tails p (w x) x := Classical.choose_spec (tails h x)
  have ty : Tails p (w y) y := Classical.choose_spec (tails h y)
  rw [r] at tx
  apply determined hp tx ty
  intro t lo hi
  have u : (l (w x))[i x].word t = x.word t :=
    Classical.choose_spec (sample x) t (by omega) (by omega)
  rw [same] at u
  exact u.symm.trans (Classical.choose_spec (sample y) t lo hi)

theorem countable_iff (A : Mat d d) : Countable A ↔ FinitePeriodic A :=
  ⟨finite_of_countable,countable_of_finite⟩

theorem countable_decision (h : Countable A ∨ Countable B) :
    test A B = true ↔ Topology.Conjugate A B :=
  test_iff (h.imp finite_of_countable finite_of_countable)

theorem countable_se (h : Countable A ∨ Countable B) :
    Strong A B ↔ ∃ R S k, SE A B R S k :=
  shift_iff (h.imp finite_of_countable finite_of_countable)

theorem countable_range (h : Countable A ∨ Countable B) (U : Iso A B) :
    ∃ F : BlockIso A B, PlaqueAction.canonical F = U.act :=
  every_map (h.imp finite_of_countable finite_of_countable) U

def countableTest (A : RawMatrixDecision.Rect d d) (B : RawMatrixDecision.Rect e e) : Bool :=
  test (Signed.matrix A) (Signed.matrix B)

theorem countable_matrix (M : RawMatrixDecision.Rect d d) (N : RawMatrixDecision.Rect e e)
    (h : Countable (Signed.matrix M) ∨ Countable (Signed.matrix N)) :
    countableTest M N = true ↔ RawMatrixDecision.SSE M N :=
  matrix_iff M N (h.imp finite_of_countable finite_of_countable)

theorem countable_guard (A : Mat d d) : finiteTest A = true ↔ Countable A :=
  (CycleFire.guard (Nat.le_refl d) A).trans (countable_iff A).symm

#print axioms countable_iff
#print axioms countable_decision
#print axioms countable_se
#print axioms countable_matrix
#print axioms countable_range
#print axioms countable_guard
end SFTDimension.CycleFire
