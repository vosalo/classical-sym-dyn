import SFTDimension.DefectGuard
import SFTDimension.TwoWindows

/-!
Finite-orbit shifts have uniformly clustered period defects.
A common period on periodic points implies that two periodic paths through
a given vertex agree. This forces all closed words to follow short cycles.
Defects then have bounded support per point. We pump any excessive gap.
-/
namespace SFTDimension.Defect
open WanderExtra Components OrbitCount PeriodBound TwoWindows
variable {d p : Nat} {A : Mat d d}

private theorem multiple {x : Point A} {a b : Nat} (h : x.shift a = x)
    (div : a ∣ b) : x.shift b = x := by
  obtain ⟨k,rfl⟩ := div
  induction k with
  | zero => simp [shift_zero]
  | succ k ih => rw [Nat.mul_succ,Int.natCast_add,← shift_add,ih,h]

private theorem common (h : FiniteOrbits A) :
    ∃ n : Nat, 0 < n ∧ ∀ x : Point A, PeriodicPoint x → x.shift n = x := by
  have aux (l : List (Point A)) : ∃ n : Nat, 0 < n ∧
      ∀ x ∈ l, PeriodicPoint x → x.shift n = x := by
    induction l with
    | nil => exact ⟨1,by decide,by simp⟩
    | cons x l ih =>
      obtain ⟨n,hn,ok⟩ := ih
      by_cases hx : PeriodicPoint x
      · obtain ⟨m,hm,eq⟩ := hx
        refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|e
        · exact multiple eq (Nat.dvd_mul_left _ _)
        · exact multiple (ok _ e py) (Nat.dvd_mul_right _ _)
      · refine ⟨n,hn,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|e
        · exact (hx py).elim
        · exact ok _ e py
  obtain ⟨l,h⟩ := h
  obtain ⟨n,hn,hn'⟩ := aux l
  refine ⟨n,hn,?_⟩
  intro x hx
  obtain ⟨y,hy,k,rfl⟩ := h x
  obtain ⟨m,hm,e⟩ := hx
  have z := hn' _ hy ⟨m,hm,shift_period e k⟩
  have a := shift_period z (-k)
  rwa [shift_add x k (-k),Int.add_right_neg,shift_zero] at a

private theorem coincide (h : FiniteOrbits A) {x y : Point A} (hx : PeriodicPoint x)
    (hy : PeriodicPoint y) (e : vertex x 0 = vertex y 0) : x = y := by
  obtain ⟨n,hn,s⟩ := common h
  have a := s x hx
  have b := s y hy
  let c (z : Point A) (f : z.shift n = z) (v : vertex z 0 = vertex x 0) :
      Walk A (vertex x 0) (vertex x 0) n :=
    { edge := fun i => z.word i
      start := by simpa using v
      stop := by
        have g : vertex z n = vertex z 0 := by
          simpa [vertex,Point.shift] using congrArg (fun u : Point A => vertex u 0) f
        exact g.trans v
      next := by intro i _; rw [Int.natCast_succ]; exact z.next _ }
  let w := join (c x a rfl) (c y b e.symm)
  have pos : 0 < n+n := by omega
  have fixed := s (w.repeatPoint pos) ⟨_,pos,w.shift_repeat pos⟩
  apply window_eq hn a b
  intro i
  have eq := congrArg (fun u : Point A => u.word i.val) fixed
  change (w.repeatPoint pos).word ((n:Int)+i.val) = (w.repeatPoint pos).word i.val at eq
  rw [← Int.natCast_add,w.symbol pos _ (by omega),w.symbol pos _ (by omega)] at eq
  unfold w at eq
  rw [join_right,join_left _ _ _ i.isLt] at eq
  exact eq.symm

private theorem fin_bound {m n : Nat} (f : Fin m → Fin n) (inj : Function.Injective f) :
    m ≤ n := by
  have aux (l : List (Fin n)) (all : ∀ i, f i ∈ l) : m ≤ l.length := by
    induction m generalizing l with
    | zero => omega
    | succ m ih =>
      have h := ih (fun i => f i.succ)
        (fun _ _ e => Fin.succ_inj.mp (inj e)) (l.erase (f 0))
        (fun i => (List.mem_erase_of_ne (fun e => Fin.succ_ne_zero i (inj e))).mpr (all _))
      rw [List.length_erase_of_mem (all 0)] at h
      have := List.length_pos_of_mem (all 0)
      omega
  simpa using aux (List.finRange n) (fun _ => List.mem_finRange _)

private theorem dupV (x : Point A) (t : Int) :
    ∃ i j : Int, t ≤ i ∧ i < j ∧ j ≤ t+d ∧ vertex x i = vertex x j := by
  let f := fun i : Fin (d+1) => vertex x (t+i.val)
  apply Classical.byContradiction
  intro no
  have inj : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    by_cases h : i.val < j.val
    · exact (no ⟨_,_,by omega,by omega,by omega,eq⟩).elim
    by_cases k : j.val < i.val
    · exact (no ⟨_,_,by omega,by omega,by omega,eq.symm⟩).elim
    omega
  have := fin_bound f inj
  omega

private theorem fixed_p (h : FiniteOrbits A)
    (dv : ∀ i : Nat, 0 < i → i ≤ d → i ∣ p) (x : Point A)
    (px : PeriodicPoint x) : x.shift p = x := by
  obtain ⟨i,j,hi,hij,hj,e⟩ := dupV x 0
  obtain ⟨n,hn,a⟩ := px
  have eq : x.shift i = x.shift j :=
    coincide h ⟨n,hn,shift_period a i⟩ ⟨n,hn,shift_period a j⟩
      (by simpa [vertex,Point.shift] using e)
  apply multiple (a:=(j-i).toNat) _ (dv _ (by omega) (by omega))
  have g := congrArg (fun z : Point A => z.shift (-i)) eq
  simp only [shift_add,Int.add_right_neg,shift_zero] at g
  rw [show ((j-i).toNat:Int) = j + -i by omega]
  exact g.symm

private theorem close_bound (h : FiniteOrbits A)
    (dv : ∀ i : Nat, 0 < i → i ≤ d → i ∣ p) (x : Point A) {i j : Int}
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
  have eq := fixed_p h dv (w.repeatPoint hn) ⟨n,hn,w.shift_repeat hn⟩
  have z := congrArg (fun u : Point A => u.word 0) eq
  change (w.repeatPoint hn).word ((p:Int)+0) = (w.repeatPoint hn).word 0 at z
  rw [Int.add_zero,w.symbol hn p hi,← Int.natCast_zero,w.symbol hn 0 hn] at z
  change x.word (i+p) = x.word (i+((0:Nat):Int)) at z
  exact b (by simpa using z.symm)

private theorem finite_max {α : Type} (P : α → Nat → Prop)
    (mono : ∀ a i j, i ≤ j → P a i → P a j)
    (all : ∀ a, ∃ i, P a i) (l : List α) : ∃ n, ∀ a ∈ l, P a n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a t ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,k⟩ := all a
    refine ⟨n+m,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|e
    · exact mono _ _ _ (by omega) k
    · exact mono _ _ _ (by omega) (h _ e)

private theorem bounded (h : FiniteOrbits A) (dv : ∀ i : Nat, 0 < i → i ≤ d → i ∣ p) :
    ∃ n, Narrow A p n := by
  have one (x : Point A) : ∃ n : Nat, ∀ i j, Bad p x i → Bad p x j → j-i ≤ (n:Int) := by
    let P (v : Fin d) (n : Nat) := ∀ i, Bad p x i → vertex x i = v →
      -(n:Int) ≤ i ∧ i ≤ (n:Int)
    have all (v : Fin d) : ∃ n, P v n := by
      by_cases occ : ∃ i, Bad p x i ∧ vertex x i = v
      · obtain ⟨i,b,rfl⟩ := occ
        refine ⟨i.natAbs+p,?_⟩
        intro j c e
        have := close_bound h dv x b e.symm
        have := close_bound h dv x c e
        omega
      exact ⟨0,fun i b e => (occ ⟨i,b,e⟩).elim⟩
    obtain ⟨n,u⟩ := finite_max P (by
      intro a i j ij g t bt et
      have := g t bt et
      omega) all (List.finRange d)
    refine ⟨n+n,?_⟩
    intro i j bi bj
    have := u _ (List.mem_finRange _) i bi rfl
    have := u _ (List.mem_finRange _) j bj rfl
    omega
  obtain ⟨l,hl⟩ := h
  obtain ⟨n,ok⟩ := finite_max
    (fun x : Point A => fun n : Nat => ∀ i j, Bad p x i → Bad p x j → j-i ≤ (n:Int))
    (by intro x i j le g u v a b; have := g u v a b; omega) one l
  refine ⟨n,?_⟩
  intro x i j bi bj
  obtain ⟨y,e,k,rfl⟩ := hl x
  have aux (t : Int) (b : Bad p x t) : Bad p (x.shift k) (t-k) := by
    simp only [Bad,Point.shift,show k+(t-k) = t by omega,show k+(t-k+p) = t+p by omega]
    exact b
  have := ok _ e _ _ (aux i bi) (aux j bj)
  omega

/-- Duplicate a closed segment strictly separating two defects. -/
private theorem pump (x : Point A) {i j : Int} (bi : Bad p x i) (bj : Bad p x j)
    (gap : (p:Int) + d < j-i) :
    ∃ (y : Point A) (k : Int), j < k ∧ Bad p y i ∧ Bad p y k := by
  obtain ⟨u,v,lo,lt,hi,eq⟩ := dupV x (i+p+1)
  let y : Point A := {
    word t := if t < v then x.word t else x.word (t-(v-u))
    next t := by
      by_cases a : t+1 < v
      · rw [if_pos (by omega),if_pos a,x.next]
      by_cases b : t < v
      · rw [if_pos b,if_neg a,x.next,show t+1=v by omega,show v-(v-u)=u by omega]
        exact eq.symm
      rw [if_neg b,if_neg a,x.next,show t-(v-u)+1 = t+1-(v-u) by omega] }
  refine ⟨y,j+(v-u),by omega,?_,?_⟩
  · change y.word i ≠ y.word (i+p)
    unfold y
    simp only [if_pos (show i < v by omega),if_pos (show i+p < v by omega)]
    exact bi
  · change y.word (j+(v-u)) ≠ y.word (j+(v-u)+p)
    unfold y
    simp only [if_neg (show ¬ j+(v-u)<v by omega),if_neg (show ¬ j+(v-u)+p<v by omega),
      show j+(v-u)-(v-u)=j by omega, show j+(v-u)+p-(v-u)=j+p by omega]
    exact bj

theorem narrow_of_finite (h : FiniteOrbits A) (hp : 0 < p)
    (dv : ∀ i : Nat, 0 < i → i ≤ d → i ∣ p) : Narrow A p (p+d) := by
  obtain ⟨n,hn⟩ := bounded h dv
  induction n with
  | zero =>
    intro x i j bi bj
    have := hn x i j bi bj
    omega
  | succ n ih =>
    by_cases small : n < p+d
    · intro x i j bi bj
      have := hn x i j bi bj
      omega
    apply ih
    intro x i j bi bj
    by_cases le : j-i ≤ (n:Int)
    · exact le
    obtain ⟨y,k,b,u,v⟩ := pump x bi bj (by omega)
    have := hn y i k u v
    omega

#print axioms narrow_of_finite
end SFTDimension.Defect
