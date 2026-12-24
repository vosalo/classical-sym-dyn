import SFTDimension.LocalCost
/-!
A finite difference argument for the cost. A sum of local contributions
depending only on which labels have been retained has a binomial expansion
if its value depends only on the number retained. The labels of a term may
repeat, and one label may control copies at many different vertex pairs.
-/

namespace SFTDimension.Signed
open LocalCost

abbrev Test := Nat → Bool
abbrev Terms := List (List Nat × Nat)

def weight (p : Test) (t : List Nat × Nat) := if t.1.all p then t.2 else 0
def read (ts : Terms) (p : Test) := (ts.map (weight p)).sum

def eraseLabel (a : Nat) (ts : Terms) : Terms :=
  (ts.filter fun t => t.1.contains a).map fun t => (t.1.filter (· != a), t.2)

theorem read_next (a : Nat) (ts : Terms) (p : Test) (hp : p a = false) :
    read ts (fun i => decide (i = a) || p i) = read ts p + read (eraseLabel a ts) p := by
  induction ts with
  | nil => simp [read,eraseLabel]
  | cons t ts ih =>
    have e : t.1.all (fun i => decide (i = a) || p i) = (t.1.filter (· != a)).all p := by
      rw [Bool.eq_iff_iff]; simp only [ List.all_eq_true, List.mem_filter, bne_iff_ne,
        Bool.or_eq_true, decide_eq_true_eq]
      grind
    by_cases h : a ∈ t.1
    · have z : t.1.all p = false := Bool.eq_false_iff.mpr fun g =>
        by have := List.all_eq_true.mp g a h; simp_all
      simp only [read,eraseLabel,List.map_cons,List.sum_cons,List.filter_cons,
        List.contains_iff_mem.mpr h, ↓reduceIte,weight,e,z,Bool.false_eq_true] at *
      omega
    · have z : (t.1.filter (· != a)) = t.1 := by
        apply List.filter_eq_self.mpr
        exact fun i hi => bne_iff_ne.mpr (by rintro rfl; contradiction)
      have hz : t.1.contains a = false := Bool.eq_false_iff.mpr (h ∘ List.contains_iff_mem.mp)
      simp only [read,eraseLabel,List.map_cons,List.sum_cons,List.filter_cons,
        hz, Bool.false_eq_true, ↓reduceIte,weight,e,z,Bool.false_eq_true] at *
      omega

def series (c : Nat → Int) (n : Int) : Nat → Nat → Int
  | _, 0 => 0
  | s, d+1 => c s * binom n s + series c n (s+1) d

private theorem series_step (c : Nat → Int) (n : Int) (s d : Nat) :
    series c (n+1) (s+1) d =
      series c n (s+1) d + series (fun i => c (i+1)) n s d := by
  induction d generalizing s with
  | zero => simp [series]
  | succ d ih =>
    simp only [series, binom_step, Int.mul_add,ih]
    omega

private theorem series_zero (c : Nat → Int) (s d : Nat) :
    series c 0 (s+1) d = 0 := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => simp [series, binom,fall,ih]

theorem series_congr {j d x y : Nat} (h : j * fact d ∣ x - y) (hy : y ≤ x)
    (c : Nat → Int) (s k : Nat) (hk : s + k ≤ d+1) :
    (j : Int) ∣ series c x s k - series c y s k := by
  induction k generalizing s with
  | zero => simp [series]
  | succ k ih =>
    have h' := Int.ofNat_dvd.mpr h
    rw [Int.natCast_sub hy] at h'
    have h'' := Int.dvd_mul_of_dvd_right (b := c s) (binom_congr (k := s) (by omega) h')
    rw [Int.mul_sub] at h''
    rw [series,series,show ∀ a b c e : Int, a+b-(c+e)=a-c+(b-e) by intros; omega]
    exact Int.dvd_add h'' (ih _ (by omega))

theorem newton (d : Nat) (ts : Terms) (N : Nat) (f : Nat → Nat)
    (small : ∀ t ∈ ts, t.1.length ≤ d)
    (model : ∀ p : Test, f ((List.range N).filter p).length = read ts p) :
    ∃ c, ∀ n ≤ N, (f n : Int) = series c n 0 (d+1) := by
  have someTest (m k : Nat) (hk : k ≤ m) :
      ((List.range m).filter (fun i => decide (i < k))).length = k := by
    induction m with
    | zero => simp; omega
    | succ m ih =>
      by_cases h : k = m+1
      · rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (by
          have := List.mem_range.mp hx; omega)), List.length_range, h]
      rw [List.range_succ,List.filter_append, List.filter_cons, if_neg (by simp; omega),
        List.filter_nil,List.append_nil,ih (by omega)]
  induction d generalizing ts N f with
  | zero =>
    refine ⟨fun _ => f 0, fun n hn => ?_⟩
    simp [series,binom,fall,fact]
    have eq (k : Nat) (hk : k ≤ N) : f k = (ts.map Prod.snd).sum := by
      have e := model (fun i => decide (i < k))
      rw [someTest _ _ hk] at e
      rw [e,read]
      exact congrArg List.sum (List.map_congr_left fun t ht => by
        have h := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (small t ht))
        simp [weight,h])
    rw [eq n hn,eq 0 (by omega)]
  | succ d ih =>
    cases N with
    | zero =>
      refine ⟨fun _ => f 0, fun n hn => ?_⟩
      rw [show n=0 by omega,series,Int.natCast_zero,series_zero]
      simp [binom,fall,fact]
    | succ N =>
      let g := fun k => f (k+1) - f k
      have step (p : Test) (hp : p N = false) :
          f (((List.range N).filter p).length+1) =
            f ((List.range N).filter p).length + read (eraseLabel N ts) p := by
        have a := model p
        have b := model (fun i => decide (i=N) || p i)
        have u : (List.range N).filter (fun i => decide (i=N) || p i) =
            (List.range N).filter p := by
          apply List.filter_congr
          intro i hi
          have l := List.mem_range.mp hi
          simp [Nat.ne_of_lt l]
        rw [read_next _ _ _ hp,← a] at b
        simpa [List.range_succ,List.filter_append,u,hp] using b
      have lower : ∀ t ∈ eraseLabel N ts, t.1.length ≤ d := by
        intro t ht
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
        obtain ⟨hts,hm⟩ := List.mem_filter.mp hs
        have lt : (s.1.filter (· != N)).length < s.1.length := by
          apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
          intro eq
          have e := (List.filter_sublist (p := (· != N)) (l := s.1)).eq_of_length eq
          have h : N ∈ s.1.filter (· != N) := e.symm ▸ (List.contains_iff_mem.mp hm)
          simp at h
        have := small _ hts
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt this)
      have reprG (p : Test) : g ((List.range N).filter p).length = read (eraseLabel N ts) p := by
        let q := fun i => if i = N then false else p i
        have r := step q (by simp [q])
        have u : (List.range N).filter q = (List.range N).filter p := by
          apply List.filter_congr
          intro i hi
          have l := List.mem_range.mp hi
          simp [q,Nat.ne_of_lt l]
        rw [u] at r
        unfold g
        rw [r,Nat.add_sub_cancel_left,read,read]
        apply congrArg List.sum
        apply List.map_congr_left
        intro t ht
        obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
        have eq : (s.1.filter (· != N)).all q = (s.1.filter (· != N)).all p := by
          rw [Bool.eq_iff_iff]; simp only [List.all_eq_true,List.mem_filter,bne_iff_ne,q]
          grind
        simp [weight,eq]
      obtain ⟨b,hb⟩ := ih _ _ _ lower reprG
      let c : Nat → Int := fun i => if i=0 then f 0 else b (i-1)
      refine ⟨c,fun n hn => ?_⟩
      induction n with
      | zero =>
        rw [series,Int.natCast_zero,series_zero]
        simp [c,binom,fall,fact]
      | succ n ih =>
        have r := step (fun i => decide (i<n)) (by simp; omega)
        rw [someTest _ _ (by omega)] at r
        have e : f (n+1) = f n + g n := by unfold g; omega
        have r' := ih (by omega)
        rw [series] at r'
        rw [e,Int.natCast_add,r',hb _ (by omega),Int.natCast_succ,series.eq_2 c (↑n + 1) 0 (d+1),series_step]
        simp only [show (fun i => c (i+1)) = b by funext i; simp [c],binom,fall,fact,
          Int.natCast_one,Int.ediv_one,Int.mul_one]
        omega

end SFTDimension.Signed
