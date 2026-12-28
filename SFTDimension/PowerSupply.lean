import SFTDimension.PowerPivot

/-! A short parameterization of all signed divisors of D^j. -/
namespace SFTDimension.PowerPivot

def Atom (p : Nat) := 2 ≤ p ∧ ∀ a : Nat, a ∣ p → a = 1 ∨ a = p

def product : List Nat → Nat
  | [] => 1
  | p :: ps => p * product ps

theorem atoms (D : Nat) (h : 0 < D) :
    ∃ ps, product ps = D ∧ ∀ p ∈ ps, Atom p := by
  induction D using Nat.strongRecOn with
  | ind D ih =>
    by_cases one : D = 1
    · exact ⟨[],one.symm,by simp⟩
    by_cases irr : Atom D
    · exact ⟨[D],by simp [product],by simpa⟩
    have split : ∃ a : Nat, a ∣ D ∧ a ≠ 1 ∧ a ≠ D := by
      apply Classical.byContradiction
      intro no
      exact irr ⟨by omega,fun a ha => by
        by_cases e : a = 1
        · exact .inl e
        · exact .inr (Classical.byContradiction fun ne => no ⟨a,ha,e,ne⟩)⟩
    obtain ⟨a,ha,na,nda⟩ := split
    have pa := Nat.pos_of_dvd_of_pos ha h
    have la := Nat.le_of_dvd h ha
    obtain ⟨b,hb⟩ := ha
    have pb : 0 < b := Nat.pos_of_dvd_of_pos ⟨a,by rw [hb,Nat.mul_comm]⟩ h
    have lb : b < D := by
      have := Nat.mul_lt_mul_of_pos_right (show 1 < a by omega) pb
      rwa [Nat.one_mul,←hb] at this
    obtain ⟨u,eu,mu⟩ := ih a (by omega) pa
    obtain ⟨v,ev,mv⟩ := ih b lb pb
    have app (x y : List Nat) : product (x++y) = product x * product y := by
      induction x with
      | nil => simp [product]
      | cons _ _ i => simp [product,i,Nat.mul_assoc]
    refine ⟨u++v,by rw [app,eu,ev,hb],?_⟩
    intro p hp
    exact (List.mem_append.mp hp).elim (mu p) (mv p)

theorem short {ps : List Nat} (h : ∀ p ∈ ps, Atom p) :
    2^ps.length ≤ product ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm,product]
    exact Nat.mul_le_mul (h p (List.mem_cons_self ..)).1
      (ih fun a m => h a (List.mem_cons_of_mem _ m))

def test (p : Nat) := decide (2 ≤ p) && (List.range (p+1)).all fun a => decide (a ∣ p → a = 1 ∨ a = p)

theorem test_iff (p : Nat) : test p = true ↔ Atom p := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨fun ⟨a,b⟩ => ⟨a,fun i d => b i (List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) d))) d⟩,
    fun ⟨a,b⟩ => ⟨a,fun i _ => b i⟩⟩

def lists (D : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => [] :: (List.range (D+1)).flatMap fun p => (lists D k).map (p :: ·)

theorem mem_lists {D k : Nat} {ps : List Nat} (l : ps.length ≤ k)
    (b : ∀ p ∈ ps, p ≤ D) : ps ∈ lists D k := by
  induction k generalizing ps with
  | zero => simp at l; simp [lists,l]
  | succ k ih =>
    cases ps with
    | nil => simp [lists]
    | cons p ps =>
      simp only [List.length_cons] at l
      rw [lists]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,List.mem_range.mpr
        (Nat.lt_succ_of_le (b p (List.mem_cons_self ..))),List.mem_map.mpr
        ⟨ps,ih (by omega) (fun a m => b a (List.mem_cons_of_mem _ m)),rfl⟩⟩)

def powers (j : Nat) : List Nat → List Nat
  | [] => [1]
  | p::ps => (List.range (j+1)).flatMap fun e => (powers j ps).map (p^e * ·)

theorem power_atom {p : Nat} (a : Atom p) {j x : Nat} (d : x ∣ p^j) :
    ∃ e ≤ j, p^e = x := by
  induction j generalizing x with
  | zero => exact ⟨0,Nat.le_refl _,(Nat.eq_one_of_dvd_one d).symm⟩
  | succ j ih =>
    rw [Nat.pow_succ] at d
    obtain ⟨y,z,u,v,rfl⟩ := Nat.dvd_mul.mp d
    obtain ⟨e,he,rfl⟩ := ih u
    rcases a.2 z v with rfl|rfl
    · exact ⟨e,by omega,by simp⟩
    · exact ⟨e+1,by omega,Nat.pow_succ ..⟩

theorem power_mem {ps : List Nat} (a : ∀ p ∈ ps, Atom p) {j x : Nat}
    (d : x ∣ (product ps)^j) : x ∈ powers j ps := by
  induction ps generalizing x with
  | nil => simpa [powers] using (show x=1 from Nat.eq_one_of_dvd_one (by simpa [product] using d))
  | cons p ps ih =>
    rw [product,Nat.mul_pow] at d
    obtain ⟨y,z,u,v,rfl⟩ := Nat.dvd_mul.mp d
    obtain ⟨e,he,rfl⟩ := power_atom (a p (List.mem_cons_self ..)) u
    rw [powers]
    exact List.mem_flatMap.mpr ⟨e,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨z,ih (fun t m => a t (List.mem_cons_of_mem _ m)) v,rfl⟩⟩

def bank (D j : Nat) :=
  ((lists D D.log2).filter fun ps => decide (product ps = D) && ps.all test).flatMap
    fun ps => (powers j ps).flatMap fun (x : Nat) => [(x:Int),-(x:Int)]

def supply (D j : Nat) (h : 0 < D) : Supply (D:Int) j where
  pos := by omega
  values := bank D j
  cover x hx := by
    obtain ⟨ps,eq,a⟩ := atoms D h
    have b : ∀ p ∈ ps, p ≤ D := by
      intro p m
      have aux (l : List Nat) (u : p ∈ l) : p ∣ product l := by
        induction l with
        | nil => contradiction
        | cons z zs ih =>
          rw [product]
          rcases List.mem_cons.mp u with rfl|v
          · exact Nat.dvd_mul_right .. 
          · exact Nat.dvd_trans (ih v) (Nat.dvd_mul_left ..)
      exact Nat.le_of_dvd h (eq ▸ aux ps m)
    have len := (Nat.le_log2 (Nat.ne_of_gt h)).mpr (eq ▸ short a : 2^ps.length ≤ D)
    have t : ps.all test = true := List.all_eq_true.mpr fun p m => (test_iff p).mpr (a p m)
    have div := Int.natAbs_dvd_natAbs.mpr hx
    rw [Int.natAbs_pow,Int.natAbs_natCast,←eq] at div
    refine List.mem_flatMap.mpr ⟨ps,List.mem_filter.mpr ⟨mem_lists len b,by simp [eq,t]⟩,
      List.mem_flatMap.mpr ⟨_,power_mem a div,?_⟩⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact Int.natAbs_eq x

def build (D j : Nat) (h : 0 < D) {n : Nat} (xs : List (Vec n)) (t : Thick ((D:Int)^j) xs) :=
  basis (supply D j h) xs t

#print axioms build
#print axioms supply
end SFTDimension.PowerPivot
