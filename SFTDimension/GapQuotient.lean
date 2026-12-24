import SFTDimension.BitScan

/-!
An explicit diagonal form for the simultaneous sign subgroup on absent
periods. Each nonempty family sharing a last free ancestor contributes
one pivot whose cyclic modulus is halved. The other moduli are unchanged.
All choices use the cutoff, not an enumeration of sign assignments.
-/
namespace SFTDimension.GapQuotient

abbrev Counts := Nat → Nat
abbrev Row := Nat → Int

def gap (a : Counts) (n : Nat) : Prop := 2 ≤ n ∧ a n = 0

/-- Zero means there was never an available sign. -/
def owner (a : Counts) (n : Nat) : Nat :=
  if n = 0 then 0
  else if n % 2 = 0 then
    if 2 ≤ a (n/2) then n/2 else owner a (n/2)
  else 0
termination_by n
decreasing_by omega

variable {a : Counts} {n i j N : Nat}

theorem even (h : owner a n ≠ 0) : n % 2 = 0 := by
  by_cases he : n % 2 = 0
  · exact he
  · rw [owner, if_neg (by omega), if_neg he] at h; contradiction

theorem chain {n : Nat} (h : owner a n ≠ 0) : ∃ k, n = 2^k * owner a n := by
  have he := even h
  have hn : n ≠ 0 := by intro e; subst n; simp [owner] at h
  rw [owner,if_neg hn,if_pos he] at h ⊢
  split at h
  next hf => rw [if_pos hf]; exact ⟨1,by omega⟩
  next hf =>
    rw [if_neg hf]
    obtain ⟨k,hk⟩ := chain h
    exact ⟨k+1,by rw [Nat.pow_succ',Nat.mul_assoc,← hk]; omega⟩
termination_by n
decreasing_by omega

theorem divides (hi : owner a i ≠ 0) (e : owner a i = owner a n) (le : i ≤ n) : i ∣ n := by
  obtain ⟨k,hk⟩ := chain hi
  obtain ⟨l,hl⟩ := chain (show owner a n ≠ 0 by rwa [← e])
  rw [← e] at hl
  have kl : k ≤ l := by
    apply Nat.le_of_not_gt
    intro lt
    have := (Nat.mul_lt_mul_right (show 0 < owner a i by omega)).mpr
      (Nat.pow_lt_pow_right (show 1 < 2 by omega) lt)
    omega
  exact hk.symm ▸ hl.symm ▸ Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 kl) (owner a i)

def seek (a : Counts) (key : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let j := seek a key k
    if j ≠ 0 then j
    else if 2 ≤ k+1 ∧ a (k+1) = 0 ∧ owner a (k+1) = key then k+1 else 0

def pivot (a : Counts) (N n : Nat) := seek a (owner a n) N

theorem seek_spec (a : Counts) (key N : Nat) :
    let j := seek a key N
    (j = 0 ∨ (gap a j ∧ j ≤ N ∧ owner a j = key)) ∧
    ∀ i, gap a i → i ≤ N → owner a i = key → j ≠ 0 ∧ j ≤ i := by
  induction N with
  | zero => exact ⟨Or.inl rfl,fun i gi bi _ => by have := gi.1; omega⟩
  | succ k ih =>
    simp only [seek]
    by_cases h : seek a key k ≠ 0
    · simp only [if_pos h]
      obtain ⟨g,b,e⟩ := ih.1.resolve_left h
      refine ⟨Or.inr ⟨g,by omega,e⟩,fun i gi bi ei => ?_⟩
      by_cases le : i ≤ k
      · exact ih.2 i gi le ei
      · exact ⟨h,by omega⟩
    · simp only [if_neg h]
      split
      next hs =>
        refine ⟨Or.inr ⟨⟨hs.1,hs.2.1⟩,Nat.le_refl _,hs.2.2⟩,fun i gi bi ei => ?_⟩
        have : ¬ i ≤ k := fun le => h (ih.2 i gi le ei).1
        omega
      next hs =>
        refine ⟨Or.inl rfl,fun i gi bi ei => ?_⟩
        have : ¬ i ≤ k := fun le => h (ih.2 i gi le ei).1
        have : i = k+1 := by omega
        subst i
        exact (hs ⟨gi.1,gi.2,ei⟩).elim

theorem pivot_spec (g : gap a n) (hn : n ≤ N) (h : owner a n ≠ 0) :
    let j := pivot a N n
    gap a j ∧ j ≤ n ∧ owner a j = owner a n ∧ j ∣ n ∧ j % 2 = 0 := by
  have s := seek_spec a (owner a n) N
  obtain ⟨pos,le⟩ := s.2 n g hn rfl
  obtain ⟨G,_,e⟩ := s.1.resolve_left pos
  have hj : owner a (seek a (owner a n) N) ≠ 0 := by rwa [e]
  exact ⟨G,le,e,divides hj e le,even hj⟩


/-- The effective signs are the outgoing parities at free positions. -/
def outgoing (s : Nat → Bool) (i : Nat) := if i = 0 then false else carry s i ^^ s i

theorem read_sign (a : Counts) (s : Nat → Bool) (legal : ∀ i, s i = true → 2 ≤ a i)
    (n : Nat) : carry s n = outgoing s (owner a n) := by
  rw [owner,carry]
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn]; rfl
  rw [if_neg hn,if_neg hn]
  by_cases he : n%2 = 0
  · rw [if_pos he, if_pos he]
    by_cases h : 2 ≤ a (n/2)
    · rw [if_pos h, outgoing, if_neg (by omega)]
    · have off : s (n/2) = false := Bool.eq_false_iff.mpr (fun e => h (legal _ e))
      rw [if_neg h,off,Bool.xor_false,read_sign a s legal (n/2)]
  · rw [if_neg he,if_neg he]; rfl
termination_by n
decreasing_by omega

def recover (a : Counts) (b : Nat → Bool) (i : Nat) :=
  if 2 ≤ a i then b (owner a i) ^^ b i else false

theorem recover_legal (a : Counts) (b : Nat → Bool) (i : Nat) :
    recover a b i = true → 2 ≤ a i := by
  unfold recover
  split
  · intro; assumption
  · simp

theorem carry_recover (a : Counts) (b : Nat → Bool) (h : b 0 = false)
    (n : Nat) : carry (recover a b) n = b (owner a n) := by
  rw [owner,carry]
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn,h]
  rw [if_neg hn,if_neg hn]
  by_cases he : n%2 = 0
  · rw [if_pos he,if_pos he,carry_recover a b h (n/2),recover]
    split
    · cases b (owner a (n/2)) <;> cases b (n/2) <;> rfl
    · simp
  · rw [if_neg he,if_neg he,h]
termination_by n
decreasing_by omega

theorem independent (a c : Counts) :
    Feasible a c ↔ ∃ b : Nat → Bool, b 0 = false ∧
        ∀ n, gap a n → c n = offset n (b (owner a n)) := by
  constructor
  · rintro ⟨s,h,e⟩
    exact ⟨outgoing s,rfl,fun n g => (e n g.1 g.2).trans (congrArg _ (read_sign a s h n))⟩
  · rintro ⟨b,h,e⟩
    refine ⟨recover a b, recover_legal a b,fun n hn miss => ?_⟩
    rw [carry_recover a b h]
    exact e n ⟨hn,miss⟩


/-- The diagonal moduli, on the coordinates indexed by missing periods. -/
def modulus (a : Counts) (N n : Nat) :=
  if owner a n = 0 then n else if pivot a N n = n then n/2 else n

def correction (a : Counts) (N : Nat) (x : Row) (n : Nat) : Int :=
  if owner a n = 0 then 0 else
    if pivot a N n = n then 0 else (↑(n / pivot a N n) : Int) * x (pivot a N n)

def shear (a : Counts) (N : Nat) (x : Row) : Row := fun n => x n - correction a N x n
def unshear (a : Counts) (N : Nat) (x : Row) : Row := fun n => x n + correction a N x n

def code (a : Counts) (N : Nat) (x : Row) : Row :=
  fun n => shear a N x n % (modulus a N n : Int)

def Same (a : Counts) (N : Nat) (x y : Row) : Prop :=
  ∀ n, gap a n → n ≤ N → code a N x n = code a N y n

theorem pivot_self (g : gap a n) (hn : n ≤ N) (h : owner a n ≠ 0) :
    pivot a N (pivot a N n) = pivot a N n := by
  have e := (pivot_spec g hn h).2.2.1
  unfold pivot at e ⊢
  rw [e]

theorem untriangular (g : gap a n) (hn : n ≤ N) (x : Row) :
    shear a N (unshear a N x) n = x n := by
  by_cases h : owner a n = 0
  · simp [shear,unshear,correction,h]
  have z : correction a N x (pivot a N n) = 0 := by
    simp [correction,pivot_self g hn h]
  have p : unshear a N x (pivot a N n) = x (pivot a N n) := by
    simp [unshear,z]
  have eq : correction a N (unshear a N x) n = correction a N x n := by
    unfold correction
    rw [p]
  rw [shear,eq,unshear,Int.add_sub_cancel]

/-- Every ambient class has a preimage. This says nothing about
the set of classes attained by dimension automorphisms. -/
theorem onto (a : Counts) (N : Nat) (y : Row) :
    ∃ x, ∀ n, gap a n → n ≤ N → code a N x n = y n % (modulus a N n : Int) :=
  ⟨unshear a N y, fun _ g hn => by rw [code,untriangular g hn]⟩

theorem shear_sub (a : Counts) (N : Nat) (x y : Row) (n : Nat) :
    shear a N (fun i => x i - y i) n = shear a N x n - shear a N y n := by
  simp only [shear,correction]
  split
  · omega
  · split
    · omega
    · rw [Int.mul_sub]; omega

theorem difference (a : Counts) (N : Nat) (x y : Row) :
    Same a N x y ↔
      ∀ n, gap a n → n ≤ N → code a N (fun i => x i - y i) n = 0 := by
  simp only [Same,code,shear_sub,← Int.emod_eq_emod_iff_emod_sub_eq_zero]

def Allowed (a : Counts) (N : Nat) (x : Row) : Prop :=
  ∃ b : Nat → Bool, b 0 = false ∧ ∀ n, gap a n → n ≤ N →
    x n % (n : Int) = ↑(offset n (b (owner a n)))


theorem half (e : i%2 = 0) (h : 2 ≤ i) (x : Int) :
    x % (↑(i/2) : Int) = 0 ↔
      x % (i : Int) = 0 ∨ x % (i : Int) = ↑(i/2) := by
  have pos : 0 < (↑(i/2) : Int) := by omega
  have eq : (i : Int) = (↑(i/2) : Int) + ↑(i/2) := by omega
  have dvd : (↑(i/2) : Int) ∣ (i : Int) := ⟨2,by omega⟩
  have m := Int.emod_emod_of_dvd x dvd
  rw [← m]
  have l := Int.emod_nonneg x (show (i:Int) ≠ 0 by omega)
  have u := Int.emod_lt_of_pos x (show 0 < (i:Int) by omega)
  by_cases lt : x % (i:Int) < ↑(i/2)
  · rw [Int.emod_eq_of_lt l lt]; omega
  · have s : (x % (i:Int)) % (↑(i/2):Int) = x % (i:Int) - ↑(i/2) := by
      conv => lhs; lhs; rw [← Int.sub_add_cancel (x % (i:Int)) (↑(i/2):Int)]
      rw [Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
    rw [s]; omega

theorem scale (_hi : 2 ≤ i) (e : i%2 = 0) (dvd : i ∣ n) (x : Int) (b : Bool)
    (hx : x % (i:Int) = ↑(offset i b)) :
    ((↑(n/i):Int)*x) % (n:Int) = ↑(offset n b) := by
  have eq := Nat.div_mul_cancel dvd
  generalize hq : n/i = q at *
  subst n
  by_cases z : q = 0
  · subst q; simp [offset]
  rw [Int.natCast_mul,Int.mul_emod_mul_of_pos _ _ (by omega),hx]
  cases b
  · simp [offset]
  · have e' : i/2*2 = i := by omega
    have eq : q * (i/2) = q*i/2 := by
      have eq : q*(i/2)*2 = q*i := by rw [Nat.mul_assoc,e']
      omega
    change (↑q : Int) * ↑(i/2) = ↑(q*i/2)
    rw [← Int.natCast_mul,eq]


theorem kernel (a : Counts) (N : Nat) (x : Row) :
    (∀ n, gap a n → n ≤ N → code a N x n = 0) ↔ Allowed a N x := by
  constructor
  · intro pass
    let b : Nat → Bool := fun k =>
      if k = 0 then false else decide (x (seek a k N) % (seek a k N : Int) ≠ 0)
    refine ⟨b,rfl,fun n g hn => ?_⟩
    by_cases h : owner a n = 0
    · simpa [code,shear,modulus,correction,h,b,offset] using pass n g hn
    obtain ⟨gj,le,e,dvd,ev⟩ := pivot_spec g hn h
    have ne : owner a (pivot a N n) ≠ 0 := by rwa [e]
    have t := pass _ gj (Nat.le_trans le hn)
    rw [code,shear,modulus,correction, if_neg ne,if_pos (pivot_self g hn h),
        Int.sub_zero,if_neg ne,if_pos (pivot_self g hn h),half ev gj.1] at t
    have pivotval : x (pivot a N n) % (pivot a N n:Int) =
        ↑(offset (pivot a N n) (b (owner a n))) := by
      unfold b
      rw [if_neg h]
      unfold pivot at *
      rcases t with ht|ht
      · simp [ht,offset]
      · have : 0 < (↑(seek a (owner a n) N/2):Int) := by have := gj.1; omega
        rw [ht,decide_eq_true (show (↑(seek a (owner a n) N/2):Int) ≠ 0 by omega)]; rfl
    by_cases eq : pivot a N n = n
    · rwa [eq] at pivotval
    · have hq := pass n g hn
      rw [code,shear,modulus,correction,if_neg h,if_neg eq,if_neg h,if_neg eq,
          ← Int.emod_eq_emod_iff_emod_sub_eq_zero] at hq
      exact hq.trans (scale gj.1 ev dvd _ _ pivotval)
  · rintro ⟨b,b0,agree⟩ n g hn
    have en := agree n g hn
    by_cases h : owner a n = 0
    · simpa [code,shear,modulus,correction,h,b0,offset] using en
    obtain ⟨gj,le,e,dvd,ev⟩ := pivot_spec g hn h
    simp only [code,modulus,shear,correction,if_neg h]
    split
    · rw [Int.sub_zero,half (even h) g.1,en]
      cases b (owner a n) <;> simp [offset]
    · have ej := agree _ gj (Nat.le_trans le hn)
      rw [e] at ej
      rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,scale gj.1 ev dvd _ _ ej,en]

theorem quotient (a : Counts) (N : Nat) (x y : Row) :
    Same a N x y ↔ Allowed a N (fun i => x i - y i) :=
  (difference a N x y).trans (kernel a N _)


/-- Arbitrary signed input, reduced to the canonical representatives
expected by the original simultaneous check. -/
def digits (x : Row) (i : Nat) := (x i % (i : Int)).toNat

theorem digits_spec (x : Row) (hi : 2 ≤ i) :
    (↑(digits x i) : Int) = x i % (i:Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem test (a : Counts) (N : Nat) (x : Row) (cut : Cutoff a N) :
    BitScan.run (BitScan.encode a (digits x)) N = true ↔
      ∀ i, gap a i → i ≤ N → code a N x i = 0 := by
  rw [BitScan.run_correct,check_iff _ _ _ cut,independent,kernel]
  constructor
  · rintro ⟨b,h,e⟩
    refine ⟨b,h,fun i g _ => ?_⟩
    rw [← digits_spec x g.1,e i g]
  · rintro ⟨b,h,e⟩
    refine ⟨b,h,fun i g => ?_⟩
    have le : i ≤ N := Nat.le_of_not_gt (fun hl => (Nat.ne_of_gt (cut i hl)) g.2)
    apply Int.natCast_inj.mp
    rw [digits_spec x g.1,e i g le]

variable {d : Nat} {A : Mat d d}

/-- Two actual dimension automorphisms have the same reduced code
exactly when their quotient passes the simultaneous periodic test.
The character laws are explicit data of Characters. -/
def row (χ : Characters A) (U : Iso A A) : Row := fun i => ↑(χ.val U i)

theorem congruent (χ : Characters A) (U V : Iso A A) (cut : Cutoff a N) :
    Same a N (row χ U) (row χ V) ↔ Admissible a χ (remove U V) := by
  rw [quotient,Admissible,independent]
  have sub (n) (hn : 2 ≤ n) :
      (row χ U n - row χ V n) % (n : Int) = ↑(χ.val (remove U V) n) := by
    have h := χ.bound V n hn
    rw [row,row,χ.sub U V n hn,Int.natCast_emod,Int.natCast_sub (by omega),Int.natCast_add]
    rw [show (↑(χ.val U n) : Int) + ↑n - ↑(χ.val V n) =
        ↑(χ.val U n) - ↑(χ.val V n) + ↑n by omega, Int.add_emod_right]
  constructor
  · rintro ⟨b,h,e⟩
    refine ⟨b,h,fun i g => ?_⟩
    have le : i ≤ N := Nat.le_of_not_gt (fun hl => (Nat.ne_of_gt (cut i hl)) g.2)
    exact Int.natCast_inj.mp ((sub i g.1).symm.trans (e i g le))
  · rintro ⟨b,h,e⟩
    exact ⟨b,h,fun i g _ => (sub i g.1).trans (congrArg _ (e i g))⟩

/-- Boyle 4.1 in the path model. The forward implication requires
factorization, and the converse needs the kernel and leader lifting
hypotheses from Range. None is inferred from primitivity here. -/
theorem cosets (χ : Characters A) (U V : Iso A A) (cut : Cutoff a N)
    (fact : Factorization a χ) (ker : KernelLifts χ N) (leaders : Leaders a χ N) :
    Same a N (row χ U) (row χ V) ↔ InImage (remove U V) :=
  (congruent χ U V cut).trans
    ((range_reduction a χ cut fact).mpr ⟨ker,leaders⟩ _).symm

end SFTDimension.GapQuotient

