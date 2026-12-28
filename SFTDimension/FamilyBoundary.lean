import SFTDimension.BoundaryMultiplicity

/-!
Boundary multiplicities tested against a whole family of return lengths.
A different forgetting radius is permitted for every return alphabet.
The gcd of their cardinalities, not a single return of size one, is enough
for an exact finite collar count obstruction.
-/
namespace SFTDimension.FamilyBoundary
open BoundaryMultiplicity

def content : List Nat → Nat
  | [] => 0
  | c::cs => Nat.gcd c (content cs)

theorem content_dvd {cs : List Nat} {a : Nat}
    (h : ∀ c ∈ cs, a ∣ c) : a ∣ content cs := by
  induction cs with
  | nil => simp [content]
  | cons c cs ih =>
    exact Nat.dvd_gcd (h c (by simp)) (ih (fun d hd => h d (by simp [hd])))

theorem content_pow_scale (cs : List Nat) (b n : Nat) (hn : 0 < n) :
    content (cs.map (fun c => b*c^n)) = b*(content cs)^n := by
  induction cs with
  | nil =>
    cases n with
    | zero => omega
    | succ k => simp [content, Nat.pow_succ]
  | cons c cs ih =>
    simp only [List.map_cons, content, ih, Nat.gcd_mul_left, Nat.pow_gcd_pow]

theorem inflation {a b c n m : Nat} (h : a ∣ b*c^n) (hm : n ≤ m) :
    a ∣ b*c^m :=
  Nat.dvd_trans h (Nat.mul_dvd_mul_left b (Nat.pow_dvd_pow c hm))

/-- The different exponents supplied by individual tests may be increased
to one common positive exponent, since the test family is finite. -/
theorem common_pow {a b : Nat} (cs : List Nat)
    (h : ∀ c ∈ cs, ∃ n : Nat, a ∣ b*c^n) :
    ∃ n : Nat, 0 < n ∧ ∀ c ∈ cs, a ∣ b*c^n := by
  induction cs with
  | nil => exact ⟨1,by omega,by simp⟩
  | cons c cs ih =>
    obtain ⟨n,hn⟩ := h c (by simp)
    obtain ⟨m,hm,hd⟩ := ih (fun d q => h d (by simp [q]))
    refine ⟨n+m,by omega,?_⟩
    intro d q
    rcases List.mem_cons.mp q with rfl | q
    · exact inflation hn (by omega)
    · exact inflation (hd d q) (by omega)

/-- Exact algebraic consequence of testing all the finite tail families. -/
theorem family_dvd {a b : Nat} (cs : List Nat)
    (h : ∀ c ∈ cs, ∃ n : Nat, a ∣ b*c^n) :
    ∃ n : Nat, 0 < n ∧ a ∣ b*(content cs)^n := by
  obtain ⟨n,hn,q⟩ := common_pow cs h
  refine ⟨n,hn,?_⟩
  rw [← content_pow_scale cs b n hn]
  apply content_dvd
  intro d hd
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  exact q c hc

theorem content_one_equal {a b : Nat} (cs : List Nat)
    (hq : content cs = 1)
    (h : ∀ c ∈ cs, ∃ n : Nat, a ∣ b*c^n)
    (g : ∀ c ∈ cs, ∃ n : Nat, b ∣ a*c^n) : a=b := by
  obtain ⟨n,_,hn⟩ := family_dvd cs h
  obtain ⟨m,_,hm⟩ := family_dvd cs g
  simp [hq] at hn hm
  exact Nat.dvd_antisymm hn hm

/-- Different finite return alphabets can carry independent maps and
different forgetting radii, but have the same finite collars. Merely
content-one of the cardinalities yields equality of those collars. -/
theorem model_family_equal {a b : Nat} (cs : List Nat)
    (hc : ∀ c ∈ cs, 0 < c) (hg : content cs = 1)
    (h : ∀ c ∈ cs, ∃ F : BoundaryIso a b c, ∃ n m : Nat,
      Forgets F n ∧ Forgets F.flip m) : a=b := by
  apply content_one_equal cs hg
  · intro c hm
    obtain ⟨F,n,m,hf,hg⟩ := h c hm
    exact ⟨n,(mutual_dvd F hf hg (fun _ => ⟨0,hc c hm⟩)).1⟩
  · intro c hm
    obtain ⟨F,n,m,hf,hg⟩ := h c hm
    exact ⟨m,(mutual_dvd F hf hg (fun _ => ⟨0,hc c hm⟩)).2⟩

/-! Rank-one finite collar counts. Nonzero witnesses are the only
hypotheses; zeros at other coordinates are permitted. The conclusion
provides coprime scale factors and actual nonnegative common profiles. -/
theorem rankOne {V W : Type} (p₁ p₂ : W → Nat) (q₁ q₂ : V → Nat)
    (prod : ∀ i j, q₁ i * p₁ j = q₂ i * p₂ j)
    (v : V) (w : W) (hv : 0 < q₁ v) (hw : 0 < p₁ w) :
    ∃ a b : Nat, 0 < a ∧ 0 < b ∧ Nat.gcd a b = 1 ∧
      ∃ P : W → Nat, ∃ Q : V → Nat,
        (∀ j, p₁ j = a*P j ∧ p₂ j = b*P j) ∧
        (∀ i, q₁ i = b*Q i ∧ q₂ i = a*Q i) := by
  have pos : 0 < q₂ v * p₂ w := prod v w ▸ Nat.mul_pos hv hw
  have hv₂ : 0 < q₂ v := Nat.pos_of_mul_pos_right pos
  have hw₂ : 0 < p₂ w := Nat.pos_of_mul_pos_left pos
  let g := Nat.gcd (q₂ v) (q₁ v)
  let a := q₂ v / g
  let b := q₁ v / g
  have ha : 0 < a := Nat.div_gcd_pos_of_pos_left _ hv₂
  have hb : 0 < b := Nat.div_gcd_pos_of_pos_right _ hv
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hv₂
  have hab : Nat.gcd a b = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left hv₂
  have ea : g*a = q₂ v := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have eb : g*b = q₁ v := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have relP (j : W) : b*p₁ j = a*p₂ j := by
    apply Nat.mul_left_cancel hg
    rw [← Nat.mul_assoc, eb, ← Nat.mul_assoc, ea]
    exact prod v j
  have relQ (i : V) : b*q₂ i = a*q₁ i := by
    apply Nat.mul_right_cancel hw
    calc
      b*q₂ i*p₁ w = q₂ i*(b*p₁ w) := by ac_rfl
      _ = q₂ i*(a*p₂ w) := by rw [relP]
      _ = a*(q₂ i*p₂ w) := by ac_rfl
      _ = a*(q₁ i*p₁ w) := by rw [← prod]
      _ = a*q₁ i*p₁ w := by ac_rfl
  have split {x y : Nat} (h : b*x = a*y) :
      ∃ n : Nat, x = a*n ∧ y = b*n := by
    have d : a ∣ b*x := by rw [h]; exact Nat.dvd_mul_right _ _
    have dx : a ∣ x := by
      have := (Nat.dvd_gcd_mul_iff_dvd_mul).mpr d
      rw [hab,Nat.one_mul] at this
      exact this
    obtain ⟨n,hn⟩ := dx
    refine ⟨n,hn,?_⟩
    rw [hn] at h
    apply Nat.mul_left_cancel ha
    calc
      a*y = b*(a*n) := h.symm
      _ = a*(b*n) := by ac_rfl
  refine ⟨a,b,ha,hb,hab,fun j => p₁ j/a, fun i => q₂ i/a, ?_, ?_⟩
  · intro j
    obtain ⟨n,hn,hn'⟩ := split (relP j)
    simp [hn,hn',Nat.mul_div_cancel_left _ ha]
  · intro i
    obtain ⟨n,hn,hn'⟩ := split (relQ i)
    simp [hn,hn',Nat.mul_div_cancel_left _ ha]

/-- The ratios of two nonzero collars have numerator and denominator
supported in the common gcd of the return cardinalities, expressed
without prime factorization as divisibility by powers of the gcd. -/
theorem supportedScale {a b k : Nat} (cs : List Nat)
    (hk : 0 < k) (hab : Nat.gcd a b = 1)
    (h : ∀ c ∈ cs, ∃ n : Nat, a*k ∣ b*k*c^n)
    (j : ∀ c ∈ cs, ∃ n : Nat, b*k ∣ a*k*c^n) :
    (∃ n : Nat, a ∣ (content cs)^n) ∧ (∃ n : Nat, b ∣ (content cs)^n) := by
  obtain ⟨n,_,hn⟩ := family_dvd cs h
  obtain ⟨m,_,hm⟩ := family_dvd cs j
  have hn' : a ∣ b*(content cs)^n := Nat.dvd_of_mul_dvd_mul_right hk
    (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hn)
  have hm' : b ∣ a*(content cs)^m := Nat.dvd_of_mul_dvd_mul_right hk
    (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hm)
  have hn'' := (Nat.dvd_gcd_mul_iff_dvd_mul).mpr hn'
  have hm'' := (Nat.dvd_gcd_mul_iff_dvd_mul).mpr hm'
  rw [hab,Nat.one_mul] at hn''
  rw [Nat.gcd_comm b a,hab,Nat.one_mul] at hm''
  exact ⟨⟨n,hn''⟩,⟨m,hm''⟩⟩

/-- Explicit divisor peeling suffices for the finite factor-transfer
construction; no need to implement prime factorization. -/
theorem factors {g a : Nat} (hg : 0 < g) (n : Nat) (h : a ∣ g^n) :
    ∃ ds : List Nat, ds.foldr (· * ·) 1 = a ∧ ds.length = n ∧
      ∀ d ∈ ds, 0 < d ∧ d ∣ g := by
  induction n generalizing a with
  | zero =>
    rw [Nat.pow_zero] at h
    obtain rfl := Nat.eq_one_of_dvd_one h
    exact ⟨[],rfl,rfl,by simp⟩
  | succ n ih =>
    let d := Nat.gcd g a
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hg
    obtain ⟨b,hb⟩ : d ∣ a := Nat.gcd_dvd_right _ _
    have hb' : b ∣ g^n := by
      apply Nat.dvd_of_mul_dvd_mul_left hd
      have z : a ∣ Nat.gcd (g^n*g) (g^n*a) :=
        Nat.dvd_gcd (by rwa [← Nat.pow_succ]) (Nat.dvd_mul_left _ _)
      rw [Nat.gcd_mul_left] at z
      change a ∣ g^n*d at z
      rw [hb,Nat.mul_comm (g^n) d] at z
      exact z
    obtain ⟨ds,hp,hl,hr⟩ := ih hb'
    refine ⟨d::ds,by simp [hp,hb],by simp [hl],?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hd,Nat.gcd_dvd_left _ _⟩
    · exact hr x hx

end SFTDimension.FamilyBoundary
