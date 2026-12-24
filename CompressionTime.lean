import Compression

/-! # Local checks imply integral, time-equivariant transport -/

namespace SFTDimension.Compression

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- A time-stable ordinary lattice. Only the subgroup and stability are
needed to define its inverse-time union. -/
def Stable (T : AddAut X) (D : AddSubgroup X) := ∀ x ∈ D, T x ∈ D

variable {T : AddAut X} {U : AddAut Y} {D : AddSubgroup X} {E : AddSubgroup Y}

theorem Stable.pow (h : Stable T D) (n : ℕ) : Stable (T^n) D := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ hx => hx
  | succ n ih =>
    rw [pow_succ']
    exact fun x hx => h _ (ih x hx)

theorem Stable.later (h : Stable T D) {n m : ℕ} (hm : n ≤ m) {x : X}
    (hx : (T ^ n) x ∈ D) : (T ^ m) x ∈ D := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_add]
  exact h.pow k _ hx

theorem Stable.saturate (h : Stable T D) (s : Submonoid ℕ) : Stable T (sat s D) := by
  rintro x ⟨d,hd,hx⟩
  exact ⟨d,hd,by rw [← map_nsmul]; exact h _ hx⟩

/-- The concrete direct limit for a lattice inside an invertible time space. -/
def unionTime (h : Stable T D) : AddSubgroup X where
  carrier := {x | ∃ k : ℕ, (T ^ k) x ∈ D}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    exact ⟨m+n,by rw [map_add]; exact D.add_mem (h.later (Nat.le_add_right _ _) hx) (h.later (Nat.le_add_left _ _) hy)⟩
  neg_mem' := by
    rintro x ⟨m,hx⟩
    exact ⟨m,by rw [map_neg]; exact D.neg_mem hx⟩

theorem le_unionTime (h : Stable T D) : D ≤ unionTime h :=
  fun _ hx => ⟨0,by rw [pow_zero]; exact hx⟩

theorem time_onto (h : Stable T D) : Carries (unionTime h) (unionTime h) T := by
  intro x
  constructor
  · rintro ⟨m,hx⟩
    exact ⟨m+1,by rw [pow_succ]; exact hx⟩
  · rintro ⟨m,hx⟩
    exact ⟨m,by rw [← AddAut.mul_apply, ← pow_succ, pow_succ']; exact h _ hx⟩

theorem sat_unionTime (h : Stable T D) (s : Submonoid ℕ) :
    sat s (unionTime h) = unionTime (h.saturate s) := by
  apply AddSubgroup.ext
  intro x
  constructor
  · rintro ⟨d,hd,k,hx⟩
    exact ⟨k,d,hd,by rwa [← map_nsmul]⟩
  · rintro ⟨k,d,hd,hx⟩
    exact ⟨d,hd,k,by rwa [map_nsmul]⟩

theorem inter_pow {f : X ≃+ Y} (hf : Function.Semiconj f T U) (n : ℕ) :
    Function.Semiconj f (T ^ n : AddAut X) (U ^ n : AddAut Y) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun _ => rfl
  | succ n ih =>
    intro x
    rw [pow_succ', pow_succ', AddAut.mul_apply, AddAut.mul_apply, hf, ih]

theorem Carries.limits (hD : Stable T D) (hE : Stable U E) {f : X ≃+ Y}
    (hf : Carries D E f) (ht : Function.Semiconj f T U) :
    Carries (unionTime hD) (unionTime hE) f := by
  intro x
  constructor
  · rintro ⟨k,hx⟩
    exact ⟨k,(hf _).mp (by rwa [inter_pow ht])⟩
  · rintro ⟨k,hx⟩
    exact ⟨k,by rw [← inter_pow ht]; exact (hf _).mpr hx⟩

/-- Swapping the word through time uses no commutation among its factors. -/
theorem inter_word {R : ℕ → AddAut Y} {l : ℕ} (h : ∀ i < l, Commute (R i) U) :
    Commute (dyadic R l) U := by
  induction l with
  | zero => exact Commute.one_left _
  | succ i ih =>
    exact ((h i (Nat.lt_succ_self _)).pow_left _).mul_left
      (ih (fun j hj => h j (Nat.lt_succ_of_lt hj)))

theorem inter_action {f : X ≃+ Y} {v : AddAut Y}
    (hf : Function.Semiconj f T U) (hv : Commute v U) :
    Function.Semiconj (f.trans v) T U := by
  intro x
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, hf, ← AddAut.mul_apply, hv.eq]
  rfl

/-- The corrected expression has the very same map, with no power of time inserted. -/
theorem same_map {R Γ : ℕ → AddAut Y} {l : ℕ} (h : X ≃+ Y)
    (hc : Compatible R Γ l) (hl : Γ l = 1) :
    (h.trans (Γ 0)).trans (dyadic (step R Γ) l) = h.trans (dyadic R l) := by
  rw [← corrected hc hl]
  rfl

/-- Tests in the two scalar extensions imply the global map identifies the
integral inverse-time unions. The auxiliary matrices need no B-denominator bound. -/
theorem sound {B l : ℕ} {R Γ : ℕ → AddAut Y} {h : X ≃+ Y}
    (hD : Stable T D) (hE : Stable U E)
    (ht : Function.Semiconj h T U) (rt : ∀ i < l, Commute (R i) U)
    (hc : Compatible R Γ l) (hl : Γ l = 1)
    (dh : Clears B D E h) (dr : ∀ i < l, Clears B E E (R i))
    (hf : Carries (localAt B (unionTime hD)) (localAt B (unionTime hE)) (h.trans (Γ 0)))
    (hs : ∀ i < l, Carries (localAt B (unionTime hE)) (localAt B (unionTime hE)) (step R Γ i)) :
    Function.Semiconj (h.trans (dyadic R l)) T U ∧
    Carries (unionTime hD) (unionTime hE) (h.trans (dyadic R l)) := by
  have it := inter_action ht (inter_word rt)
  refine ⟨it,Carries.patch (B := B) ?_ ?_⟩
  · rw [← same_map h hc hl]
    exact hf.trans (Carries.word hs)
  · unfold away
    rw [sat_unionTime, sat_unionTime]
    exact Carries.limits _ _ (dh.away.trans (Carries.word (fun i hi => (dr i hi).away))) it

/-- The restricted isomorphism conjugates the two automorphisms of the
integral inverse-time unions. -/
theorem restrict_time {f : X ≃+ Y} (hD : Stable T D) (hE : Stable U E)
    (it : Function.Semiconj f T U) (hf : Carries (unionTime hD) (unionTime hE) f) :
    Function.Semiconj hf.restrict (time_onto hD).restrict (time_onto hE).restrict :=
  fun x => Subtype.ext (it x)

end SFTDimension.Compression
