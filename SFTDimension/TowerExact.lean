import SFTDimension.Relative

/-!
# Exactness at a single rotation class and throughout a tower

The span axiom extends every low representative to any prescribed lift
of its class. Thus readout at a single class is equivalent to readout at
its reduction, with no global assumption. The stronger hypothesis in §8
of the elementary corrections note yields bijectivity and the exact sizes
of the levels and of the fibers of consecutive reductions.
-/

namespace SFTDimension.Relative.Tower
open Jet

variable (T : Tower) {m k : Nat}

theorem down_self (x : T.B m) : T.down m m (Nat.le_refl m) x = x := by
  cases m with
  | zero => rfl
  | succ n => rw [down, dif_pos rfl]

theorem down_step (h : m ≤ k) (x : T.B (k+1)) :
    T.down m (k+1) (Nat.le.step h) x = T.down m k h (T.red k x) := by
  rw [down, dif_neg (by omega)]

/-- Fix the target class first. Any representation of its reduction
extends to that very class, preserving every low digit. -/
theorem lift_to_class (h : m ≤ k) (x : T.B k) (d : Digits m)
    (hd : T.rot m d = T.down m k h x) :
    ∃ e : Digits k, T.rot k e = x ∧ ∀ i, i ≤ m → e.val i = d.val i := by
  induction h with
  | refl =>
    rw [T.down_self] at hd
    exact ⟨d, hd, fun _ _ => rfl⟩
  | @step n hn ih =>
    rw [T.down_step hn] at hd
    obtain ⟨e, he, same⟩ := ih (T.red n x) hd
    obtain ⟨t, ht⟩ := T.span n e x he.symm
    refine ⟨e.snoc t, ht, ?_⟩
    intro i hi
    simp only [Digits.snoc, if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_trans hi hn))), same i hi]

/-- Every representation of a high class restricts to a representation
of the reduced class. This direction uses only forgetting. -/
theorem restrict_digits (h : m ≤ k) (e : Digits k) :
    ∃ d : Digits m, T.rot m d = T.down m k h (T.rot k e) ∧
      ∀ i, i ≤ m → d.val i = e.val i := by
  induction h with
  | refl => exact ⟨e, (T.down_self _).symm, fun _ _ => rfl⟩
  | @step n hn ih =>
    rw [T.down_step hn, T.forget_trim]
    obtain ⟨d, hd, same⟩ := ih e.trim
    refine ⟨d, hd, ?_⟩
    intro i hi
    rw [same i hi]
    simp only [Digits.trim, if_pos (Nat.le_trans hi hn)]

/-- The possible short digit lists at one specified upper class are
exactly those at its reduction, so their readout conditions coincide. -/
theorem reads_iff_down (h : m ≤ k) (x : T.B k) (c : Nat → Nat) :
    T.Reads m x c ↔ T.Reads m (T.down m k h x) c := by
  constructor
  · intro read d hd i hi hu
    obtain ⟨e, he, same⟩ := T.lift_to_class h x d hd
    exact (read e he i hi hu).trans (same i hu)
  · intro read e he i hi hu
    obtain ⟨d, hd, same⟩ := T.restrict_digits h e
    rw [he] at hd
    exact (read d hd i hi hu).trans (same i hu)

/-- Existence of a short readout is equivalent to uniqueness of the
low representative of this class. Other classes may still have relations. -/
theorem local_exact (h : m ≤ k) (x : T.B k) :
    (∃ c, T.Reads m x c) ↔
      ∃ d : Digits m, T.rot m d = T.down m k h x ∧
        ∀ e : Digits m, T.rot m e = T.down m k h x → e = d := by
  constructor
  · rintro ⟨c, read⟩
    have low := (T.reads_iff_down h x c).mp read
    obtain ⟨d, hd⟩ := T.onto m (T.down m k h x)
    refine ⟨d, hd, fun e he => Digits.ext ?_⟩
    intro i hi hu
    exact (low e he i hi hu).symm.trans (low d hd i hi hu)
  · rintro ⟨d, _, unique⟩
    refine ⟨d.val, (T.reads_iff_down h x _).mpr ?_⟩
    intro e he i _ _
    rw [unique e he]

theorem down_onto (h : m ≤ k) : Function.Surjective (T.down m k h) := by
  induction h with
  | refl => exact fun x => ⟨x, T.down_self x⟩
  | @step n hn ih =>
    intro y
    obtain ⟨x, hx⟩ := ih y
    obtain ⟨d, rfl⟩ := T.onto n x
    refine ⟨T.rot (n+1) (d.snoc ⟨0, by omega⟩), ?_⟩
    rw [T.down_step hn, T.forget, hx]

/-- Readout through m from all rotation classes at a chosen level k. -/
def Readout (m k : Nat) : Prop :=
  ∀ d e : Digits k, T.rot k d = T.rot k e →
    ∀ i, 2 ≤ i → i ≤ m → d.val i = e.val i

/-- At each level, some higher or equal order detects every digit up
to that level. This is the additional hypothesis of §8. -/
def HighReadout : Prop := ∀ m, ∃ k, m ≤ k ∧ T.Readout m k

/-- A common high-order readout through m is exactly the absence of
relations at level m. No injectivity at the higher level is required. -/
theorem readout_iff_injective (h : m ≤ k) :
    T.Readout m k ↔ Function.Injective (T.rot m) := by
  constructor
  · intro read d e eq
    obtain ⟨x, hx⟩ := T.down_onto h (T.rot m e)
    obtain ⟨a, ha, sa⟩ := T.lift_to_class h x d (eq.trans hx.symm)
    obtain ⟨b, hb, sb⟩ := T.lift_to_class h x e hx.symm
    apply Digits.ext
    intro i hi hu
    rw [← sa i hu, ← sb i hu]
    exact read a b (ha.trans hb.symm) i hi hu
  · intro inj a b eq
    obtain ⟨d, hd, sa⟩ := T.restrict_digits h a
    obtain ⟨e, he, sb⟩ := T.restrict_digits h b
    rw [eq] at hd
    have de := inj (hd.trans he.symm)
    intro i _ hu
    rw [← sa i hu, ← sb i hu, de]

theorem rot_bijective (read : T.HighReadout) (m : Nat) :
    Function.Injective (T.rot m) ∧ Function.Surjective (T.rot m) := by
  obtain ⟨k, h, r⟩ := read m
  exact ⟨(T.readout_iff_injective h).mp r, T.onto m⟩

private theorem nodup_image {α β : Type} {s : List α} {f : α → β}
    (hs : s.Nodup) (hf : Function.Injective f) : (s.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (hf eq)) hs)

/-- Exactly m! different classes, expressed by a complete enumeration
without repetitions. -/
theorem factorial_count (read : T.HighReadout) (m : Nat) :
    ∃ s : List (T.B m), s.Nodup ∧ s.length = fact m ∧ ∀ x, x ∈ s := by
  obtain ⟨ds, hn, hl, hall⟩ := digits_count m
  obtain ⟨inj, onto⟩ := T.rot_bijective read m
  refine ⟨ds.map (T.rot m), nodup_image hn inj, ?_, ?_⟩
  · rw [List.length_map, hl]
  · intro x
    obtain ⟨d, hd⟩ := onto x
    exact List.mem_map.mpr ⟨d, hall d, hd⟩

/-- Every fiber of the consecutive reduction has exactly m+1 elements.
The conclusion concerns sets and entails no group splitting. -/
theorem layer_count (read : T.HighReadout) (x : T.B m) :
    ∃ s : List (T.B (m+1)), s.Nodup ∧ s.length = m+1 ∧
      ∀ y, y ∈ s ↔ T.red m y = x := by
  obtain ⟨d, rfl⟩ := T.onto m x
  let f (t : Fin (m+1)) := T.rot (m+1) (d.snoc t)
  have inj : Function.Injective f := by
    intro a b eq
    have de := (T.rot_bijective read (m+1)).1 eq
    have digit := congrArg (fun z => z.val (m+1)) de
    apply Fin.ext
    simpa only [Digits.snoc, if_true] using digit
  have hn : (List.finRange (m+1)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    have h := congrArg Fin.val eq
    simp only [List.getElem_finRange, Fin.val_cast] at h
    omega
  refine ⟨(List.finRange (m+1)).map f, nodup_image hn inj, ?_, ?_⟩
  · rw [List.length_map, List.length_finRange]
  · intro y
    constructor
    · intro hy
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
      exact T.forget m d t
    · intro hy
      obtain ⟨t, ht⟩ := T.span m d y hy
      exact List.mem_map.mpr ⟨t, List.mem_finRange _, ht⟩

end SFTDimension.Relative.Tower
