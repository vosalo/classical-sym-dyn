import SFTDimension.ArchFloor

/-! Rational Cauchy sequences and separation from null sequences. -/
namespace SFTDimension.CauchyRatDraft
open Lean.Grind Semiring Std AnalyticMatrix
open IntegralRounding (magnitude)
open SeriesInverse (mag_nonneg mag_add mag_neg mag_mul)
attribute [local instance] Semiring.natCast Ring.intCast

def Cauchy (u : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0<ε → ∃ N : Nat, ∀ m n : Nat, N≤m → N≤n → magnitude (u m-u n)<ε

def Null (u : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0<ε → ∃ N : Nat, ∀ n : Nat, N≤n → magnitude (u n)<ε

def Pos (u : Nat → Rat) : Prop :=
  ∃ ε : Rat, 0<ε ∧ ∃ N : Nat, ∀ n : Nat, N≤n → ε≤u n

private theorem mag_upper (x : Rat) : x≤magnitude x := by
  unfold magnitude
  split <;> grind

private theorem mag_lower (x : Rat) : -magnitude x≤x := by
  unfold magnitude
  split <;> grind

private theorem mag_zero : magnitude (0 : Rat)=0 := by
  unfold magnitude
  split <;> grind

private theorem half_pos {ε : Rat} (h : 0<ε) : 0<ε/2 := by
  grind

theorem cauchy_const (x : Rat) : Cauchy (fun _=>x) := by
  intro ε ep
  exact ⟨0,fun _ _ _ _ => by rw [show x-x=0 by grind,mag_zero];exact ep⟩

theorem null_zero : Null (fun _=>0) := by
  intro ε ep
  exact ⟨0,fun _ _=>by rw [mag_zero];exact ep⟩

theorem null_neg {u : Nat → Rat} (h : Null u) : Null (fun n=> -u n) := by
  intro ε ep
  obtain ⟨N,hn⟩:=h ε ep
  exact ⟨N,fun n nn=>by rw [mag_neg];exact hn n nn⟩

theorem null_add {u v : Nat → Rat} (hu : Null u) (hv : Null v) : Null (fun n=>u n+v n) := by
  intro ε ep
  obtain ⟨M,hm⟩:=hu (ε/2) (half_pos ep)
  obtain ⟨N,hn⟩:=hv (ε/2) (half_pos ep)
  refine ⟨max M N,fun n nn=>?_⟩
  have t:=mag_add (u n) (v n)
  have a:=hm n (by omega)
  have b:=hn n (by omega)
  grind

theorem cauchy_neg {u : Nat → Rat} (h : Cauchy u) : Cauchy (fun n=> -u n) := by
  intro ε ep
  obtain ⟨N,hn⟩:=h ε ep
  refine ⟨N,fun m n mm nn=>?_⟩
  rw [show -u m- -u n= -(u m-u n) by grind,mag_neg]
  exact hn m n mm nn

theorem cauchy_add {u v : Nat → Rat} (hu : Cauchy u) (hv : Cauchy v) :
    Cauchy (fun n=>u n+v n) := by
  intro ε ep
  obtain ⟨M,hm⟩:=hu (ε/2) (half_pos ep)
  obtain ⟨N,hn⟩:=hv (ε/2) (half_pos ep)
  refine ⟨max M N,fun m n mm nn=>?_⟩
  change magnitude ((u m+v m)-(u n+v n))<ε
  rw [show (u m+v m)-(u n+v n)=(u m-u n)+(v m-v n) by grind]
  have c:=mag_add (u m-u n) (v m-v n)
  have a:=hm m n (by omega) (by omega)
  have b:=hn m n (by omega) (by omega)
  grind

structure CSeq where
  seq : Nat → Rat
  cauchy : Cauchy seq

instance : CoeFun CSeq (fun _=>Nat→Rat) where coe := CSeq.seq

def equivalent (u v : CSeq) : Prop := Null (fun n=>u n-v n)

theorem equivalent_refl (u : CSeq) : equivalent u u := by
  unfold equivalent
  have e : (fun n=>u n-u n)=(fun _=>0) := by funext n;grind
  rw [e]
  exact null_zero

theorem equivalent_symm {u v : CSeq} (h : equivalent u v) : equivalent v u := by
  unfold equivalent at *
  have e : (fun n=>v n-u n)=(fun n=> -(u n-v n)) := by funext n;grind
  rw [e]
  exact null_neg h

theorem equivalent_trans {u v w : CSeq} (h : equivalent u v) (g : equivalent v w) : equivalent u w := by
  unfold equivalent at *
  have e : (fun n=>u n-w n)=(fun n=>(u n-v n)+(v n-w n)) := by funext n;grind
  rw [e]
  exact null_add h g

def setoid : Setoid CSeq where
  r := equivalent
  iseqv := ⟨equivalent_refl,equivalent_symm,equivalent_trans⟩

def K := Quotient setoid

def cls (u : CSeq) : K := Quotient.mk _ u

def constant (x : Rat) : CSeq := ⟨fun _=>x,cauchy_const x⟩

def rat (x : Rat) : K := cls (constant x)

theorem shift_eq (u : CSeq) : cls ⟨fun n=>u (n+1),by
    intro ε ep
    obtain ⟨N,hn⟩:=u.cauchy ε ep
    exact ⟨N,fun m n hm hnn=>hn (m+1) (n+1) (by omega) (by omega)⟩⟩=cls u := by
  apply Quotient.sound
  change Null (fun n=>u (n+1)-u n)
  intro ε ep
  obtain ⟨N,hn⟩:=u.cauchy ε ep
  exact ⟨N,fun n nn=>hn (n+1) n (by omega) nn⟩

/-- The order on the Cauchy quotient will use eventual uniform positive
rational gaps.  No completeness theorem is involved. -/
theorem pos_invariant {u v : CSeq} (h : equivalent u v) : Pos u → Pos v := by
  rintro ⟨ε,ep,M,hm⟩
  obtain ⟨N,hn⟩:=h (ε/2) (half_pos ep)
  refine ⟨ε/2,half_pos ep,max M N,fun n nn=>?_⟩
  have a:=hm n (by omega)
  have b:=hn n (by omega)
  have c:=mag_upper (u n-v n)
  grind

theorem pos_congr {u v : CSeq} (h : equivalent u v) : Pos u ↔ Pos v :=
  ⟨pos_invariant h,pos_invariant (equivalent_symm h)⟩

theorem null_not_pos {u : Nat → Rat} (hn : Null u) (hp : Pos u) : False := by
  obtain ⟨ε,ep,M,hm⟩:=hp
  obtain ⟨N,hN⟩:=hn (ε/2) (half_pos ep)
  let n:=max M N
  have a:=hm n (by unfold n;omega)
  have b:=hN n (by unfold n;omega)
  have c:=mag_upper (u n)
  grind

theorem pos_not_neg {u : Nat → Rat} (hp : Pos u) (hn : Pos (fun n=> -u n)) : False := by
  obtain ⟨ε,ep,M,hm⟩:=hp
  obtain ⟨δ,dp,N,hN⟩:=hn
  let n:=max M N
  have a:=hm n (by unfold n;omega)
  have b:=hN n (by unfold n;omega)
  grind

theorem trichotomy (u : CSeq) : Null u ∨ Pos u ∨ Pos (fun n=> -u n) := by
  classical
  by_cases h : Null u
  · exact .inl h
  · right
    -- Expanding the logically negated Null definition yields an epsilon
    -- and arbitrarily late indices of magnitude at least epsilon.
    have ex : ∃ ε : Rat, 0<ε ∧ ∀ N : Nat, ∃ n : Nat, N≤n ∧ ε≤magnitude (u n) := by
      apply Classical.byContradiction
      intro bad
      apply h
      intro ε ep
      apply Classical.byContradiction
      intro hb
      apply bad
      refine ⟨ε,ep,fun N=>?_⟩
      apply Classical.byContradiction
      intro hc
      apply hb
      refine ⟨N,fun n nn=>?_⟩
      apply Classical.byContradiction
      intro hd
      exact hc ⟨n,nn,by grind⟩
    obtain ⟨ε,ep,he⟩:=ex
    obtain ⟨N,hN⟩:=u.cauchy (ε/2) (half_pos ep)
    obtain ⟨n,nn,hn⟩:=he N
    by_cases sg : 0≤u n
    · left
      rw [magnitude,if_pos sg] at hn
      refine ⟨ε/2,half_pos ep,N,fun m mm=>?_⟩
      have a:=hN m n mm nn
      have b:=mag_lower (u m-u n)
      grind
    · right
      rw [magnitude,if_neg sg] at hn
      refine ⟨ε/2,half_pos ep,N,fun m mm=>?_⟩
      have a:=hN m n mm nn
      have b:=mag_upper (u m-u n)
      grind

/-- Non-null representatives have eventual absolute lower bounds,
needed for reciprocal construction. -/
theorem away_from_zero {u : CSeq} (h : ¬Null u) :
    ∃ ε : Rat, 0<ε ∧ ∃ N : Nat, ∀ n : Nat, N≤n → ε≤magnitude (u n) := by
  rcases trichotomy u with bad|pos|neg
  · exact False.elim (h bad)
  · obtain ⟨ε,ep,N,hn⟩:=pos
    exact ⟨ε,ep,N,fun n nn=>Rat.le_trans (hn n nn) (mag_upper _)⟩
  · obtain ⟨ε,ep,N,hn⟩:=neg
    refine ⟨ε,ep,N,fun n nn=>?_⟩
    have a:=hn n nn
    have b:=mag_lower (u n)
    grind

-- Next draft/check: bounded sequences/products, null-times-bounded,
-- quotient operations and ordered field instance. The complete paper
-- proof, including reciprocal congruence and Arch, is in the note.
#print axioms trichotomy
#print axioms away_from_zero
end SFTDimension.CauchyRatDraft
