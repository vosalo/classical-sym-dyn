import SFTDimension.Labels
import SFTDimension.StableTrackingNorm

/-!
A common-return-series bound on finite families of paths in a hub deletion.
The injection retains actual parallel arrow names and also works for
zero-length paths. Summing over arbitrarily many endpoint pairs requires
only one first-return mass bound, not a factor quadratic in rank.
-/
namespace SFTDimension.ReturnPathMass
open Rectangle
variable {d : Nat} {A : Counts d}

def length (w : List (Letter A)) : Nat := (w.map fun e => e.edge.extra+1).sum

theorem length_append (p q : List (Letter A)) : length (p++q) = length p + length q := by
  induction p with
  | nil => simp [length]
  | cons a p ih =>
    simp only [length,List.cons_append,List.map_cons,List.sum_cons] at *
    rw [ih]; omega

/-- Including the zero length path at every vertex. -/
def Walk (u v : Fin d) : List (Letter A) → Prop
  | [] => u = v
  | a::w => a.edge.src = u ∧ Walk a.edge.dst v w

theorem Walk.append {u v z : Fin d} {p q : List (Letter A)} (hp : Walk u v p)
    (hq : Walk v z q) : Walk u z (p++q) := by
  induction p generalizing u with
  | nil => simp only [Walk] at hp; subst v; exact hq
  | cons a p ih => exact ⟨hp.1, ih hp.2⟩

variable (A) (o : Fin d)
abbrev Other := {u : Fin d // u ≠ o}

structure Path where
  src : Other o
  dst : Other o
  word : List (Letter A)
  path : Walk src.val dst.val word
  nohub : ∀ a ∈ word, a.edge.src ≠ o ∧ a.edge.dst ≠ o

structure Connectors where
  start : Other o → Letter A
  stop : Other o → Letter A
  start_at : ∀ u, (start u).edge.src = o ∧ (start u).edge.dst = u.val
  stop_at : ∀ u, (stop u).edge.src = u.val ∧ (stop u).edge.dst = o

variable {A o}

def First (o : Fin d) (w : List (Letter A)) : Prop :=
  w ≠ [] ∧ Walk o o w ∧ ∃ x y : Letter A, ∃ l : List (Letter A),
    w = x::(l++[y]) ∧ (∀ a ∈ l, a.edge.src ≠ o ∧ a.edge.dst ≠ o) ∧
    x.edge.dst ≠ o ∧ y.edge.src ≠ o

/-- One connector at each end, recording all intermediate names. -/
def wrap (C : Connectors A o) (p : Path A o) : List (Letter A) :=
  C.start p.src :: (p.word ++ [C.stop p.dst])

theorem wrap_first (C : Connectors A o) (p : Path A o) : First o (wrap C p) := by
  refine ⟨by simp [wrap], ?_, C.start p.src,C.stop p.dst,p.word,rfl,p.nohub,?_,?_⟩
  · change (C.start p.src).edge.src = o ∧ Walk (C.start p.src).edge.dst o (p.word++[C.stop p.dst])
    rw [(C.start_at p.src).1,(C.start_at p.src).2]
    exact ⟨rfl,p.path.append (by exact (C.stop_at p.dst))⟩
  · rw [(C.start_at p.src).2]; exact p.src.property
  · rw [(C.stop_at p.dst).1]; exact p.dst.property

theorem wrap_injective (C : Connectors A o) : Function.Injective (wrap C) := by
  intro p q eq
  unfold wrap at eq
  obtain ⟨e,f⟩ := List.cons.inj eq
  have src : p.src = q.src := by
    apply Subtype.ext
    have g := congrArg (fun a : Letter A => a.edge.dst) e
    change (C.start p.src).edge.dst = (C.start q.src).edge.dst at g
    rwa [(C.start_at p.src).2,(C.start_at q.src).2] at g
  have rev := congrArg List.reverse f
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append] at rev
  obtain ⟨last,h⟩ := List.cons.inj rev
  have dst : p.dst = q.dst := by
    apply Subtype.ext
    have g := congrArg (fun a : Letter A => a.edge.src) last
    change (C.stop p.dst).edge.src = (C.stop q.dst).edge.src at g
    rwa [(C.stop_at p.dst).1,(C.stop_at q.dst).1] at g
  have words : p.word = q.word := List.reverse_inj.mp h
  cases p; cases q
  simp_all

def connectorLen (C : Connectors A o) (p : Path A o) : Nat :=
  (C.start p.src).edge.extra+1+((C.stop p.dst).edge.extra+1)

theorem wrap_length (C : Connectors A o) (p : Path A o) :
    length (wrap C p) = connectorLen C p + length p.word := by
  unfold wrap connectorLen
  change (C.start p.src).edge.extra+1 + length (p.word++[C.stop p.dst]) = _
  rw [length_append]
  simp [length]
  omega

section Mass
open Lean.Grind Semiring Std SeriesInverse IntegralRounding AddCommMonoid AddCommGroup
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
set_option linter.unusedSectionVars false

private theorem erase_sum {α : Type} [DecidableEq α] (w : α → K)
    {a : α} {ys : List α} (hay : a ∈ ys) :
    (ys.map w).sum = w a + ((ys.erase a).map w).sum := by
  induction ys with
  | nil => simp at hay
  | cons y ys ih =>
    by_cases e : y = a
    · subst y; simp
    · have he : ¬(y == a) = true := by simpa using e
      have hm : a ∈ ys := by simpa [e,Ne.symm e] using hay
      rw [List.erase_cons_tail he]
      simp only [List.map_cons,List.sum_cons]
      rw [ih hm]
      grind

private theorem pow_mul (s u : K) (n : Nat) : (s*u)^n = s^n*u^n := by
  induction n with
  | zero => simp [pow_zero]; grind
  | succ n ih => simp only [pow_succ,ih]; grind

/-- Sum of arbitrary nonnegative weights over a sublist of a finite
universe. A sublist here means membership inclusion with no repetitions
in the smaller list, not any order requirement. -/
theorem mass_subset {α : Type} [DecidableEq α] (w : α → K) (h : ∀ x, 0 ≤ w x)
    {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    (xs.map w).sum ≤ (ys.map w).sum := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction ys with
    | nil => exact IsPreorder.le_refl _
    | cons a ys ih =>
      simp only [List.map_cons,List.sum_cons]
      have t := ih (by simp)
      grind
  | cons a xs ih =>
    obtain ⟨ha,hnd⟩ := List.nodup_cons.mp nd
    obtain ⟨hay,hsub⟩ := List.cons_subset.mp sub
    have b : xs ⊆ ys.erase a := fun x hx =>
      List.mem_erase_of_ne (show x ≠ a from fun eq => ha (eq ▸ hx)) |>.mpr (hsub hx)
    have r := ih hnd b
    rw [List.map_cons,List.sum_cons,erase_sum w hay]
    exact OrderedAdd.add_le_add (IsPreorder.le_refl _) r

/-- A rank-independent tail inequality. The scalars `s` and `u` lie in
[0,1], with evaluation weight `s*u`. If the total length of every pair
of attached connectors is at most B and every internal path has length
at least h, then `s^B * tail(s*u) ≤ u^h * returnMass(s)`.
The right-hand list need not be deduplicated; the left-hand paths must be.
-/
theorem uniform_tail (C : Connectors A o) (s u : K) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (B h : Nat) (P : List (Path A o))
    (R : List (List (Letter A))) (nd : P.Nodup)
    (connect : ∀ p ∈ P, connectorLen C p ≤ B)
    (late : ∀ p ∈ P, h ≤ length p.word)
    (included : ∀ p ∈ P, wrap C p ∈ R) :
    s^B * (P.map fun p => (s*u)^length p.word).sum ≤
      u^h * (R.map fun w => s^length w).sum := by
  have wrapnd : (P.map (wrap C)).Nodup :=
    List.pairwise_map.mpr (nd.imp (fun ne eq => ne (wrap_injective C eq)))
  have sub : P.map (wrap C) ⊆ R := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact included p hp
  have mass := mass_subset (fun (w : List (Letter A)) => s^length w)
    (fun w => power_nonneg hs _) wrapnd sub
  have main (p : Path A o) (hp : p ∈ P) :
      s^B * (s*u)^length p.word ≤ u^h * s^length (wrap C p) := by
    have a := StableTrackingNorm.power_antitone s hs hs1 (connect p hp)
    have b := StableTrackingNorm.power_antitone u hu hu1 (late p hp)
    have c := OrderedRing.mul_le_mul_of_nonneg_right a (power_nonneg hs (length p.word))
    have d := OrderedRing.mul_le_mul_of_nonneg_right c (power_nonneg hu (length p.word))
    have z := OrderedRing.mul_le_mul_of_nonneg_left b (power_nonneg hs (connectorLen C p + length p.word))
    rw [pow_add] at z
    rw [wrap_length,pow_mul,pow_add]
    grind
  have fold : ∀ (ps : List (Path A o)), ps ⊆ P →
      s^B * (ps.map fun p => (s*u)^length p.word).sum ≤
      u^h * (ps.map fun p => s^length (wrap C p)).sum := by
    intro ps sub
    induction ps with
    | nil => simp [Semiring.mul_zero]; grind
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons,left_distrib]
      have t := main p (sub (by simp))
      exact OrderedAdd.add_le_add t (ih (fun _ hx => sub (by simp [hx])))
  have fin := fold P (fun _ hx => hx)
  have scaled := OrderedRing.mul_le_mul_of_nonneg_left mass (power_nonneg hu h)
  rw [List.map_map] at scaled
  exact IsPreorder.le_trans _ _ _ fin scaled


/-- Only the return words up to the enlarged path truncation are needed.
The input `R` may also contain direct hub loops. -/
theorem uniform_truncated_tail (C : Connectors A o) (s u : K) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (B h N : Nat) (P : List (Path A o))
    (R : List (List (Letter A))) (nd : P.Nodup)
    (connect : ∀ p ∈ P, connectorLen C p ≤ B)
    (range : ∀ p ∈ P, h ≤ length p.word ∧ length p.word ≤ N)
    (complete : ∀ w, First o w → length w ≤ B+N → w ∈ R) :
    s^B * (P.map fun p => (s*u)^length p.word).sum ≤
      u^h * (R.map fun w => s^length w).sum :=
  uniform_tail C s u hs hs1 hu hu1 B h P R nd connect (fun p hp => (range p hp).1)
    (fun p hp => complete _ (wrap_first C p) (by
      rw [wrap_length]; have := connect p hp; have := (range p hp).2; omega))

end Mass
end SFTDimension.ReturnPathMass
