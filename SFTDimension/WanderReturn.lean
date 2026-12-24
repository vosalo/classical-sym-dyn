import SFTDimension.WanderExtraOrbits
import SFTDimension.ReturnDecision

/-!
# Combining the orbit and return algorithms

The uniform stage takes just the original matrices and a stage number.
It may decline to answer. Every answer is correct on arbitrary inputs.
On the stated union of domains, search for the first answer terminates.
-/

namespace SFTDimension.WanderReturn
open Components Topology
open WanderExtra (FiniteOrbits PeriodicFixed HeightTwo height_iff_orbits)
open ReturnDecision (Returns)
variable {d e n : Nat} {A : Mat d d} {B : Mat e e} {v : Bool}

/-- Either input may qualify for the first test. The second test requires
the return condition on both inputs and nonwandering on just one. -/
def Domain (A : Mat d d) (B : Mat e e) : Prop :=
  (FiniteOrbits A ∧ PeriodicFixed A) ∨ (FiniteOrbits B ∧ PeriodicFixed B) ∨
    (Returns A ∧ Returns B ∧
      ((∀ x : Point A, Nonwandering x) ∨ (∀ y : Point B, Nonwandering y)))

def primary (n : Nat) (A : Mat d d) (B : Mat e e) : Option Bool :=
  if HeightTwo A ∨ HeightTwo B then some (WanderExtra.test A B)
  else ReturnDecision.stage n A B

theorem primary_sound (h : primary n A B = some v) : v = true ↔ Conjugate A B := by
  unfold primary at h
  split at h
  next p =>
    cases h
    exact WanderExtra.test_iff p
  · exact ReturnDecision.stage_sound h

theorem primary_total (h : Domain A B) :
    ∃ k, ∀ n, k ≤ n → (primary n A B).isSome = true := by
  by_cases quick : HeightTwo A ∨ HeightTwo B
  · exact ⟨0,fun _ _ => by rw [primary,if_pos quick]; rfl⟩
  rcases h with a|b|⟨a,b,w⟩
  · exact (quick (.inl ((height_iff_orbits A).mpr a))).elim
  · exact (quick (.inr ((height_iff_orbits B).mpr b))).elim
  obtain ⟨k,large⟩ := ReturnDecision.eventual_decision a b
    (w.imp antichain_iff.mpr antichain_iff.mpr)
  refine ⟨k,?_⟩
  intro m hm
  obtain ⟨v,hv,_⟩ := large m hm
  rw [primary,if_neg quick,hv]
  rfl

/-! Isolating the recurrent components which are incomparable with every
other recurrent component. This gives a canonical clopen decomposition,
even when the presenting graph includes unused edges. -/
open Components.Component
open Bipartite

def Isolated (C : Component A) : Prop :=
  ∀ D : Component A, C.Precedes D ∨ D.Precedes C → C = D

def color (A : Mat d d) (i : Fin d) : Bool :=
  (all A).any fun C => decide (i ∈ C.members) && (all A).all fun D =>
    decide (C.Precedes D ∨ D.Precedes C → C = D)

theorem color_iff (A : Mat d d) (i : Fin d) :
    color A i = true ↔ ∃ C : Component A, i ∈ C.members ∧ Isolated C := by
  simp only [color,List.any_eq_true,List.all_eq_true,Bool.and_eq_true,decide_eq_true_iff,
    mem_all,true_and,forall_const,Isolated]

private theorem repeated (x : Point A) (f : Nat → Int) :
    ∃ i j : Nat, i < j ∧ vertex x (f i) = vertex x (f j) := by
  obtain ⟨y,hy⟩ := cluster (fun i => x.shift (f i))
  obtain ⟨i,_,hi⟩ := hy 0 0
  obtain ⟨j,hj,h⟩ := hy 0 (i+1)
  have he := (hi 0 (by decide)).symm.trans (h 0 (by decide))
  simp only [Point.shift, Int.add_zero] at he
  exact ⟨i,j,hj,congrArg Arrow.src he⟩

/-- A path meeting one isolated component remains in it for all time.
Repeated vertices far to either side supply the two recurrent endpoints. -/
private theorem inside (x : Point A) {C : Component A} (iso : Isolated C)
    (t : Int) (p : vertex x t ∈ C.members) : C.Contains x := by
  intro k
  obtain ⟨l,m,hl,el⟩ := repeated x (fun i => min t k-i)
  obtain ⟨r,s,hr,er⟩ := repeated x (fun i => max t k+i)
  have a := along x (show min t k-m < min t k-l by omega)
  have b := along x (show max t k+r < max t k+s by omega)
  rw [el] at a
  rw [er] at b
  have u : vertex x (min t k-m) ∈ (atVertex a).members := mem_vertices.mpr ⟨a,a⟩
  have w : vertex x (max t k+s) ∈ (atVertex b).members := mem_vertices.mpr ⟨b,b⟩
  have eq := iso _ (.inr ((precedes_iff u p).mpr (along _ (by omega))))
  have eq' := iso _ (.inl ((precedes_iff p w).mpr (along _ (by omega))))
  rw [← eq] at u
  rw [← eq'] at w
  rw [based p]
  exact mem_vertices.mpr ⟨(internal p u).trans (along _ (by omega)),
    (along x (show k < max t k+s by omega)).trans (internal w p)⟩

def side (x : Point A) := color A (vertex x 0)

theorem color_side (x : Point A) (i : Int) : color A (vertex x i) = side x := by
  apply Bool.eq_iff_iff.mpr
  rw [side,color_iff,color_iff]
  constructor
  · rintro ⟨C,p,h⟩
    exact ⟨C,inside x h i p 0,h⟩
  · rintro ⟨C,p,h⟩
    exact ⟨C,inside x h 0 p i,h⟩

private theorem side_forward (F : BlockIso A B) (x : Point A) (h : side x = true) :
    side (F.act x) = true := by
  obtain ⟨C,p,i⟩ := (color_iff _ _).mp h
  refine (color_iff _ _).mpr ⟨image F C,image_contains F (inside x i 0 p) 0,?_⟩
  intro D
  obtain ⟨E,rfl⟩ := (image_bijection F).2 D
  rw [image_order,image_order]
  exact fun q => congrArg (image F) (i E q)

theorem side_map (F : BlockIso A B) (x : Point A) : side (F.act x) = side x := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => by simpa only [BlockIso.flip,F.left] using side_forward F.flip _ h,
    side_forward F x⟩

/-- The subshift with the indicated color. Only source rows are tested:
the target of every edge in a point is the source of the following edge. -/
def part (A : Mat d d) (b : Bool) : Mat d d :=
  Mat.fromRows (fun i j => if color A i = b then (mult A i j : Int) else 0)
    (by intro i j; dsimp only; split <;> omega)

theorem part_mult (A : Mat d d) (b : Bool) (i j) :
    mult (part A b) i j = if color A i = b then mult A i j else 0 := by
  rw [mult,part,Mat.fromRows_unit]
  split <;> simp

variable {b : Bool}

private theorem src_color (a : Arrow (part A b)) : color A a.src = b := by
  have pos := Nat.zero_lt_of_lt a.copy.isLt
  rw [part_mult] at pos
  split at pos
  · assumption
  · omega

def includeEdge (a : Arrow (part A b)) : Arrow A :=
  ⟨a.src,a.dst,⟨a.copy.val,by
    apply Nat.lt_of_lt_of_le a.copy.isLt
    rw [part_mult,if_pos (src_color a)]; exact Nat.le_refl _⟩⟩

private theorem inc_inj : Function.Injective (includeEdge (A := A) (b := b)) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ eq
  have s : i = i' := congrArg Arrow.src eq
  have t : j = j' := congrArg Arrow.dst eq
  subst i' j'
  have e : k.val = k'.val := congrArg (fun z => z.copy.val) eq
  rw [Fin.ext e]

def embed (x : Point (part A b)) : Point A :=
  ⟨fun i => includeEdge (x.word i),x.next⟩

theorem embed_injective : Function.Injective (embed (A := A) (b := b)) := by
  intro x y he
  apply Point.ext
  funext i
  exact inc_inj (congrArg (fun z : Point A => z.word i) he)

theorem side_embed (x : Point (part A b)) : side (embed x) = b := src_color (x.word 0)

def project (x : Point A) (p : side x = b) : Point (part A b) where
  word i := ⟨(x.word i).src,(x.word i).dst,⟨(x.word i).copy.val,by
    have col : color A (x.word i).src = b := (color_side x i).trans p
    rw [part_mult,if_pos col]
    exact (x.word i).copy.isLt⟩⟩
  next := x.next

theorem embed_project (x : Point A) (p : side x = b) : embed (project x p) = x := rfl

theorem embed_iff (x : Point A) : side x = b ↔ ∃ y : Point (part A b), embed y = x :=
  ⟨fun p => ⟨project x p,rfl⟩,by rintro ⟨y,rfl⟩; exact side_embed y⟩

/-- All points in the isolated part are nonwandering in that subshift. -/
theorem isolated_nonwandering (x : Point (part A true)) : Nonwandering x := by
  obtain ⟨C,p,h⟩ := (color_iff _ _).mp (side_embed x)
  have hw := (inside (embed x) h 0 p).nonwandering
  apply nonwandering_iff.mpr
  intro r
  obtain ⟨z,i,j,lt,a,b⟩ := nonwandering_iff.mp hw r
  have eq : vertex (embed x) 0 = vertex z i := by
    have t := a 0 (by simp)
    simp only [Point.shift, Int.add_zero] at t
    exact congrArg Arrow.src t
  have col : side z = true := by
    rw [← color_side z i, ← eq]
    exact side_embed x
  refine ⟨project z col,i,j,lt,?_,?_⟩
  · exact fun k hk => inc_inj (a k hk)
  · exact fun k hk => inc_inj (b k hk)

private def restrict (F : BlockIso A B) (b : Bool) (x : Point (part A b)) : Point (part B b) :=
  project (F.act (embed x)) ((side_map F _).trans (side_embed x))

private theorem restrict_local (F : BlockIso A B) (b : Bool) :
    Local F.m (restrict F b) := by
  intro x y i j h
  exact inc_inj (F.forward (embed x) (embed y) i j
    (fun k l u => congrArg includeEdge (h k l u)))

theorem part_conjugate (h : Conjugate A B) (b : Bool) : Conjugate (part A b) (part B b) := by
  obtain ⟨F⟩ := block_iff.mpr h
  refine block_iff.mp ⟨⟨restrict F b,restrict F.flip b,?_,?_,F.m,F.n,
    restrict_local F b,restrict_local F.flip b⟩⟩
  · intro x
    exact embed_injective (F.left (embed x))
  · intro y
    exact embed_injective (F.right (embed y))

private def glue (F : ∀ b, BlockIso (part A b) (part B b)) (x : Point A) : Point B :=
  embed ((F (side x)).act (project x rfl))

private theorem glue_at (F : ∀ b, BlockIso (part A b) (part B b)) (x : Point A)
    (p : side x = b) : glue F x = embed ((F b).act (project x p)) := by
  subst b
  rfl

private theorem glue_embed (F : ∀ b, BlockIso (part A b) (part B b))
    (x : Point (part A b)) : glue F (embed x) = embed ((F b).act x) := by
  rw [glue_at F _ (side_embed x)]
  rfl

private theorem glue_cancel (F : ∀ b, BlockIso (part A b) (part B b)) (x : Point A) :
    glue (fun b => (F b).flip) (glue F x) = x := by
  rw [glue_at F x rfl,glue_embed]
  change embed ((F _).inv ((F _).act _)) = _
  rw [BlockIso.left]
  rfl

private def radius (F : ∀ b, BlockIso (part A b) (part B b)) :=
  max (F true).m (F false).m

private theorem glue_local (F : ∀ b, BlockIso (part A b) (part B b)) :
    Local (radius F) (glue F) := by
  intro x y i j h
  have same : side y = side x := by
    rw [← color_side y j,← color_side x i]
    have eq := h 0 (by omega) (by omega)
    rw [Int.add_zero,Int.add_zero] at eq
    exact congrArg (color A) (congrArg Arrow.src eq.symm)
  rw [glue_at F x rfl,glue_at F y same]
  apply congrArg includeEdge
  apply (F _).forward
  intro k lo hi
  have le : (F (side x)).m ≤ radius F := by
    unfold radius
    cases side x <;> omega
  exact inc_inj (h k (by omega) (by omega))

theorem split_iff : Conjugate A B ↔ ∀ b, Conjugate (part A b) (part B b) := by
  refine ⟨part_conjugate,?_⟩
  intro h
  let F := fun b => Classical.choice (block_iff.mpr (h b))
  let G := fun b => (F b).flip
  exact block_iff.mp ⟨⟨glue F,glue G,glue_cancel F,glue_cancel G,
    radius F,radius G,glue_local F,glue_local G⟩⟩

/-- The isolated recurrent components satisfy the return promise on both
sides. For the remaining subshifts the finite-orbit condition is required
on only one side. There is no prescribed bound on periods of the isolated
components, or on the number of wandering orbits. -/
def SplitDomain (A : Mat d d) (B : Mat e e) : Prop :=
  Returns (part A true) ∧ Returns (part B true) ∧
  ((FiniteOrbits (part A false) ∧ PeriodicFixed (part A false)) ∨
    (FiniteOrbits (part B false) ∧ PeriodicFixed (part B false)))

/-- The two original domains together with the domain of the canonical
decomposition. -/
def Combined (A : Mat d d) (B : Mat e e) : Prop := Domain A B ∨ SplitDomain A B

private theorem orbits_transport (h : Conjugate A B) :
    (FiniteOrbits A ∧ PeriodicFixed A) ↔ (FiniteOrbits B ∧ PeriodicFixed B) := by
  rw [← height_iff_orbits,← height_iff_orbits,WanderExtra.height_conjugate h]

private theorem nw_transport (h : Conjugate A B) :
    (∀ x : Point A, Nonwandering x) ↔ (∀ y : Point B, Nonwandering y) := by
  obtain ⟨F⟩ := block_iff.mpr h
  constructor
  · intro p y
    simpa only [F.right] using (nonwandering_map_iff F).mpr (p (F.inv y))
  · exact fun q x => (nonwandering_map_iff F).mp (q (F.act x))

theorem combined_transport {f g : Nat} {C : Mat f f} {D : Mat g g}
    (h : Conjugate A C) (k : Conjugate B D) : Combined A B ↔ Combined C D := by
  unfold Combined Domain SplitDomain
  rw [orbits_transport h,orbits_transport k,nw_transport h,nw_transport k,
    ReturnDecision.returns_iff h,ReturnDecision.returns_iff k,
    ReturnDecision.returns_iff (part_conjugate h true),
    ReturnDecision.returns_iff (part_conjugate k true),
    orbits_transport (part_conjugate h false),orbits_transport (part_conjugate k false)]

private def both : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

private theorem both_spec {P Q : Prop} {p q : Option Bool}
    (fp : ∀ a, p = some a → (a = true ↔ P))
    (fq : ∀ a, q = some a → (a = true ↔ Q))
    (h : both p q = some v) : v = true ↔ P ∧ Q := by
  cases p with
  | none =>
    cases q with
    | none => contradiction
    | some b =>
      cases b
      · cases h; rw [← fq false rfl]; simp
      · contradiction
  | some a =>
    rw [← fp a rfl]
    cases a
    · cases h; simp
    · cases q with
      | none => contradiction
      | some b =>
        rw [← fq b rfl]
        cases b <;> cases h <;> simp

def splitStage (n : Nat) (A : Mat d d) (B : Mat e e) : Option Bool :=
  both (primary n (part A false) (part B false)) (primary n (part A true) (part B true))

theorem splitStage_sound (h : splitStage n A B = some v) : v = true ↔ Conjugate A B := by
  rw [split_iff]
  exact (both_spec (fun _ => primary_sound) (fun _ => primary_sound) h).trans
    ⟨fun ⟨a,b⟩ c => by cases c; exact a; exact b,fun f => ⟨f false,f true⟩⟩

theorem splitStage_total (h : SplitDomain A B) :
    ∃ k, ∀ n, k ≤ n → (splitStage n A B).isSome = true := by
  obtain ⟨a,b,q⟩ := h
  obtain ⟨i,u⟩ := primary_total (A := part A false) (B := part B false)
    (q.elim Or.inl (fun w => .inr (.inl w)))
  obtain ⟨j,w⟩ := primary_total (A := part A true) (B := part B true)
    (.inr (.inr ⟨a,b,.inl isolated_nonwandering⟩))
  refine ⟨max i j,?_⟩
  intro m le
  obtain ⟨r,er⟩ := Option.isSome_iff_exists.mp (u m (by omega))
  obtain ⟨s,es⟩ := Option.isSome_iff_exists.mp (w m (by omega))
  rw [splitStage,er,es]
  cases r <;> cases s <;> rfl

/-- This function is total on unrestricted matrices. No decomposition
or evidence about the return maps is supplied to the algorithm. -/
def stage (n : Nat) (A : Mat d d) (B : Mat e e) : Option Bool :=
  match primary n A B with
  | some val => some val
  | none => splitStage n A B

theorem stage_sound (h : stage n A B = some v) : v = true ↔ Conjugate A B := by
  unfold stage at h
  split at h
  next p => cases h; exact primary_sound p
  · exact splitStage_sound h

theorem stage_total (h : Combined A B) :
    ∃ k, ∀ n, k ≤ n → (stage n A B).isSome = true := by
  rcases h with p|p
  · obtain ⟨k,s⟩ := primary_total p
    refine ⟨k,?_⟩
    intro m le
    obtain ⟨_,r⟩ := Option.isSome_iff_exists.mp (s m le)
    rw [stage,r]
    rfl
  · obtain ⟨k,s⟩ := splitStage_total p
    refine ⟨k,?_⟩
    intro m le
    unfold stage
    split
    · rfl
    · exact s m le

theorem eventual_decision (h : Combined A B) :
    ∃ k, ∀ m, k ≤ m → ∃ v, stage m A B = some v ∧ (v = true ↔ Conjugate A B) := by
  obtain ⟨k,u⟩ := stage_total h
  refine ⟨k,?_⟩
  intro m le
  obtain ⟨v,e⟩ := Option.isSome_iff_exists.mp (u m le)
  exact ⟨v,e,stage_sound e⟩

/-- Only the termination proof depends on the promise. In particular
the program does not destruct a proof of the disjunction to choose
a branch. -/
def firstAnswer (A : Mat d d) (B : Mat e e) (h : Combined A B) :
    {n // (stage n A B).isSome = true} :=
  ReturnDecision.first (fun i => (stage i A B).isSome)
    (by obtain ⟨k,t⟩ := stage_total h; exact ⟨k,t k (Nat.le_refl _)⟩) 0 (by intros; omega)

def check (A : Mat d d) (B : Mat e e) (h : Combined A B) : Bool :=
  (stage (firstAnswer A B h).val A B).getD false

theorem correct (h : Combined A B) : check A B h = true ↔ Conjugate A B := by
  obtain ⟨v,e⟩ := Option.isSome_iff_exists.mp (firstAnswer A B h).property
  rw [check,e]
  exact stage_sound e

def decideConjugate (h : Combined A B) : Decidable (Conjugate A B) :=
  decidable_of_iff (check A B h = true) (correct h)

def decideStrong (h : Combined A B) : Decidable (Strong A B) :=
  decidable_of_iff (check A B h = true) ((correct h).trans AllSFT.conjugate_iff)

/-- Direct interface for the original two domains without a choice
of branch or extra hypotheses on the canonical decomposition. -/
def decideOnDomain (h : Domain A B) : Decidable (Conjugate A B) :=
  decideConjugate (.inl h)

end SFTDimension.WanderReturn
