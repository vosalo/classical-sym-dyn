import SFTDimension.TopLocalization

/-!
Finite sandwich classification. An ordinary quotient D/F is described
by an explicit finite group Q with forward time. After inverting time
the sandwich of subgroups between loc(F) and loc(D), invariant under
time and its inverse, is represented exactly by subgroups of the stable
finite image, invariant under its permutation. No matrix search.
-/
namespace SFTDimension.LocalizedSandwich
open Lean.Grind BetweenLattices NilpotentTopIso FiniteTimeLocalization AddCommMonoid AddCommGroup

variable {V Q : Type} [IntModule V] [IntModule Q]

/-- Ordinary lattice quotient data. The function p outside D is
irrelevant; all its hypotheses involving x,y require membership of D. -/
structure Data (V Q : Type) [IntModule V] [IntModule Q] where
  D : V → Prop
  F : V → Prop
  T : V → V
  time : Q → Q
  p : V → Q
  elems : List Q
  complete : ∀ q : Q, q ∈ elems
  dgroup : Subgroup D
  fgroup : Subgroup F
  lower : Included F D
  dstable : Stable T D
  fstable : Stable T F
  tlin : Additive T
  timelin : Additive time
  add : ∀ x y, D x → D y → p (x+y) = p x + p y
  eq0 : ∀ x, D x → (p x = 0 ↔ F x)
  onto : ∀ q, ∃ x, D x ∧ p x = q
  commute : ∀ x, D x → p (T x) = time (p x)

namespace Data
variable (d : Data V Q)

def n := d.elems.length
def stableImage (q : Q) : Prop := Image d.time d.n q
def code (x : V) (k : Nat) : Q := iter d.time d.n (d.p (iter d.T k x))

theorem pzero : d.p 0 = 0 := (d.eq0 _ d.dgroup.zero).2 d.fgroup.zero

theorem pneg {x : V} (hx : d.D x) : d.p (-x) = -d.p x := by
  have e := d.add x (-x) hx (d.dgroup.neg hx)
  rw [add_comm x (-x),neg_add_cancel, d.pzero] at e
  grind

theorem piter (x : V) (hx : d.D x) (j : Nat) :
    d.p (iter d.T j x) = iter d.time j (d.p x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iter, d.commute _ (d.dstable.power _ hx), ih]
    rfl

theorem image_code (x : V) (k : Nat) : d.stableImage (d.code x k) := ⟨_,rfl⟩

theorem code_later {x : V} {k : Nat} (hx : d.D (iter d.T k x)) (j : Nat) :
    d.code x (k+j) = iter d.time j (d.code x k) := by
  unfold code
  rw [iter_add, d.piter _ hx, ←iter_add, ←iter_add, Nat.add_comm]

/-- A candidate subgroup of the stable image of ordinary time. -/
structure Valid (H : Q → Prop) : Prop where
  group : Subgroup H
  inside : Included H d.stableImage
  shift_iff : ∀ q, d.stableImage q → (H (d.time q) ↔ H q)

/-- Membership of stable-image points in a valid subgroup is unchanged
by any positive number of steps. -/
theorem valid_power {H : Q → Prop} (h : d.Valid H) {q : Q}
    (hq : d.stableImage q) (j : Nat) : H (iter d.time j q) ↔ H q := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hi : d.stableImage (iter d.time j q) := by
      obtain ⟨x,rfl⟩ := hq
      exact ⟨iter d.time j x, by rw [←iter_add,←iter_add,Nat.add_comm]⟩
    exact (h.shift_iff _ hi).trans ih

def lift (H : Q → Prop) (x : V) : Prop :=
  ∃ k, d.D (iter d.T k x) ∧ H (d.code x k)

theorem lift_stage {H : Q → Prop} (h : d.Valid H)
    {x : V} {k : Nat} (hx : d.D (iter d.T k x)) :
    d.lift H x ↔ H (d.code x k) := by
  constructor
  · rintro ⟨j,hj,e⟩
    by_cases le : j ≤ k
    · rw [show k=j+(k-j) by omega,d.code_later hj]
      exact (d.valid_power h (d.image_code _ _) _).2 e
    · have e' : H (d.code x j) := e
      rw [show j=k+(j-k) by omega,d.code_later hx] at e'
      exact (d.valid_power h (d.image_code _ _) _).1 e'
  · exact fun g => ⟨k,hx,g⟩

/-- The subgroups represented by the finite classification. -/
structure Sandwich (M : V → Prop) : Prop where
  group : Subgroup M
  lower : Included (localized d.T d.F) M
  upper : Included M (localized d.T d.D)
  shift_iff : ∀ x, M (d.T x) ↔ M x

theorem lift_sandwich {H : Q → Prop} (h : d.Valid H) :
    d.Sandwich (d.lift H) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · refine ⟨0,d.dgroup.zero,?_⟩
    unfold code
    rw [iter, d.pzero, (d.timelin.power _).zero]
    exact h.group.zero
  · rintro x y ⟨j,hj,ej⟩ ⟨k,hk,ek⟩
    let l := j+k
    have j' : d.D (iter d.T l x) := by
      unfold l; rw [iter_add]; exact d.dstable.power _ hj
    have k' : d.D (iter d.T l y) := by
      unfold l; rw [Nat.add_comm,iter_add]; exact d.dstable.power _ hk
    refine ⟨l,?_,?_⟩
    · rw [d.tlin.power _ _ _]; exact d.dgroup.add j' k'
    · unfold code
      rw [d.tlin.power _ _ _, d.add _ _ j' k',d.timelin.power _ _ _]
      exact h.group.add ((d.lift_stage h j').mp ⟨j,hj,ej⟩)
        ((d.lift_stage h k').mp ⟨k,hk,ek⟩)
  · rintro x ⟨j,hj,ej⟩
    refine ⟨j,?_,?_⟩
    · rw [(d.tlin.power _).neg]; exact d.dgroup.neg hj
    · unfold code
      rw [(d.tlin.power _).neg,d.pneg hj,(d.timelin.power _).neg]
      exact h.group.neg ej
  · rintro x ⟨j,hj⟩
    refine ⟨j,d.lower hj,?_⟩
    unfold code
    rw [(d.eq0 _ (d.lower hj)).2 hj,(d.timelin.power _).zero]
    exact h.group.zero
  · rintro x ⟨j,hj,_⟩
    exact ⟨j,hj⟩
  · intro x
    constructor
    · rintro ⟨j,hj,ej⟩
      refine ⟨j+1,?_,?_⟩
      · change d.D (d.T (iter d.T j x)); rw [←turn d.T j x]; exact hj
      · change H (iter d.time d.n (d.p (d.T (iter d.T j x))))
        rw [←turn d.T j x]; exact ej
    · rintro ⟨j,hj,ej⟩
      refine ⟨j,by rw [turn]; exact d.dstable hj,?_⟩
      unfold code
      rw [turn,d.commute _ hj,turn]
      exact (h.shift_iff _ (d.image_code _ _)).2 ej


/-- Finite image of a subgroup in the localized sandwich, using
ordinary vectors only. -/
def restrict (M : V → Prop) (q : Q) : Prop :=
  ∃ x, d.D x ∧ M x ∧ d.code x 0 = q

theorem code_add {x y : V} (hx : d.D x) (hy : d.D y) :
    d.code (x+y) 0 = d.code x 0 + d.code y 0 := by
  unfold code
  rw [iter,iter,iter,d.add _ _ hx hy,d.timelin.power _ _ _]

theorem code_neg {x : V} (hx : d.D x) :
    d.code (-x) 0 = -d.code x 0 := by
  unfold code
  rw [iter,iter,d.pneg hx,(d.timelin.power _).neg]

theorem code_time (x : V) (hx : d.D x) (j : Nat) :
    d.code (iter d.T j x) 0 = iter d.time j (d.code x 0) := by
  simpa only [code,iter,Nat.zero_add] using d.code_later (k:=0) hx j

theorem sandwich_time {M : V → Prop} (m : d.Sandwich M) (x : V) (j : Nat) :
    M (iter d.T j x) ↔ M x := by
  induction j with
  | zero => rfl
  | succ j ih => exact (m.shift_iff _).trans ih

theorem restrict_valid {M : V → Prop} (m : d.Sandwich M) :
    d.Valid (d.restrict M) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact ⟨0,d.dgroup.zero,m.group.zero,by unfold code; rw [iter,d.pzero,(d.timelin.power _).zero]⟩
  · rintro _ _ ⟨x,hx,mx,rfl⟩ ⟨y,hy,my,rfl⟩
    exact ⟨x+y,d.dgroup.add hx hy,m.group.add mx my,d.code_add hx hy⟩
  · rintro _ ⟨x,hx,mx,rfl⟩
    exact ⟨-x,d.dgroup.neg hx,m.group.neg mx,d.code_neg hx⟩
  · rintro _ ⟨x,hx,mx,rfl⟩
    exact d.image_code x 0
  · intro q hq
    constructor
    · rintro ⟨y,hy,my,eq⟩
      obtain ⟨r,rr,per⟩ := image_periodic d.elems d.complete d.time hq
      refine ⟨iter d.T (r-1) y,d.dstable.power _ hy,(d.sandwich_time m _ _).mpr my,?_⟩
      rw [d.code_time y hy,eq,turn]
      change iter d.time (r-1+1) q = q
      rwa [show r-1+1=r by omega]
    · rintro ⟨y,hy,my,eq⟩
      exact ⟨d.T y,d.dstable hy,(m.shift_iff _).2 my,by
        change d.code (iter d.T 1 y) 0 = _
        rw [d.code_time y hy,eq]; rfl⟩

/-- Two ordinary points with the same stable-image code differ by
a vector in the localized lower lattice. -/
theorem equal_code_lower {x y : V} (hx : d.D x) (hy : d.D y)
    (e : d.code x 0 = d.code y 0) : localized d.T d.F (x + -y) := by
  have hz : d.D (iter d.T d.n (x + -y)) :=
    d.dstable.power _ (d.dgroup.add hx (d.dgroup.neg hy))
  refine ⟨d.n,(d.eq0 _ hz).1 ?_⟩
  rw [d.piter _ (d.dgroup.add hx (d.dgroup.neg hy)),
      d.add _ _ hx (d.dgroup.neg hy),d.pneg hy,d.timelin.power _ _ _,(d.timelin.power _).neg]
  change d.code x 0 + -(d.code y 0) = 0
  rw [e]; grind

/-- Recover exactly the original subgroup. No choice of common
time or denominators is part of the output data. -/
theorem lift_restrict {M : V → Prop} (m : d.Sandwich M) :
    d.lift (d.restrict M) = M := by
  funext x
  apply propext
  constructor
  · rintro ⟨j,hj,y,hy,my,eq⟩
    have e : d.code (iter d.T j x) 0 = d.code y 0 := eq.symm
    have lo := d.equal_code_lower hj hy e
    have md := m.group.add (m.lower lo) my
    have v : iter d.T j x + -y + y = iter d.T j x := by grind
    rw [v] at md
    exact (d.sandwich_time m x j).1 md
  · intro mx
    obtain ⟨j,hj⟩ := m.upper mx
    exact ⟨j,hj,iter d.T j x,hj,(d.sandwich_time m x j).2 mx,rfl⟩

/-- Conversely no finite-image subgroup is duplicated by pullback. -/
theorem restrict_lift {H : Q → Prop} (h : d.Valid H) :
    d.restrict (d.lift H) = H := by
  funext q
  apply propext
  constructor
  · rintro ⟨x,hx,mx,rfl⟩
    exact (d.lift_stage (k:=0) h hx).1 mx
  · intro hq
    obtain ⟨z,ez⟩ := h.inside hq
    obtain ⟨x,hx,ep⟩ := d.onto z
    have eq : d.code x 0 = q := by unfold code; rw [iter,ep]; exact ez
    exact ⟨x,hx,⟨0,hx,eq.symm ▸ hq⟩,eq⟩

/-- Actual list of residues in the stabilized image, possibly
with duplicates. Its length is the ordinary quotient size bound. -/
def stableList : List Q := d.elems.map (iter d.time d.n)

theorem mem_stableList (q : Q) : q ∈ d.stableList ↔ d.stableImage q := by
  simp only [stableList,List.mem_map,stableImage,Image]
  exact ⟨fun ⟨x,_,e⟩ => ⟨x,e⟩,fun ⟨x,e⟩ => ⟨x,d.complete x,e⟩⟩

end Data

/-- All subsets of a finite list, represented as lists. Duplicates
do not affect soundness or completeness. -/
def subsets {X : Type} : List X → List (List X)
  | [] => [[]]
  | a::l => subsets l ++ (subsets l).map (a::·)

theorem subsets_length {X : Type} (l : List X) :
    (subsets l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [subsets,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]; omega

theorem subsets_complete {X : Type} (l : List X) (H : X → Prop) :
    ∃ s ∈ subsets l, ∀ x, x ∈ s ↔ x ∈ l ∧ H x := by
  classical
  induction l with
  | nil => exact ⟨[],by simp [subsets],by simp⟩
  | cons a l ih =>
    obtain ⟨s,hs,eq⟩ := ih
    by_cases h : H a
    · refine ⟨a::s,by simp [subsets,hs],?_⟩
      intro x
      simp only [List.mem_cons,eq]
      constructor
      · rintro (rfl|e)
        · exact ⟨Or.inl rfl,h⟩
        · exact ⟨Or.inr e.1,e.2⟩
      · rintro ⟨rfl|hl,hx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hl,hx⟩
    · refine ⟨s,by simp [subsets,hs],?_⟩
      intro x
      simp only [List.mem_cons,eq]
      exact ⟨fun e => ⟨Or.inr e.1,e.2⟩,fun ⟨ha,hx⟩ =>
        ⟨ha.resolve_left (fun e => h (e ▸ hx)),hx⟩⟩

namespace Data
variable (d : Data V Q)
variable [BEq Q] [LawfulBEq Q]

/-- Boolean test for a subgroup of the stable image invariant
under forward and backward time. This uses only finite lists
and the supplied arithmetic operations. -/
def validTest (s : List Q) : Bool :=
  s.contains 0 &&
  s.all (fun q => d.stableList.contains q) &&
  s.all (fun q => s.contains (-q)) &&
  s.all (fun q => s.all (fun z => s.contains (q+z))) &&
  d.stableList.all (fun q => s.contains (d.time q) == s.contains q)

omit [IntModule Q] in
private theorem compare_contains (s : List Q) (q z : Q) :
    (s.contains q == s.contains z) = true ↔ (q ∈ s ↔ z ∈ s) := by
  rw [beq_iff_eq,List.contains_eq_mem,List.contains_eq_mem]
  by_cases a : q ∈ s <;> by_cases b : z ∈ s <;> simp [a,b]

theorem validTest_correct (s : List Q) :
    d.validTest s = true ↔ d.Valid (fun q => q ∈ s) := by
  unfold validTest
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
      d.mem_stableList,compare_contains]
  constructor
  · rintro ⟨⟨⟨⟨h0,hs⟩,hn⟩,ha⟩,ht⟩
    exact ⟨⟨h0,fun _ _ hx hy => ha _ hx _ hy,fun _ hx => hn _ hx⟩,fun _ hx => hs _ hx,ht⟩
  · intro h
    exact ⟨⟨⟨⟨h.group.zero,fun _ hx => h.inside hx⟩,fun _ hx => h.group.neg hx⟩,fun _ hx _ hy => h.group.add hx hy⟩,h.shift_iff⟩

def candidates : List (List Q) :=
  (subsets d.stableList).filter d.validTest

theorem candidates_sound {s : List Q} (hs : s ∈ d.candidates) :
    d.Sandwich (d.lift (fun q => q ∈ s)) :=
  d.lift_sandwich ((d.validTest_correct _).1 (List.mem_filter.mp hs).2)

theorem candidates_complete {M : V → Prop} (m : d.Sandwich M) :
    ∃ s ∈ d.candidates, d.lift (fun q => q ∈ s) = M := by
  have v := d.restrict_valid m
  obtain ⟨s,hs,h⟩ := subsets_complete d.stableList (d.restrict M)
  have he : (fun q => q ∈ s) = d.restrict M := by
    funext q; apply propext; rw [h,d.mem_stableList]
    exact ⟨And.right,fun a => ⟨v.inside a,a⟩⟩
  have ht := (d.validTest_correct s).2 (he.symm ▸ v)
  exact ⟨s,List.mem_filter.mpr ⟨hs,ht⟩,he.symm ▸ d.lift_restrict m⟩

omit [LawfulBEq Q] in
theorem candidates_bound : d.candidates.length ≤ 2^d.elems.length := by
  unfold candidates
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [subsets_length,stableList,List.length_map]
  exact Nat.le_refl _

end Data
end SFTDimension.LocalizedSandwich
