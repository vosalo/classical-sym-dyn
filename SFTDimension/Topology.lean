import SFTDimension.OrbitCount

/-!
Product topology on a two-sided edge shift. Cylinders on the integer
intervals [-r,r] form a basis, since every finite collection of coordinates
is contained in one such interval. A diagonal argument gives compactness
and a uniform radius for continuous maps commuting with the one-step
shift. This uses the finite alphabet of actual numbered arrows, without
a mixing or nonemptiness hypothesis.
-/

namespace SFTDimension.Topology
open Bipartite

variable {d e : Nat} {A : Mat d d} {B : Mat e e}
variable {r s : Nat} {x y z : Point A}

/-- The cylinder of radius r about x, evaluated at y. -/
def Agree (r : Nat) (x y : Point A) : Prop :=
  ∀ i : Int, i.natAbs ≤ r → x.word i = y.word i

theorem Agree.refl (r : Nat) (x : Point A) : Agree r x x := fun _ _ => rfl

theorem Agree.symm (h : Agree r x y) : Agree r y x := fun i hi => (h i hi).symm

theorem Agree.trans (h : Agree r x y) (g : Agree r y z) : Agree r x z :=
  fun i hi => (h i hi).trans (g i hi)

theorem Agree.trim (h : Agree r x y) (hs : s ≤ r) : Agree s x y :=
  fun i hi => h i (Nat.le_trans hi hs)

def Open (U : Point A → Prop) : Prop :=
  ∀ x, U x → ∃ r : Nat, ∀ y, Agree r x y → U y

def Continuous (F : Point A → Point B) : Prop :=
  ∀ U : Point B → Prop, Open U → Open (fun x => U (F x))

theorem open_all (A : Mat d d) : Open (fun _ : Point A => True) :=
  fun _ _ => ⟨0,fun _ _ => trivial⟩

theorem open_inter {U V : Point A → Prop} (hu : Open U) (hv : Open V) :
    Open (fun x => U x ∧ V x) := by
  intro x hx
  obtain ⟨m,hm⟩ := hu x hx.1
  obtain ⟨n,hn⟩ := hv x hx.2
  exact ⟨m+n, fun y h => ⟨hm y (h.trim (by omega)), hn y (h.trim (by omega))⟩⟩

theorem open_union {ι : Type} (U : ι → Point A → Prop) (ho : ∀ i, Open (U i)) :
    Open (fun x => ∃ i, U i x) := by
  rintro x ⟨i,hi⟩
  obtain ⟨m,hm⟩ := ho i x hi
  exact ⟨m,fun y hy => ⟨i,hm y hy⟩⟩

theorem open_cylinder (r : Nat) (x : Point A) : Open (Agree r x) :=
  fun _ h => ⟨r,fun _ g => h.trans g⟩

theorem open_coordinate (i : Int) (a : Arrow A) :
    Open (fun x : Point A => x.word i = a) :=
  fun _ h => ⟨i.natAbs,fun _ g => (g i (Nat.le_refl _)).symm.trans h⟩

/-- Finite-coordinate cylinders give the same topology. -/
theorem finite_basis (U : Point A → Prop) :
    Open U ↔ ∀ x, U x → ∃ l : List Int, ∀ y : Point A,
      (∀ i ∈ l, x.word i = y.word i) → U y := by
  constructor
  · intro hu x hx
    obtain ⟨r,hr⟩ := hu x hx
    refine ⟨(List.range (2*r+1)).map (fun i : Nat => (i : Int) - r), ?_⟩
    intro y hy
    apply hr
    intro i hi
    apply hy
    exact List.mem_map.mpr ⟨(i+r).toNat, List.mem_range.mpr (by omega), by omega⟩
  · intro h x hx
    obtain ⟨l,hl⟩ := h x hx
    have bound (ls : List Int) : ∃ r : Nat, ∀ i ∈ ls, i.natAbs ≤ r := by
      induction ls with
      | nil => exact ⟨0, by simp⟩
      | cons i ls ih =>
        obtain ⟨n,hn⟩ := ih
        refine ⟨n+i.natAbs,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · omega
        · have := hn j hj; omega
    obtain ⟨r,hr⟩ := bound l
    exact ⟨r,fun y hy => hl y (fun i hi => hy i (hr i hi))⟩

/-! Diagonal extraction works both for infinite subsequences and for
sets that cannot be covered by finitely many members of a fixed cover.
Only closure of the discarded sets under subsets and finite unions is
needed. -/

variable {X : Type}

private structure SmallSets (X : Type) where
  small : (X → Prop) → Prop
  empty : small (fun _ => False)
  sub : ∀ {P Q}, (∀ t, P t → Q t) → small Q → small P
  union : ∀ {P Q}, small P → small Q → small (fun t => P t ∨ Q t)

private theorem refine_letter (I : SmallSets X) (f : X → Point A)
    (P : X → Prop) (hp : ¬ I.small P) (i : Int) :
    ∃ a : Arrow A, ¬ I.small (fun t => P t ∧ (f t).word i = a) := by
  apply Classical.byContradiction
  intro no
  have slice (a : Arrow A) : I.small (fun t => P t ∧ (f t).word i = a) :=
    Classical.byContradiction (fun h => no ⟨a,h⟩)
  have many (l : List (Arrow A)) :
      I.small (fun t => P t ∧ (f t).word i ∈ l) := by
    induction l with
    | nil => exact I.sub (fun _ h => by simp at h) I.empty
    | cons a l ih =>
      apply I.sub _ (I.union (slice a) ih)
      intro t ht
      rcases List.mem_cons.mp ht.2 with he | he
      · exact .inl ⟨ht.1,he⟩
      · exact .inr ⟨ht.1,he⟩
  exact hp (I.sub (fun _ h => ⟨h,OrbitCount.mem_alphabet _⟩) (many (OrbitCount.alphabet A)))


private theorem diagonal (I : SmallSets X) (f : X → Point A)
    (proper : ¬ I.small (fun _ => True)) :
    ∃ x : Point A, ∀ r : Nat, ∃ P : X → Prop, ¬ I.small P ∧ ∀ t, P t → Agree r x (f t) := by
  let Cell := {P : X → Prop // ¬ I.small P}
  have step (n : Nat) (C : Cell) : ∃ D : Cell,
      (∀ t, D.val t → C.val t) ∧
      ∀ t u, D.val t → D.val u → ∀ i : Int, i.natAbs = n → (f t).word i = (f u).word i := by
    obtain ⟨a,ha⟩ := refine_letter I f C.val C.property n
    obtain ⟨b,hb⟩ := refine_letter I f _ ha (-↑n)
    refine ⟨⟨_,hb⟩,fun _ h => h.1.1,?_⟩
    intro t u ht hu i hi
    rcases Int.natAbs_eq_iff.mp hi with rfl | rfl
    · exact ht.1.2.trans hu.1.2.symm
    · exact ht.2.trans hu.2.symm
  let C : Nat → Cell :=
    Nat.rec ⟨_,proper⟩ (fun n c => Classical.choose (step n c))
  have nested (n : Nat) (t : X) (h : (C (n+1)).val t) : (C n).val t :=
    (Classical.choose_spec (step n (C n))).1 t h
  have earlier {m n : Nat} (h : m ≤ n) {t : X} (ht : (C n).val t) : (C m).val t := by
    induction h with
    | refl => exact ht
    | @step n _ ih => exact ih (nested n t ht)
  have samples (n : Nat) : ∃ t, (C n).val t := by
    apply Classical.byContradiction
    intro no
    exact (C n).property (I.sub (fun t h => no ⟨t,h⟩) I.empty)
  let pick (n : Nat) := Classical.choose (samples n)
  have picked (n : Nat) : (C n).val (pick n) := Classical.choose_spec (samples n)
  let w (i : Int) := (f (pick (i.natAbs+1))).word i
  have same (r : Nat) (t : X) (ht : (C (r+1)).val t) (i : Int) (hi : i.natAbs ≤ r) :
      w i = (f t).word i :=
    (Classical.choose_spec (step i.natAbs (C i.natAbs))).2
      _ t (picked (i.natAbs+1)) (earlier (Nat.succ_le_succ hi) ht) i rfl
  have legal (i : Int) : (w i).dst = (w (i+1)).src := by
    let r := i.natAbs + (i+1).natAbs
    have e := same r (pick (r+1)) (picked (r+1))
    rw [e i (by unfold r; omega), e (i+1) (by unfold r; omega)]
    exact (f _).next i
  exact ⟨⟨w,legal⟩, fun r => ⟨_, (C (r+1)).property, same r⟩⟩

/-- Every sequence has a cluster point, with arbitrarily late visits
to each centered cylinder. -/
theorem cluster (f : Nat → Point A) :
    ∃ x : Point A, ∀ r n : Nat, ∃ t, n ≤ t ∧ Agree r x (f t) := by
  let I : SmallSets Nat := {
    small := fun P => ∃ n, ∀ t, P t → t < n
    empty := ⟨0,fun _ h => h.elim⟩
    sub := by
      rintro P Q h ⟨n,hn⟩
      exact ⟨n,fun t ht => hn t (h t ht)⟩
    union := by
      rintro P Q ⟨m,hm⟩ ⟨n,hn⟩
      refine ⟨m+n,?_⟩
      rintro t (ht | ht)
      · have := hm t ht; omega
      · have := hn t ht; omega }
  have proper : ¬ I.small (fun _ => True) := by
    rintro ⟨n,hn⟩
    exact Nat.lt_irrefl _ (hn n trivial)
  obtain ⟨x,hx⟩ := diagonal I f proper
  refine ⟨x,?_⟩
  intro r n
  obtain ⟨P,hp,ha⟩ := hx r
  apply Classical.byContradiction
  intro no
  exact hp ⟨n,fun t ht => Nat.lt_of_not_ge (fun h => no ⟨t,h,ha t ht⟩)⟩

/-- Compactness in the open-cover sense. No enumerability assumption
is made on the cover. -/
theorem compact {ι : Type} (U : ι → Point A → Prop) (ho : ∀ i, Open (U i))
    (cover : ∀ x, ∃ i, U i x) : ∃ l : List ι, ∀ x, ∃ i ∈ l, U i x := by
  let I : SmallSets (Point A) := {
    small := fun P => ∃ l : List ι, ∀ x, P x → ∃ i ∈ l, U i x
    empty := ⟨[], fun _ h => h.elim⟩
    sub := by
      rintro P Q h ⟨l,hl⟩
      exact ⟨l,fun x hx => hl x (h x hx)⟩
    union := by
      rintro P Q ⟨l,hl⟩ ⟨m,hm⟩
      refine ⟨l ++ m,?_⟩
      rintro x (hx | hx)
      · obtain ⟨i,hi,hu⟩ := hl x hx
        exact ⟨i,List.mem_append.mpr (.inl hi),hu⟩
      · obtain ⟨i,hi,hu⟩ := hm x hx
        exact ⟨i,List.mem_append.mpr (.inr hi),hu⟩ }
  apply Classical.byContradiction
  intro no
  have proper : ¬ I.small (fun _ => True) := by
    rintro ⟨l,hl⟩
    exact no ⟨l,fun x => hl x trivial⟩
  obtain ⟨x,hx⟩ := diagonal I id proper
  obtain ⟨i,hi⟩ := cover x
  obtain ⟨r,hr⟩ := ho i x hi
  obtain ⟨P,hp,ha⟩ := hx r
  exact hp ⟨[i],fun y hy => ⟨i,by simp,hr y (ha y hy)⟩⟩

variable {F : Point A → Point B}

/-- Continuity already gives a uniform central modulus. A sequence of
counterexamples with increasing input agreement would cluster at a
point where a single cylinder suffices for both members of the pair. -/
theorem uniform (hc : Continuous F) (s : Nat) :
    ∃ r : Nat, ∀ x y, Agree r x y → Agree s (F x) (F y) := by
  apply Classical.byContradiction
  intro no
  have bad (r : Nat) : ∃ p : Point A × Point A,
      Agree r p.1 p.2 ∧ ¬ Agree s (F p.1) (F p.2) := by
    apply Classical.byContradiction
    intro hn
    apply no
    refine ⟨r,fun x y h => ?_⟩
    exact Classical.byContradiction fun g => hn ⟨(x,y),h,g⟩
  let p (r : Nat) := Classical.choose (bad r)
  obtain ⟨x,hx⟩ := cluster (fun r => (p r).1)
  obtain ⟨r,hr⟩ := hc _ (open_cylinder s (F x)) x (Agree.refl s (F x))
  obtain ⟨t,ht,he⟩ := hx r r
  have h : Agree t (p t).1 (p t).2 ∧ ¬ Agree s (F (p t).1) (F (p t).2) :=
    Classical.choose_spec (bad t)
  exact h.2 ((hr _ he).symm.trans (hr _ (he.trans (h.1.trim ht))))

theorem continuous_of_local (h : Local r F) : Continuous F := by
  intro U hu x hx
  obtain ⟨s,hs⟩ := hu (F x) hx
  refine ⟨r+s,fun y hy => hs (F y) ?_⟩
  intro i hi
  exact h x y i i (fun k lo up => hy (i+k) (by omega))

/-- Commutation is required only at time one. -/
def Commutes (F : Point A → Point B) : Prop :=
  ∀ x, F (x.shift 1) = (F x).shift 1

theorem Commutes.all (h : Commutes F) (x : Point A) (i : Int) :
    F (x.shift i) = (F x).shift i := by
  have pos (n : Nat) (y : Point A) : F (y.shift n) = (F y).shift n := by
    induction n with
    | zero => simp [OrbitCount.shift_zero]
    | succ n ih =>
      rw [Int.natCast_succ, ← OrbitCount.shift_add, h, ih, OrbitCount.shift_add]
  cases i with
  | ofNat n => exact pos n x
  | negSucc n =>
    have he := pos (n+1) (x.shift (Int.negSucc n))
    rw [OrbitCount.shift_add,
      show Int.negSucc n + (↑(n+1) : Int) = 0 by omega, OrbitCount.shift_zero] at he
    rw [he, OrbitCount.shift_add,
      show (↑(n+1) : Int) + Int.negSucc n = 0 by omega, OrbitCount.shift_zero]

theorem local_of_continuous (hc : Continuous F) (ht : Commutes F) :
    ∃ r : Nat, Local r F := by
  obtain ⟨r,hr⟩ := uniform hc 0
  refine ⟨r,?_⟩
  intro x y i j h
  have he := hr (x.shift i) (y.shift j) (fun k hk => h k (by omega) (by omega))
  rw [ht.all, ht.all] at he
  simpa [Point.shift] using he 0 (by decide)

theorem local_iff : (∃ r, Local r F) ↔ Continuous F ∧ Commutes F :=
  ⟨fun ⟨_,h⟩ => ⟨continuous_of_local h, fun x => h.shift x 1⟩,
    fun ⟨hc,ht⟩ => local_of_continuous hc ht⟩

/-- The inverse of a continuous bijection between these shifts is
continuous. Given U about G y, cover the source by U together with
single-coordinate disagreements from y. Compactness leaves only
finitely many coordinates to check. -/
theorem continuous_inverse {G : Point B → Point A} (hc : Continuous F)
    (left : ∀ x, G (F x) = x) (right : ∀ y, F (G y) = y) : Continuous G := by
  intro U hu
  apply (finite_basis _).mpr
  intro y hy
  let V (i : Int) (z : Point A) := U z ∨ (F z).word i ≠ y.word i
  have ho (i : Int) : Open (V i) := by
    intro z hz
    rcases hz with h | h
    · obtain ⟨r,hr⟩ := hu z h
      exact ⟨r,fun w hw => .inl (hr w hw)⟩
    · obtain ⟨r,hr⟩ := hc _ (open_coordinate i ((F z).word i)) z rfl
      exact ⟨r,fun w hw => .inr (fun he => h ((hr w hw).symm.trans he))⟩
  have cover (z : Point A) : ∃ i, V i z := by
    by_cases h : F z = y
    · exact ⟨0,.inl (by rw [← left z, h]; exact hy)⟩
    · apply Classical.byContradiction
      intro no
      apply h
      apply Point.ext
      funext i
      exact Classical.byContradiction fun he => no ⟨i,.inr he⟩
  obtain ⟨l,hl⟩ := compact V ho cover
  refine ⟨l,?_⟩
  intro w hw
  obtain ⟨i,hi,he⟩ := hl (G w)
  rcases he with good | bad
  · exact good
  · rw [right w] at bad
    exact (bad (hw i hi).symm).elim

/-- A homeomorphism of the two edge spaces intertwining the time-one
maps. No local radii or symbolic presentation data are part of it. -/
structure Conjugacy (A : Mat d d) (B : Mat e e) where
  act : Point A → Point B
  inv : Point B → Point A
  left : ∀ x, inv (act x) = x
  right : ∀ y, act (inv y) = y
  forward : Continuous act
  backward : Continuous inv
  time : Commutes act

def Conjugate (A : Mat d d) (B : Mat e e) : Prop := Nonempty (Conjugacy A B)

theorem Conjugacy.inverse_time (H : Conjugacy A B) : Commutes H.inv := by
  intro y
  have he := H.time (H.inv y)
  rw [H.right] at he
  rw [← he, H.left]

def ofBlock (H : BlockIso A B) : Conjugacy A B :=
  ⟨H.act,H.inv,H.left,H.right,continuous_of_local H.forward,
    continuous_of_local H.backward,fun x => H.forward.shift x 1⟩

/-- The local rules can realize the very same two functions. -/
theorem Conjugacy.realized (H : Conjugacy A B) :
    ∃ L : BlockIso A B, L.act = H.act ∧ L.inv = H.inv := by
  obtain ⟨r,hr⟩ := local_of_continuous H.forward H.time
  obtain ⟨s,hs⟩ := local_of_continuous H.backward H.inverse_time
  exact ⟨⟨H.act,H.inv,H.left,H.right,r,s,hr,hs⟩,rfl,rfl⟩

theorem block_iff : Nonempty (BlockIso A B) ↔ Conjugate A B := by
  constructor
  · rintro ⟨L⟩
    exact ⟨ofBlock L⟩
  · rintro ⟨H⟩
    obtain ⟨L,_,_⟩ := H.realized
    exact ⟨L⟩

theorem continuous_bijection_iff :
    Conjugate A B ↔ ∃ F : Point A → Point B,
      Continuous F ∧ Commutes F ∧ Function.Injective F ∧ Function.Surjective F := by
  constructor
  · rintro ⟨H⟩
    refine ⟨H.act,H.forward,H.time,?_,fun y => ⟨H.inv y,H.right y⟩⟩
    intro x z he
    rw [← H.left x, ← H.left z, he]
  · rintro ⟨F,hc,ht,inj,surj⟩
    let G (y : Point B) := Classical.choose (surj y)
    have right (y) : F (G y) = y := Classical.choose_spec (surj y)
    have left (x) : G (F x) = x := inj (right _)
    exact ⟨⟨F,G,left,right,hc,continuous_inverse hc left right,ht⟩⟩

theorem of_strong (h : Strong A B) : Conjugate A B := block_iff.mp h.block


theorem shift_local (A : Mat d d) (t : Int) :
    Local t.natAbs (fun x : Point A => x.shift t) := by
  intro x y i j h
  change x.word (t+i) = y.word (t+j)
  rw [Int.add_comm t i, Int.add_comm t j]
  exact h t (by omega) (by omega)

/-- In particular, the time-one shift is itself a homeomorphism. -/
def translation (A : Mat d d) (t : Int) : Conjugacy A A where
  act x := x.shift t
  inv y := y.shift (-t)
  left x := by rw [OrbitCount.shift_add, Int.add_right_neg, OrbitCount.shift_zero]
  right y := by rw [OrbitCount.shift_add, Int.add_left_neg, OrbitCount.shift_zero]
  forward := continuous_of_local (shift_local A t)
  backward := continuous_of_local (shift_local A (-t))
  time x := (shift_local A t).shift x 1

theorem hausdorff (hne : x ≠ y) :
    ∃ U V : Point A → Prop, Open U ∧ Open V ∧ U x ∧ V y ∧ ∀ z, U z → ¬ V z := by
  have diff : ∃ i, x.word i ≠ y.word i := by
    apply Classical.byContradiction
    intro no
    apply hne
    apply Point.ext
    funext i
    exact Classical.byContradiction fun h => no ⟨i,h⟩
  obtain ⟨i,hi⟩ := diff
  exact ⟨_,_,open_coordinate i (x.word i),open_coordinate i (y.word i),rfl,rfl,
    fun _ hu hv => hi (hu.symm.trans hv)⟩

end SFTDimension.Topology
