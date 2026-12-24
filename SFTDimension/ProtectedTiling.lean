import SFTDimension.RectPositive

/-! Pointwise protection of short weighted letters, including their
multiplicity labels and positions in the original time. -/
namespace SFTDimension.Rectangle
variable {d w : Nat} {A B C : Counts d}

def Names (X : Words A) (i : Int) (e : Edge d) (k : Nat) : Prop :=
  ∃ x, x.edge = e ∧ x.idx = k ∧ X i x

def ShortOnly (w : Nat) (X : Words A) : Prop :=
  ∀ i x, X i x → x.edge.extra < w

/-- Equality of the named start sets, even when the count tables differ. -/
def SameNames (X : Words A) (Y : Words B) : Prop :=
  ∀ i e k, Names X i e k ↔ Names Y i e k

def UsesOnly (allowed : Edge d → Prop) (X : Words A) : Prop :=
  ∀ i x, X i x → allowed x.edge

theorem SameNames.uses {X : Words A} {Y : Words B} {allowed : Edge d → Prop}
    (h : SameNames X Y) (s : UsesOnly allowed X) : UsesOnly allowed Y := by
  intro i y hy
  obtain ⟨x,he,_,hx⟩ := (h i y.edge y.idx).mpr ⟨y,rfl,rfl,hy⟩
  simpa only [he] using s i x hx

theorem SameNames.short {X : Words A} {Y : Words B} (h : SameNames X Y) (s : ShortOnly w X) : ShortOnly w Y := by
  intro i y hy
  obtain ⟨x,he,_,hx⟩ := (h i y.edge y.idx).mpr ⟨y,rfl,rfl,hy⟩
  simpa only [he] using s i x hx

theorem SameNames.symm {X : Words A} {Y : Words B} (h : SameNames X Y) : SameNames Y X :=
  fun i e k => (h i e k).symm

theorem SameNames.trans {X : Words A} {Y : Words B} {Z : Words C}
    (h : SameNames X Y) (g : SameNames Y Z) : SameNames X Z :=
  fun i e k => (h i e k).trans (g i e k)

def Protects (w : Nat) (f : Conj A B) : Prop :=
  (∀ X, Tiled (lab A) X → ShortOnly w X → SameNames X (f.act X)) ∧
  (∀ Y, Tiled (lab B) Y → ShortOnly w Y → SameNames Y (f.inv Y))

theorem Protects.ident (A : Counts d) : Protects w (TilingIso.ident (lab A)) :=
  ⟨fun _ _ _ _ _ _ => Iff.rfl,fun _ _ _ _ _ _ => Iff.rfl⟩

theorem Protects.flip {f : Conj A B} (h : Protects w f) : Protects w f.flip :=
  ⟨h.2,h.1⟩

theorem Protects.comp {f : Conj A B} {g : Conj B C}
    (h : Protects w f) (j : Protects w g) : Protects w (f.thenIso g) := by
  constructor
  · intro X p s
    exact (h.1 X p s).trans (j.1 _ (f.good p) ((h.1 X p s).short s))
  · intro Y p s
    exact (j.2 Y p s).trans (h.2 _ (g.back p) ((j.2 Y p s).short s))

namespace Merge

theorem short_single_idx (c x : Letter A) (h : x.edge.extra < w)
    (late : w ≤ c.edge.extra) (ne : x ≠ c) :
    position (Bundle.single (c:=c) x ne) = x.idx := by
  have he : c.edge ≠ x.edge := by
    intro e
    rw [e] at late
    omega
  simp [position,he]

theorem elementary_avoids_type (a : Good A) (c : Letter A)
    (ne : c.edge.src ≠ c.edge.dst)
    (X : Words A) (s : UsesOnly (fun e => e ≠ c.edge) X) :
    SameNames X ((elementary a c ne).act X) := by
  have absent (i : Int) : ¬ X i c := fun h => s i c h rfl
  have keep (i : Int) (x : Letter A) (hx : X i x) (nx : x ≠ c) :
      position (Bundle.single (c:=c) x nx) = x.idx := by
    simp [position,Ne.symm (s i x hx)]
  intro i e k
  constructor
  · rintro ⟨x,rfl,rfl,hx⟩
    have nx : x ≠ c := fun t => absent i (t ▸ hx)
    let b : Bundle c := .single x nx
    refine ⟨encode a b,rfl,keep i x hx nx,?_⟩
    change pack c X i (decode c (encode a b))
    rw [decode_encode a b]
    exact ⟨hx,absent _⟩
  · rintro ⟨y,hy,hk,hit⟩
    change pack c X i (decode c y) at hit
    have eq := encode_decode a c y
    cases t : decode c y with
    | single x nx =>
      rw [t] at eq
      rw [t] at hit
      have hx := hit.1
      refine ⟨x,?_,?_,hx⟩
      · rw [← eq] at hy
        exact hy
      · rw [← eq] at hk
        exact (keep i x hx nx).symm.trans hk
    | pair x link =>
      rw [t] at hit
      exact (absent i hit.1).elim

theorem elementary_forward_protects (a : Good A) (c : Letter A)
    (ne : c.edge.src ≠ c.edge.dst) (late : w ≤ c.edge.extra)
    (X : Words A) (s : ShortOnly w X) :
    SameNames X ((elementary a c ne).act X) := by
  apply elementary_avoids_type a c ne X
  intro i x hx eq
  have t := s i x hx
  rw [eq] at t
  omega

theorem elementary_backward_protects (a : Good A) (c : Letter A)
    (ne : c.edge.src ≠ c.edge.dst) (late : w ≤ c.edge.extra)
    (Y : Words (changed c)) (s : ShortOnly w Y) :
    SameNames Y ((elementary a c ne).inv Y) := by
  have single (i : Int) (y : Letter (changed c)) (hy : Y i y) :
      ∃ x nx, decode c y = Bundle.single x nx ∧ x.edge = y.edge ∧ x.idx = y.idx := by
    have eq := encode_decode a c y
    cases t : decode c y with
    | single x nx =>
      rw [t] at eq
      have he : x.edge = y.edge := congrArg Letter.edge eq
      have h := s i y hy
      rw [← he] at h
      exact ⟨x,nx,rfl,he,(short_single_idx c x h late nx).symm.trans (congrArg Letter.idx eq)⟩
    | pair x link =>
      rw [t] at eq
      have he := congrArg (fun z : Letter (changed c) => z.edge.extra) eq
      change c.edge.extra + 1 + x.edge.extra = y.edge.extra at he
      have := s i y hy
      omega
  intro i e k
  constructor
  · rintro ⟨y,rfl,rfl,hy⟩
    obtain ⟨x,nx,t,he,hk⟩ := single i y hy
    refine ⟨x,he,hk,?_⟩
    change unpack c (fun j b => Y j (encode a b)) i x
    exact .inl ⟨nx,by change Y i (encode a (.single x nx)); rw [← t,encode_decode]; exact hy⟩
  · rintro ⟨x,rfl,rfl,hx⟩
    change unpack c (fun j b => Y j (encode a b)) i x at hx
    rcases hx with ⟨nx,h⟩ | ⟨eq,y,link,h⟩ | ⟨link,h⟩
    · have hshort : x.edge.extra < w := s i _ h
      exact ⟨encode a (.single x nx),rfl,short_single_idx c x hshort late nx,h⟩
    · have t := s i _ h
      change c.edge.extra + 1 + y.edge.extra < w at t
      omega
    · have t := s (i-c.edge.len) _ h
      change c.edge.extra + 1 + x.edge.extra < w at t
      omega

theorem elementary_protects (a : Good A) (c : Letter A)
    (ne : c.edge.src ≠ c.edge.dst) (late : w ≤ c.edge.extra) :
    Protects w (elementary a c ne) :=
  ⟨fun X _ s => elementary_forward_protects a c ne late X s,
   fun Y _ s => elementary_backward_protects a c ne late Y s⟩

end Merge
end SFTDimension.Rectangle

namespace SFTDimension.Rectangle
variable {d w : Nat} {A B C Z : Counts d}

/-- Composed recoding of an expansion list, selecting copy zero at each
step. -/
inductive ExpansionCode : {A B : Counts d} → List (Edge d) → Conj A B → Prop where
  | done {A : Counts d} : ExpansionCode [] (TilingIso.ident (lab A))
  | step {A Z : Counts d} (i : Edge d) (ok : Good A) (ne : i.src ≠ i.dst)
      (has : 0 < A i) {l : List (Edge d)}
      {f : Conj (changed (⟨i,0,has⟩ : Letter A)) Z} :
      ExpansionCode l f →
      ExpansionCode (i::l) ((Merge.elementary ok ⟨i,0,has⟩ ne).thenIso f)

/-- The expansion preserves the names and start times of any tiling
that avoids the selected edge types. -/
theorem ExpansionCode.avoids {f : Conj A B} {L : List (Edge d)}
    (code : ExpansionCode L f) {allowed : Edge d → Prop}
    (disjoint : ∀ i ∈ L, ¬ allowed i)
    {X : Words A} (s : UsesOnly allowed X) : SameNames X (f.act X) := by
  induction code with
  | done => exact fun _ _ _ => Iff.rfl
  | step i ok ne has code ih =>
    let c : Letter _ := ⟨i,0,has⟩
    have a : SameNames X ((Merge.elementary ok c ne).act X) := by
      apply Merge.elementary_avoids_type
      intro j x hx he
      apply disjoint i (by simp)
      change x.edge = i at he
      rw [← he]
      exact s j x hx
    exact a.trans (ih (fun j hj => disjoint j (by simp [hj])) (a.uses s))

/-- A signed rectangle is realized by two actual expansion lists,
each a permutation of the indicated signed part. -/
def RowCode (P N : List (Edge d)) (f : Conj A B) : Prop :=
  ∃ (Z : Counts d) (g : Conj A Z) (h : Conj B Z) (U V : List (Edge d)),
    U.Perm P ∧ V.Perm N ∧ ExpansionCode U g ∧ ExpansionCode V h ∧
    f = g.thenIso h.flip

/-- Increasing-degree scheduling with pointwise protection retained. -/
theorem scheduled_protected (hb : Good B) (hz : Good Z)
    (L : List (Edge d)) (rect : Rect L)
    (sorted : L.Pairwise (fun i j => i.extra ≤ j.extra))
    (fixedRows : ∀ i ∈ L, ∀ j : Edge d, i.dst = j.src → B j = A j)
    (endpt : ∀ j, Z j = B j + sum A L j)
    (late : ∀ i ∈ L, w ≤ i.extra) :
    ∃ f : Conj B Z, ExpansionCode L f ∧ Protects w f := by
  induction L generalizing B with
  | nil =>
    have he : Z = B := funext (fun j => by simpa [sum] using endpt j)
    subst Z
    exact ⟨_,.done,Protects.ident B⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp sorted
    have ne := rect i (by simp) i (by simp)
    have same (j) : change B i j = change A i j := by
      unfold change produce
      split <;> simp [fixedRows i (by simp)]
    have has : 0 < B i := by
      have hh := no_supply A l i hi
      have e := endpt i
      have g := hz i
      simp only [sum, change, produce, Nat.lt_irrefl, and_false, if_false, if_true] at e
      omega
    let c : Letter B := ⟨i,0,has⟩
    have hc : Good (changed c) := by
      intro j
      have hp : 0 ≤ produce B i j := by unfold produce; split; apply hb; omega
      change 0 ≤ B j + change B i j
      simp only [change]
      split
      · subst j; omega
      · have := hb j; omega
    obtain ⟨f,code,hf⟩ := ih hc
      (fun p hp q hq => rect p (by simp [hp]) q (by simp [hq])) hl
      (by
        intro p hp j hj
        have he := rect i (by simp) p (by simp [hp])
        change B j + change B i j = A j
        rw [untouched _ _ _ (by rw [← hj]; exact he),Int.add_zero]
        exact fixedRows p (by simp [hp]) _ hj)
      (by
        intro j
        change Z j = B j + change B i j + sum A l j
        rw [endpt,sum,same,Int.add_assoc])
      (fun p hp => late p (by simp [hp]))
    exact ⟨_,.step i hb ne has code,(Merge.elementary_protects hb c ne (late i (by simp))).comp hf⟩

theorem schedule_protected (hb : Good B) (hz : Good Z)
    (L : List (Edge d)) (rect : Rect L)
    (fixedRows : ∀ i ∈ L, ∀ j : Edge d, i.dst = j.src → B j = A j)
    (endpt : ∀ j, Z j = B j + sum A L j)
    (late : ∀ i ∈ L, w ≤ i.extra) :
    ∃ (f : Conj B Z) (U : List (Edge d)), U.Perm L ∧ ExpansionCode U f ∧ Protects w f := by
  let le := fun i j : Edge d => decide (i.extra ≤ j.extra)
  have trans : ∀ i j k, le i j → le j k → le i k := by
    simp only [le,decide_eq_true_eq]; intros; omega
  have total : ∀ i j, le i j || le j i := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]; intros; omega
  obtain ⟨f,code,hf⟩ := scheduled_protected (A := A) hb hz (L.mergeSort le)
    (by
      intro i hi j hj
      exact rect i (List.mem_mergeSort.mp hi) j (List.mem_mergeSort.mp hj))
    (by simpa only [le,decide_eq_true_eq] using List.pairwise_mergeSort trans total L)
    (fun i hi => fixedRows i (List.mem_mergeSort.mp hi))
    (by intro j; rw [perm_sum A (List.mergeSort_perm L le),endpt])
    (fun i hi => late i (List.mem_mergeSort.mp hi))
  exact ⟨f,_,List.mergeSort_perm L le,code,hf⟩

theorem signed_rectangle_code (ha : Good A) (hb : Good B)
    (P N : List (Edge d)) (rect : Rect (P ++ N))
    (disjoint : ∀ i ∈ P, i ∉ N)
    (algebra : ∀ j, B j = A j + sum A P j - sum A N j)
    (late : ∀ i ∈ P ++ N, w ≤ i.extra) :
    ∃ f : Conj A B, RowCode P N f ∧ Protects w f := by
  let Z := fun j => A j + sum A P j
  have eq (j) : Z j = B j + sum A N j := by rw [algebra,Int.sub_add_cancel]
  have hz : Good Z := by
    intro j
    by_cases h : j ∈ P
    · rw [eq]; exact Int.add_nonneg (hb _) (not_consumed ha N j (disjoint j h))
    · exact Int.add_nonneg (ha _) (not_consumed ha P j h)
  obtain ⟨f,U,pu,cu,hf⟩ := schedule_protected (A := A) ha hz P
    (fun i hi j hj => rect i (by simp [hi]) j (by simp [hj]))
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun i hi => late i (by simp [hi]))
  obtain ⟨g,V,pv,cv,hg⟩ := schedule_protected (A := A) hb hz N
    (fun i hi j hj => rect i (by simp [hi]) j (by simp [hj]))
    (by
      intro i hi j hj
      have neq (k) (hk : k ∈ P ++ N) : k.src ≠ j.src := by
        rw [← hj]; exact rect k hk i (by simp [hi])
      rw [algebra,untouched_sum A P j (fun k hk => neq k (by simp [hk])),
          untouched_sum A N j (fun k hk => neq k (by simp [hk]))]
      simp) eq (fun i hi => late i (by simp [hi]))
  exact ⟨_,⟨Z,f,g,U,V,pu,pv,cu,cv,rfl⟩,hf.comp hg.flip⟩

theorem signed_rectangle_protected (ha : Good A) (hb : Good B)
    (P N : List (Edge d)) (rect : Rect (P ++ N))
    (disjoint : ∀ i ∈ P, i ∉ N)
    (algebra : ∀ j, B j = A j + sum A P j - sum A N j)
    (late : ∀ i ∈ P ++ N, w ≤ i.extra) :
    ∃ f : Conj A B, Protects w f := by
  obtain ⟨f,_,hf⟩ := signed_rectangle_code ha hb P N rect disjoint algebra late
  exact ⟨f,hf⟩

namespace Positive.Coeff
variable {Y : Counts d} {n : Nat}

/-- A signed long row rectangle gives a conjugacy fixing all named starts
of short-only tilings in both directions. -/
theorem protected_conjugacy (a : Apply A B Y n) (r : SignedRect Y)
    (ha : Good A) (hb : Good B) (late : ∀ i : Edge d, i.extra < w → Y i = 0) :
    ∃ f : Conj A B, Protects w f := by
  apply signed_rectangle_protected ha hb (pos Y n) (neg Y n)
    (rect a r) (disjoint Y n) (algebra a)
  intro i hi
  apply Classical.byContradiction; intro h
  exact ((support a i).mp hi) (late i (by omega))

end Positive.Coeff
end SFTDimension.Rectangle

namespace SFTDimension.Rectangle
variable {d w : Nat} {A B C : Counts d}

/-- Reflect actual starts, reversing directed edges but keeping their names. -/
def reflectWords (X : Words A) : Words (transpose A) :=
  fun i y => X (-i - y.edge.len) (reverseLetter y)

theorem reflectWords_short {X : Words A} (h : ShortOnly w X) :
    ShortOnly w (reflectWords X) := by
  intro i y hy
  exact h _ _ hy

theorem SameNames.reflect {X : Words A} {Y : Words B} (h : SameNames X Y) :
    SameNames (reflectWords X) (reflectWords Y) := by
  have names {D : Counts d} (U : Words D) (i : Int) (e : Edge d) (k : Nat) :
      Names (reflectWords U) i e k ↔ Names U (-i-e.len) e.rev k := by
    constructor
    · rintro ⟨y,rfl,rfl,hy⟩
      exact ⟨reverseLetter y,rfl,rfl,hy⟩
    · rintro ⟨x,he,hk,hx⟩
      refine ⟨reverseLetter x,?_,hk,?_⟩
      · rw [show (reverseLetter x).edge = x.edge.rev from rfl,he,Edge.rev_rev]
      · change U (-i - x.edge.rev.len) x
        rw [he,Edge.rev_rev]
        exact hx
  intro i e k
  rw [names,names]
  exact h _ _ _

/-- The reflected construction is involutive on the named starts. -/
theorem reflectWords_twice {X : Words A} :
    SameNames X (reflectWords (reflectWords X)) := by
  intro i e k
  constructor
  · rintro ⟨x,rfl,rfl,hx⟩
    refine ⟨reverseLetter (reverseLetter x),rfl,rfl,?_⟩
    change X (-(-i-x.edge.len)-x.edge.len) x
    rwa [show -(-i-x.edge.len)-x.edge.len = i by omega]
  · rintro ⟨x,rfl,rfl,hx⟩
    refine ⟨reverseLetter (reverseLetter x),rfl,rfl,?_⟩
    change X (-(-i-x.edge.len)-x.edge.len) (reverseLetter (reverseLetter x)) at hx
    rwa [show -(-i-x.edge.len)-x.edge.len = i by omega] at hx

/-- The specific column recoding obtained by reversing a row code. -/
def columnMap (f : Conj (transpose A) (transpose B))
    {u v : Nat} (hu : Bounded (lab A) u) (hv : Bounded (lab B) v) : Conj A B :=
  let ha : Bounded (lab (transpose A)) u := fun x => hu (reverseLetter x)
  let hb : Bounded (lab (transpose B)) v := fun x => hv (reverseLetter x)
  ((undoTranspose A).flip.thenIso (f.reverse ha hb)).thenIso (undoTranspose B)

theorem columnMap_protects (f : Conj (transpose A) (transpose B))
    {u v : Nat} (hu : Bounded (lab A) u) (hv : Bounded (lab B) v)
    (hf : Protects w f) : Protects w (columnMap f hu hv) := by
  constructor
  · intro X p s
    have q : Tiled (lab (transpose A)) (reflectWords X) :=
      ((undoTranspose A).back p).reverse
    have t := hf.1 _ q (reflectWords_short s)
    change SameNames X (reflectWords (f.act (reflectWords X)))
    exact reflectWords_twice.trans t.reflect
  · intro Y p s
    have q : Tiled (lab (transpose B)) (reflectWords Y) :=
      ((undoTranspose B).back p).reverse
    have t := hf.2 _ q (reflectWords_short s)
    change SameNames Y (reflectWords (f.inv (reflectWords Y)))
    exact reflectWords_twice.trans t.reflect

theorem column_protected (a : ∃ n, Bounded (lab A) n)
    (b : ∃ n, Bounded (lab B) n)
    (h : ∃ f : Conj (transpose A) (transpose B), Protects w f) :
    ∃ f : Conj A B, Protects w f := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  obtain ⟨f,hf⟩ := h
  exact ⟨_,columnMap_protects f hu hv hf⟩

namespace Positive.Coeff
variable {Y : Counts d} {n : Nat}

/-- Column version, with the time reversal and names explicitly checked. -/
theorem protected_column (a : Apply (transpose A) (transpose B) Y n)
    (r : SignedRect Y) (ha : Good A) (hb : Good B)
    (fa : ∃ m, Bounded (lab A) m) (fb : ∃ m, Bounded (lab B) m)
    (late : ∀ i : Edge d, i.extra < w → Y i = 0) :
    ∃ f : Conj A B, Protects w f :=
  column_protected fa fb
    (protected_conjugacy a r (fun i => ha i.rev) (fun i => hb i.rev) late)

end Positive.Coeff

/-- Protection remains valid for arbitrary finite combinations of
long signed row and column rectangles. -/
inductive ProtectedChain (w : Nat) : Counts d → Counts d → Prop where
  | refl (A : Counts d) : ProtectedChain w A A
  | row {A B Y : Counts d} {n : Nat} :
      Positive.Coeff.Apply A B Y n → Positive.Coeff.SignedRect Y →
      Good A → Good B → (∀ i, i.extra < w → Y i = 0) → ProtectedChain w A B
  | column {A B Y : Counts d} {n : Nat} :
      Positive.Coeff.Apply (transpose A) (transpose B) Y n →
      Positive.Coeff.SignedRect Y →
      Good A → Good B → (∃ m, Bounded (lab A) m) → (∃ m, Bounded (lab B) m) →
      (∀ i, i.extra < w → Y i = 0) → ProtectedChain w A B
  | flip {A B} : ProtectedChain w A B → ProtectedChain w B A
  | trans {A B C} : ProtectedChain w A B → ProtectedChain w B C → ProtectedChain w A C

theorem ProtectedChain.conj (h : ProtectedChain w A B) :
    ∃ f : Conj A B, Protects w f := by
  induction h with
  | refl A => exact ⟨_,Protects.ident A⟩
  | row a r ha hb late => exact Positive.Coeff.protected_conjugacy a r ha hb late
  | column a r ha hb fa fb late => exact Positive.Coeff.protected_column a r ha hb fa fb late
  | flip _ ih => obtain ⟨f,hf⟩ := ih; exact ⟨f.flip,hf.flip⟩
  | trans _ _ ih jh =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := jh
    exact ⟨_,hf.comp hg⟩

end SFTDimension.Rectangle

namespace SFTDimension.Rectangle
variable {d w p : Nat} {A B : Counts d}

/-- Fixed by the p-th power of the unit-time shift. -/
def PeriodicStarts (p : Nat) (X : Words A) : Prop :=
  ∀ i x, X (i+(p:Int)) x ↔ X i x

/-- A periodic tiling of positive period p cannot contain a letter
whose duration exceeds p: it would overlap its next periodic copy. -/
theorem periodic_short {X : Words A} (t : Tiled (lab A) X)
    (period : PeriodicStarts p X) (pos : 0 < p) (le : p ≤ w) :
    ShortOnly w X := by
  intro i x hx
  have next := (period i x).mpr hx
  have sep := t.sep hx next
  change (i = i + (p:Int) ∧ x = x) ∨
    i + x.edge.len ≤ i + (p:Int) ∨ i + (p:Int) + x.edge.len ≤ i at sep
  have len := x.edge.pos
  unfold Edge.len at *
  rcases sep with h|h|h
  · omega
  · omega
  · omega

/-- A closed protected recoding fixes each point of positive period
at most `w`. -/
theorem Protects.fixes_periodic {f : Conj A A} (h : Protects w f)
    {X : Words A} (t : Tiled (lab A) X) (period : PeriodicStarts p X)
    (pos : 0 < p) (le : p ≤ w) :
    f.act X = X := by
  have eq := h.1 X t (periodic_short t period pos le)
  funext i x
  apply propext
  constructor
  · intro hx
    obtain ⟨y,he,hk,hy⟩ := (eq i x.edge x.idx).mpr ⟨x,rfl,rfl,hx⟩
    rwa [Letter.ext he hk] at hy
  · intro hx
    obtain ⟨y,he,hk,hy⟩ := (eq i x.edge x.idx).mp ⟨x,rfl,rfl,hx⟩
    rwa [Letter.ext he hk] at hy

theorem ProtectedChain.periodic_conj (h : ProtectedChain w A B) :
    ∃ f : Conj A B,
      (∀ p X, Tiled (lab A) X → PeriodicStarts p X → 0 < p → p ≤ w →
        SameNames X (f.act X)) ∧
      (∀ p Y, Tiled (lab B) Y → PeriodicStarts p Y → 0 < p → p ≤ w →
        SameNames Y (f.inv Y)) := by
  obtain ⟨f,hf⟩ := h.conj
  exact ⟨f,fun _ X t q pos le => hf.1 X t (periodic_short t q pos le),
    fun _ Y t q pos le => hf.2 Y t (periodic_short t q pos le)⟩

end SFTDimension.Rectangle

namespace SFTDimension.Rectangle
variable {d w p r : Nat} {A B : Counts d}

/-- A local, translation-invariant rule preserves any fixed period. -/
theorem Window.preserves_period {f : Words A → Words B} (h : Window r f)
    {X : Words A} (q : PeriodicStarts p X) : PeriodicStarts p (f X) := by
  intro i y
  apply h X X (i+(p:Int)) i
  intro k _ _ x
  rw [show i+(p:Int)+k = (i+k)+(p:Int) by omega]
  exact q _ _

/-- Named starts determine the tiling in a fixed graph. -/
theorem SameNames.eq {X Y : Words A} (h : SameNames X Y) : X = Y := by
  funext i x; apply propext
  constructor
  · intro hx
    obtain ⟨y,he,hk,hy⟩ := (h i x.edge x.idx).mp ⟨x,rfl,rfl,hx⟩
    rwa [Letter.ext he hk] at hy
  · intro hy
    obtain ⟨y,he,hk,hx⟩ := (h i x.edge x.idx).mpr ⟨x,rfl,rfl,hy⟩
    rwa [Letter.ext he hk] at hx

theorem Protects.fixes_after_preparation_of_short (prep : Conj A B)
    {f : Conj B B} (h : Protects w f) {X : Words A}
    (t : Tiled (lab A) X) (s : ShortOnly w (prep.act X)) :
    ((prep.thenIso f).thenIso prep.flip).act X = X := by
  change prep.inv (f.act (prep.act X)) = X
  have eq := (h.1 _ (prep.good t) s).eq
  rw [← eq,prep.left t]

/-- Conjugating a protected closed route back through the preparation
fixes the original short-period points. -/
theorem Protects.fixes_after_preparation (prep : Conj A B)
    {f : Conj B B} (h : Protects w f) {X : Words A}
    (t : Tiled (lab A) X) (period : PeriodicStarts p X)
    (pos : 0 < p) (le : p ≤ w) :
    ((prep.thenIso f).thenIso prep.flip).act X = X := by
  change prep.inv (f.act (prep.act X)) = X
  rw [h.fixes_periodic (prep.good t) (prep.forward.preserves_period period) pos le]
  exact prep.left t

theorem ProtectedChain.fixes_after_preparation (prep : Conj A B)
    (h : ProtectedChain w B B) :
    ∃ f : Conj A A, ∀ p X, Tiled (lab A) X → PeriodicStarts p X →
      0 < p → p ≤ w → f.act X = X := by
  obtain ⟨f,hf⟩ := h.conj
  exact ⟨_,fun _ _ t q pos le => hf.fixes_after_preparation prep t q pos le⟩

end SFTDimension.Rectangle
