import SFTDimension.OrbitCount

/-!
A block isomorphism acts on all least-period points and hence on the
labelled periodic system in the two fixed bases from OrbitCount. The
coordinate search is executable given the matrices and the block map.
The identification of an arithmetic character with the sign–gyration
of such an action is an explicit, separate input.
-/
namespace SFTDimension.PeriodicAction
open PeriodBound OrbitCount Periodic

variable {d e r n : Nat} {A : Mat d d} {B : Mat e e} {C : Mat r r}

theorem least_iff (F : BlockIso A B) (x : Point A) (n : Nat) :
    Least (F.act x) n ↔ Least x n := by
  simp only [Least,ne_eq,F.period]

theorem same_map (F : BlockIso A B) {x y : Point A} (h : Same x y) :
    Same (F.act x) (F.act y) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,(F.forward.shift x i).symm⟩

/-! ### Explicit coordinates of a periodic point -/

abbrev Index (A : Mat d d) (n : Nat) := Points (count A n) n

def indices (A : Mat d d) (n : Nat) : List (Index A n) :=
  (List.finRange (count A n)).flatMap fun i =>
    (List.finRange n).map fun t => (i,t)

theorem mem_indices (p : Index A n) : p ∈ indices A n :=
  List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr
    ⟨p.2,List.mem_finRange _,rfl⟩⟩

def query (x : Point A) (n : Nat) (p : Index A n) : Bool :=
  decide (Window n (decode A n p).val x)

theorem found {x : Point A} (hx : Least x n) :
    ((indices A n).find? (query x n)).isSome = true := by
  obtain ⟨p,hp⟩ := decode_surjective A n ⟨x,hx⟩
  apply List.find?_isSome.mpr
  refine ⟨p,mem_indices p,?_⟩
  rw [query,decide_eq_true_iff,hp]
  exact fun _ => rfl

def locate {x : Point A} (hx : Least x n) : Index A n :=
  ((indices A n).find? (query x n)).get (found hx)

theorem located {x : Point A} (hx : Least x n) :
    (decode A n (locate hx)).val = x := by
  have he : query x n (locate hx) = true :=
    List.find?_some (Option.some_get (found hx)).symm
  rw [query,decide_eq_true_iff] at he
  exact window_eq hx.1 (decode A n (locate hx)).property.2.1 hx.2.1 he

theorem locate_decode (p : Index A n) : locate (decode A n p).property = p :=
  decode_injective A n (Subtype.ext (located _))

/-! ### Bijection of orbits and equality of counts -/

def label (F : BlockIso A B) (n : Nat) (i : Fin (count A n)) : Fin (count B n) :=
  (locate ((least_iff F _ _).mpr (least i))).1

theorem label_spec (F : BlockIso A B) (n : Nat) (i : Fin (count A n)) :
    Same (representative B n (label F n i)) (F.act (representative A n i)) :=
  ⟨_,located ((least_iff F _ _).mpr (least i))⟩

theorem label_left (F : BlockIso A B) (n : Nat) (i : Fin (count A n)) :
    label F.flip n (label F n i) = i := by
  apply disjoint
  have h := (label_spec F.flip n (label F n i)).trans (same_map F.flip (label_spec F n i))
  simpa only [BlockIso.flip,F.left] using h

theorem label_right (F : BlockIso A B) (n : Nat) (i : Fin (count B n)) :
    label F n (label F.flip n i) = i := label_left F.flip n i

theorem label_injective (F : BlockIso A B) (n : Nat) :
    Function.Injective (label F n) := by
  intro i j h
  rw [← label_left F n i,← label_left F n j,h]

private theorem fit {m : Nat} {α : Type} [DecidableEq α] (f : Fin m → α)
    (inj : Function.Injective f) (xs : List α) (mem : ∀ i, f i ∈ xs) :
    m ≤ xs.length := by
  induction m generalizing xs with
  | zero => omega
  | succ m ih =>
    let j : Fin (m+1) := ⟨m,by omega⟩
    let g : Fin m → α := fun i => f i.castSucc
    have gi : Function.Injective g := by
      intro i k eq
      exact Fin.castSucc_inj.mp (inj eq)
    have gm (i : Fin m) : g i ∈ xs.erase (f j) := by
      have ne : f i.castSucc ≠ f j := fun eq =>
        Nat.ne_of_lt i.isLt (congrArg Fin.val (inj eq))
      exact (List.mem_erase_of_ne ne).mpr (mem _)
    have b := ih g gi _ gm
    rw [List.length_erase_of_mem (mem j)] at b
    have := List.length_pos_of_mem (mem j)
    omega

theorem count_le (F : BlockIso A B) (n : Nat) : count A n ≤ count B n := by
  simpa using fit (label F n) (label_injective F n) (List.finRange (count B n))
    (fun _ => List.mem_finRange _)

/-- The argument also covers n = 0, whose label set is empty on both
sides. It never divides the number of points by n. -/
theorem count_eq (F : BlockIso A B) (n : Nat) : count A n = count B n :=
  Nat.le_antisymm (count_le F n) (count_le F.flip n)


theorem count_strong (s : Strong A B) : count A = count B := by
  obtain ⟨F⟩ := s.block
  exact funext (count_eq F)

/-! ### Transport in both coordinates -/

/-- The image in the target basis of the source orbit and phase. -/
def image (F : BlockIso A B) (n : Nat) (p : Index A n) : Index B n :=
  locate ((least_iff F _ _).mpr (decode A n p).property)

theorem decode_image (F : BlockIso A B) (n : Nat) (p : Index A n) :
    (decode B n (image F n p)).val = F.act (decode A n p).val :=
  located _

theorem image_label (F : BlockIso A B) (n : Nat) (p : Index A n) :
    (image F n p).1 = label F n p.1 := by
  apply disjoint
  have hp : Same (representative A n p.1) (decode A n p).val := ⟨_,rfl⟩
  have hq : Same (representative B n (image F n p).1) (F.act (decode A n p).val) :=
    ⟨_,decode_image F n p⟩
  exact hq.trans ((label_spec F n p.1).trans (same_map F hp)).symm

theorem image_ident (p : Index A n) : image (.ident A) n p = p := by
  apply decode_injective A n
  exact Subtype.ext (decode_image _ _ _)

theorem image_then (F : BlockIso A B) (G : BlockIso B C) (n : Nat) (p : Index A n) :
    image (F.thenIso G) n p = image G n (image F n p) := by
  apply decode_injective C n
  apply Subtype.ext
  rw [decode_image,decode_image,decode_image]
  rfl

theorem image_left (F : BlockIso A B) (n : Nat) (p : Index A n) :
    image F.flip n (image F n p) = p := by
  apply decode_injective A n
  apply Subtype.ext
  rw [decode_image,decode_image]
  exact F.left _

theorem image_right (F : BlockIso A B) (n : Nat) (p : Index B n) :
    image F n (image F.flip n p) = p :=
  image_left F.flip n p

theorem image_step (F : BlockIso A B) (n : Nat) (p : Index A n) :
    image F n (step p) = step (image F n p) := by
  apply decode_injective B n
  apply Subtype.ext
  rw [decode_image,decode_step,decode_step,decode_image,F.forward.shift]

/-- Retain both numeric coordinates when changing the type of the labels. -/
def reindex {l m : Nat} (h : l = m) (p : Points l n) : Points m n :=
  (p.1.cast h,p.2)

theorem reindex_back {l m : Nat} (h : l = m) (p : Points l n) :
    reindex h.symm (reindex h p) = p := by
  subst m
  rfl

/-- The two fixed bases enumerate equally many orbits. Expressing both in
the same coordinate type gives a permutation at each period. -/
def action (F : BlockIso A B) : System (count A) := fun n =>
  { act := fun p => reindex (count_eq F n).symm (image F n p)
    undo := fun q => image F.flip n (reindex (count_eq F n) q)
    left := by
      intro p
      rw [reindex_back (count_eq F n).symm,image_left]
    right := by
      intro q
      rw [image_right,reindex_back] }

theorem commutes (F : BlockIso A B) (n : Nat) : Commutes (action F n) := by
  intro p
  change reindex _ (image F n (step p)) = step (reindex _ (image F n p))
  rw [image_step]
  rfl

theorem action_spec (F : BlockIso A B) (n : Nat) (p : Index A n) :
    (decode B n (reindex (count_eq F n) ((action F n).act p))).val =
      F.act (decode A n p).val := by
  unfold action
  rw [reindex_back (count_eq F n).symm,decode_image]

theorem periodic_match (F : BlockIso A B) :
    PeriodicMatch (count A) (sg (action F)) :=
  ⟨action F,commutes F,fun _ _ => rfl⟩

theorem feasible (F : BlockIso A B) :
    Feasible (count A) (sg (action F)) :=
  Decision.feasible_of_match (periodic_match F)

/-! ### Following the same elementary path in both models -/

def slide {R : Mat d e} {S : Mat e d} (h : SE A B R S 1) : BlockIso A B :=
  Bipartite.elementary (Mat.ext (funext h.rs)) (Mat.ext (funext h.sr))

/-- Record the dimension map and block code along a common traversal.
Backward edges use the actual inverse of the forward code, including
the one-step delay in Bipartite.elementary. -/
inductive Traversal : {d e : Nat} → (A : Mat d d) → (B : Mat e e) →
    (Dim A → Dim B) → BlockIso A B → Prop where
  | nil {d} (A : Mat d d) : Traversal A A id (.ident A)
  | edge {d e} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}
      (h : SE A B R S 1) : Traversal A B (Dim.map R h.forward) (slide h)
  | back {d e} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}
      (h : SE A B R S 1) :
      Traversal B A (Dim.delay ∘ Dim.map S h.backward) (slide h).flip
  | append {d e r} {A : Mat d d} {B : Mat e e} {C : Mat r r}
      {u : Dim A → Dim B} {v : Dim B → Dim C} {F : BlockIso A B} {G : BlockIso B C}
      (p : Traversal A B u F) (q : Traversal B C v G) :
      Traversal A C (v ∘ u) (F.thenIso G)

theorem path_iff_traversal {u : Dim A → Dim B} :
    Path A B u ↔ ∃ F, Traversal A B u F := by
  constructor
  · intro p
    induction p with
    | nil A => exact ⟨_,.nil A⟩
    | edge h => exact ⟨_,.edge h⟩
    | back h => exact ⟨_,.back h⟩
    | append _ _ ih jh =>
      obtain ⟨_,a⟩ := ih
      obtain ⟨_,b⟩ := jh
      exact ⟨_,a.append b⟩
  · rintro ⟨F,p⟩
    induction p with
    | nil A => exact .nil A
    | edge h => exact .edge h
    | back h => exact .back h
    | append _ _ ih jh => exact ih.append jh

/-- The arithmetic identification remains a hypothesis. The labelled
permutations and all of their commutation laws are supplied by the code. -/
theorem necessity {χ : Iso A B → Nat → Nat}
    (readout : ∀ (U : Iso A B) (F : BlockIso A B), Traversal A B U.act F →
      ∀ n, 2 ≤ n → sg (action F) n = χ U n) :
    Decision.Necessity (count A) χ := by
  intro U path
  obtain ⟨F,t⟩ := path_iff_traversal.mp path
  exact ⟨action F,commutes F,readout U F t⟩

/-- For the decision interface one can restrict comparison to missing
periods. The same signs extracted from F serve at every missing period.
At present periods the abstract realization theorem supplies the required
residues, with no assertion that these new permutations are induced by F. -/
theorem necessity_at_gaps {χ : Iso A B → Nat → Nat}
    (bound : ∀ U n, 2 ≤ n → χ U n < n)
    (readout : ∀ (U : Iso A B) (F : BlockIso A B), Traversal A B U.act F →
      ∀ n, 2 ≤ n → count A n = 0 →
        χ U n = offset n (carry (fun i => sign (action F i)) n)) :
    Decision.Necessity (count A) χ := by
  intro U path
  obtain ⟨F,t⟩ := path_iff_traversal.mp path
  apply (periodicMatch_iff _ _ (bound U)).mpr
  exact ⟨fun i => sign (action F i),fun i => sign_allowed _,readout U F t⟩

end SFTDimension.PeriodicAction
