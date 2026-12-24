import SFTDimension.ImplicitOrbit

/-!
Simultaneous realization of a finite family of prescribed dimension maps.
Application of the unknown-index orbit algorithm. An encoded loop test is
used only on automorphisms of a single source. The chosen return conjugacies
can be unrelated to one another. Output is a *single* common parameter.
-/

namespace SFTDimension.JointReturns
open ImplicitOrbit

variable {d e : Nat} {A : Mat d d} {B : Mat e e}

/-- Two candidate maps differ by a realized loop on the source. -/
def Related (U V : Iso A B) : Prop := Path A A (V.inv ∘ U.act)

theorem equivalence (A : Mat d d) (B : Mat e e) :
    Equivalence (@Related d e A B) := by
  constructor
  · intro U
    unfold Related
    rw [show U.inv ∘ U.act = id from funext U.left]
    exact .nil _
  · intro U V p
    exact Path.reverse (U := U.thenIso V.flip) p
  · intro U V W p q
    have r := Path.append (show Path A A (V.inv ∘ U.act) from p)
      (show Path A A (W.inv ∘ V.act) from q)
    rw [show (W.inv ∘ V.act) ∘ (V.inv ∘ U.act) = W.inv ∘ U.act from
      funext (fun x => congrArg W.inv (V.right (U.act x)))] at r
    exact r

theorem translate {U V : Iso A B} (p : Related U V) (W : Iso B B) :
    Related (U.thenIso W) (V.thenIso W) := by
  unfold Related
  rw [show (V.thenIso W).inv ∘ (U.thenIso W).act = V.inv ∘ U.act from
    funext (fun x => congrArg V.inv (W.left (U.act x)))]
  exact p

theorem iff_path {U V : Iso A B} (p : Related U V) :
    Path A B U.act ↔ Path A B V.act := by
  constructor
  · intro z
    exact (first_path_iff_loop U z V).mpr ((equivalence A B).symm p)
  · intro z
    exact (first_path_iff_loop V z U).mpr p

/-- Finite index in the ordered time automorphism group. -/
def FiniteIndex (A : Mat d d) := Covered (@Related d d A A)

theorem finite_transport (h : FiniteIndex A) (U : Iso A B) :
    Covered (@Related d e A B) := by
  obtain ⟨l,t⟩ := h
  refine ⟨l.map (fun W => W.thenIso U),fun V => ?_⟩
  obtain ⟨W,p,q⟩ := t (V.thenIso U.flip)
  exact ⟨_,List.mem_map.mpr ⟨W,p,rfl⟩,q⟩

variable {G : Type} [Mul G] [One G] {n : Nat}

/-- A common parameter with possibly different restrictions at each pair
of blocks. The right-translation equation is the needed compatibility. -/
structure Family (G : Type) [Mul G] (n : Nat) where
  d : Fin n → Nat
  e : Fin n → Nat
  A : ∀ i, Mat (d i) (d i)
  B : ∀ i, Mat (e i) (e i)
  candidate : ∀ i, G → Iso (A i) (B i)
  restriction : ∀ i, G → Iso (B i) (B i)
  act : ∀ i x y, candidate i (x*y) = (candidate i x).thenIso (restriction i y)

variable (F : Family G n)

def Joint (x : G) : Prop := ∀ i, Path (F.A i) (F.B i) (F.candidate i x).act

def Same (x y : G) : Prop := ∀ i, Related (F.candidate i x) (F.candidate i y)

theorem finite_same (f : ∀ i, FiniteIndex (F.A i)) : Covered (Same F) := by
  letI : Inhabited G := ⟨1⟩
  obtain ⟨l,h⟩ := joint (List.finRange n)
    (fun i x y => Related (F.candidate i x) (F.candidate i y))
    (fun i => (finite_transport (f i) (F.candidate i 1)).pull (equivalence _ _) (F.candidate i))
    (fun i => ⟨fun _ => (equivalence (F.A i) (F.B i)).refl _,
      fun p => (equivalence _ _).symm p,fun p q => (equivalence _ _).trans p q⟩)
  refine ⟨l,fun x => ?_⟩
  obtain ⟨y,m,p⟩ := h x
  exact ⟨y,m,fun i => p i (List.mem_finRange i)⟩

def orbit (f : Covered (Same F)) : Action G where
  rel := Same F
  finite := f
  equiv := ⟨fun _ i => (equivalence _ _).refl _,fun p i => (equivalence _ _).symm (p i),
    fun p q i => (equivalence _ _).trans (p i) (q i)⟩
  right := by
    intro x y h g i
    rw [F.act,F.act]
    exact translate (h i) _

/-- Only encoded automorphisms are ever queried at run time. -/
structure Tests (G : Type) (n : Nat) where
  Code : Fin n → Type
  loop : ∀ i, Code i → Bool
  diff : ∀ i, G → G → Code i
  goal : ∀ i, G → Code i

variable (T : Tests G n)

structure Valid : Prop where
  represents : ∃ decode : ∀ i, T.Code i → Iso (F.A i) (F.A i),
    (∀ i c, T.loop i c = true ↔ Path (F.A i) (F.A i) (decode i c).act) ∧
    (∀ i x y, (decode i (T.diff i x y)).act =
      (F.candidate i y).inv ∘ (F.candidate i x).act) ∧
    ∀ i, ∃ U : Iso (F.A i) (F.B i), Path (F.A i) (F.B i) U.act ∧
      ∀ x, (decode i (T.goal i x)).act = U.inv ∘ (F.candidate i x).act

def program (l : List G) : Program G where
  letters := l
  same x y := (List.finRange n).all (fun i => T.loop i (T.diff i x y))
  hit x := (List.finRange n).all (fun i => T.loop i (T.goal i x))

variable {T F} {l : List G}

theorem hit_iff (v : Valid F T) (x : G) :
    (program T l).hit x = true ↔ Joint F x := by
  obtain ⟨dec,h,_,q⟩ := v.represents
  simp only [program,List.all_eq_true,List.mem_finRange,forall_const,h,Joint]
  apply forall_congr'
  intro i
  obtain ⟨U,p,u⟩ := q i
  rw [u x]
  exact (first_path_iff_loop U p _).symm

theorem correct (v : Valid F T) (f : Covered (Same F)) :
    Correct (orbit F f) (program T l) := by
  constructor
  · intro x y
    obtain ⟨dec,h,p,_⟩ := v.represents
    simp only [program,List.all_eq_true,List.mem_finRange,forall_const,h,p,orbit,Same,Related]
  · intro x y r
    apply Bool.eq_iff_iff.mpr
    rw [hit_iff v,hit_iff v]
    exact forall_congr' (fun i => iff_path (r i))

def chooseParam (T : Tests G n) (l : List G) (v : Valid F T) (f : Covered (Same F)) :
    Option G := solve (program T l) (correct v f)

theorem returns_witness {v : Valid F T} {f : Covered (Same F)} {x : G}
    (h : chooseParam T l v f = some x) : Generated l x ∧ Joint F x := by
  obtain ⟨m,p⟩ := sound (P := program T l) (correct v f) h
  exact ⟨m,(hit_iff v x).mp p⟩

/-- Only a finite joint orbit is necessary. Its size is never an input. -/
theorem complete (L : Laws G) (v : Valid F T) (f : Covered (Same F)) (d : Dense l) :
    (chooseParam T l v f).isSome = true ↔ ∃ x, Joint F x := by
  unfold chooseParam
  rw [ImplicitOrbit.exact L (correct v f) d]
  exact exists_congr (hit_iff v)

/-- In particular, finite index on each source suffices, without supplied
indices or any effective description of the cosets. -/
theorem finite_index (L : Laws G) (v : Valid F T) (f : ∀ i, FiniteIndex (F.A i))
    (d : Dense l) :
    (chooseParam T l v (finite_same F f)).isSome = true ↔ ∃ x, Joint F x :=
  complete L v _ d

end SFTDimension.JointReturns

