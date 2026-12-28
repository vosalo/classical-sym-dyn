import SFTDimension.FlagTriangleProject

/-! Literal signed transports between the two upper triangular matrices.
Include both orientations and only the characters at actual gaps.
The resulting state space uses four times the product of those lengths. -/
namespace SFTDimension.FlagTriangle
open Bridge Signed Signed.Effective
variable {d e r f : Nat}
  {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

abbrev Readout := Bool × List Nat

def gapRows : List Nat → List (List Nat)
  | [] => [[]]
  | i::is => (List.range i).flatMap fun j => (gapRows is).map (j::·)

def readouts (P : Mat d d) : List Readout :=
  [true,false].flatMap fun s => (gapRows (Data.gaps P)).map (s,·)

def readout (p : Primitive P) (q : Primitive Q) (t : Transport (integral P) (integral Q)) :
    Readout := (t.orientation p q,(Data.gaps P).map (t.charRead p q))

variable {s t : Transport (integral P) (integral Q)}

private theorem gap_pos {i : Nat} (h : i ∈ Data.gaps P) : 0 < i :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) (DenseImage.mem_gaps.mp h).1

theorem readout_mem (p : Primitive P) (q : Primitive Q)
    (t : Transport (integral P) (integral Q)) :
    readout p q t ∈ readouts P := by
  refine List.mem_flatMap.mpr ⟨t.orientation p q,by cases t.orientation p q <;> simp,
    List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  suffices ∀ l : List Nat, l ⊆ Data.gaps P → l.map (t.charRead p q) ∈ gapRows l from
    this _ (fun _ h => h)
  intro l
  induction l with
  | nil => simp [gapRows]
  | cons i l ih =>
    intro sub
    have hi := gap_pos (sub List.mem_cons_self)
    exact List.mem_flatMap.mpr ⟨t.charRead p q i,List.mem_range.mpr (Transport.bound _ hi),
      List.mem_map.mpr ⟨_,ih (List.cons_subset.mp sub).2,rfl⟩⟩

theorem readout_same (p : Primitive P) (q : Primitive Q)
    (h : (s.comp t.flip).NilError) : readout p q s = readout p q t :=
  Prod.ext (h.orientation_same p q)
    (List.map_inj_left.mpr fun _ m => h.char_same p q (gap_pos m))

theorem readout_pre (p : Primitive P) (q : Primitive Q)
    (a : Transport (integral P) (integral P)) (h : readout p q s = readout p q t) :
    readout p q (a.comp s) = readout p q (a.comp t) := by
  obtain ⟨eq,values⟩ := Prod.mk.inj h
  refine Prod.ext ?_ (List.map_inj_left.mpr ?_)
  · change (a.comp s).orientation p q = (a.comp t).orientation p q
    rw [Transport.orientation_comp p p q,Transport.orientation_comp p p q,eq]
  · intro i m
    have hi := gap_pos m
    rw [Transport.charRead_comp p p q hi,Transport.charRead_comp p p q hi,
      List.map_inj_left.mp values i m]

theorem readout_passes (p : Primitive P) (q : Primitive Q)
    (h : readout p q s = readout p q t) : s.passes p q = t.passes p q := by
  obtain ⟨eq,values⟩ := Prod.mk.inj h
  have cmp : DenseImage.Agree (s.ordinary p q).iso (t.ordinary p q).iso := by
    intro i g
    have m := DenseImage.mem_gaps.mpr g
    rw [← Transport.charRead_eq _ p q (gap_pos m),← Transport.charRead_eq _ p q (gap_pos m),
      List.map_inj_left.mp values i m]
  apply Bool.eq_iff_iff.mpr
  rw [Transport.passes_iff,Transport.passes_iff,← Transport.orientation_iff _ p q,
    ← Transport.orientation_iff t p q,eq]
  exact and_congr_right' ⟨JointSigned.same_compatible p q _ _ cmp,
    JointSigned.same_compatible p q _ _ (DenseImage.eqv.symm cmp)⟩

abbrev Keys (_P : Mat d d) (_H : Mat e e) := Readout × Readout

def states (P : Mat d d) (H : Mat e e) : List (Keys P H) :=
  (readouts P).flatMap fun a => (readouts H).map (a,·)

variable (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G)
  {u v : Transport (integral (upper P X H)) (integral (upper Q Y G))}
  {w : Transport (integral (upper P X H)) (integral (upper P X H))}

def key (hu : Preserves u) : Keys P H :=
  (readout p q hu.source,readout h g hu.sink)

def accept (hu : Preserves u) : Bool :=
  hu.source.passes p q && hu.sink.passes h g

theorem key_mem (hu : Preserves u) : key p h q g hu ∈ states P H :=
  List.mem_flatMap.mpr ⟨_,readout_mem p q hu.source,
    List.mem_map.mpr ⟨_,readout_mem h g hu.sink,rfl⟩⟩

theorem accept_iff (hu : Preserves u) :
    accept p h q g hu = true ↔ Eligible hu.source ∧ Eligible hu.sink := by
  rw [accept,Bool.and_eq_true,Transport.passes_iff,Transport.passes_iff,
    eligible_iff p q,eligible_iff h g]

theorem accept_same {hu : Preserves u} {hv : Preserves v}
    (eq : key p h q g hu = key p h q g hv) :
    accept p h q g hu = accept p h q g hv := by
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  rw [accept,accept,readout_passes p q a,readout_passes h g b]

theorem gapRows_length (l : List Nat) : (gapRows l).length = l.foldr Nat.mul 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp [gapRows,List.length_flatMap,ih,List.map_const',List.sum_replicate_nat]

theorem readouts_length (P : Mat d d) :
    (readouts P).length = 2 * (Data.gaps P).foldr Nat.mul 1 := by
  simp [readouts,gapRows_length,Nat.two_mul]

theorem states_length (P : Mat d d) (H : Mat e e) :
    (states P H).length = 4 * (Data.gaps P).foldr Nat.mul 1 * (Data.gaps H).foldr Nat.mul 1 := by
  simp only [states,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat,
    readouts_length]
  rw [← Nat.mul_assoc,Nat.mul_right_comm 2 _ 2]

theorem key_same (hu : Preserves u) (hv : Preserves v) (e : (u.comp v.flip).NilError) :
    key p h q g hu = key p h q g hv := by
  have a := (hu.comp hv.flip).source_nil e
  have b := (hu.comp hv.flip).sink_nil e
  rw [hu.source_comp hv.flip,hv.source_flip] at a
  rw [hu.sink_comp hv.flip,hv.sink_flip] at b
  exact Prod.ext (readout_same p q a) (readout_same h g b)

theorem key_pre {hu : Preserves u} {hv : Preserves v}
    (hw : Preserves w) (eq : key p h q g hu = key p h q g hv) :
    key p h q g (hw.comp hu) = key p h q g (hw.comp hv) := by
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  rw [key,key,hw.source_comp hu,hw.source_comp hv,hw.sink_comp hu,hw.sink_comp hv,
    readout_pre p q hw.source a,readout_pre h g hw.sink b]

theorem key_compare {hu : Preserves u} {hv : Preserves v}
    (hw : Preserves w) (eq : key p h q g hu = key p h q g hv)
    {r₁ r₂ : Transport (integral (upper P X H)) (integral (upper Q Y G))}
    (h₁ : Preserves r₁) (h₂ : Preserves r₂)
    (n₁ : (r₁.comp (w.comp u).flip).NilError)
    (n₂ : (r₂.comp (w.comp v).flip).NilError) :
    key p h q g h₁ = key p h q g h₂ :=
  (key_same p h q g h₁ (hw.comp hu) n₁).trans
    ((key_pre p h q g hw eq).trans (key_same p h q g h₂ (hw.comp hv) n₂).symm)

#print axioms key_same
#print axioms key_pre
#print axioms key_compare
#print axioms accept_same
#print axioms accept_iff
#print axioms states_length
end SFTDimension.FlagTriangle
