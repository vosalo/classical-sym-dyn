import SFTDimension.FlagSolve

/-! Any finite set of additional positive periods may be retained together
with both signs and the gap data. The output supplies actual signed
triangular lifts as witnesses. This statement concerns the characters
of their two oriented diagonal actions, without imposing any realization
claim on a prescribed off-diagonal entry. -/
namespace SFTDimension.FlagTriangle
open Bridge Signed Signed.Effective ClockTrace.Flex
variable {d e r f n : Nat}
  {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

/-- A period request of zero is ignored. -/
def periods (ns : List Nat) := ns.filter (fun i => decide (0 < i))

def values (p : Primitive P) (q : Primitive Q) (ns : List Nat)
    (s : Transport (integral P) (integral Q)) :=
  (periods ns).map (s.charRead p q)

theorem values_mem (p : Primitive P) (q : Primitive Q) (ns : List Nat)
    (s : Transport (integral P) (integral Q)) :
    values p q ns s ∈ gapRows (periods ns) := by
  suffices ∀ l : List Nat, (∀ i ∈ l, 0 < i) → l.map (s.charRead p q) ∈ gapRows l from
    this _ (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  intro l
  induction l with
  | nil => simp [gapRows]
  | cons i l ih =>
    intro h
    obtain ⟨hi,h⟩ := List.forall_mem_cons.mp h
    exact List.mem_flatMap.mpr ⟨s.charRead p q i,List.mem_range.mpr (Transport.bound _ hi),
      List.mem_map.mpr ⟨_,ih h,rfl⟩⟩

theorem values_iff (p : Primitive P) (q : Primitive Q) (ns : List Nat)
    (s t : Transport (integral P) (integral Q)) :
    values p q ns s = values p q ns t ↔
      ∀ i ∈ ns, 0 < i → chi (s.ordinary p q).iso i = chi (t.ordinary p q).iso i := by
  rw [values,values,List.map_inj_left]
  constructor
  · intro h i m hi
    rw [← Transport.charRead_eq _ p q hi,← Transport.charRead_eq _ p q hi]
    exact h i (List.mem_filter.mpr ⟨m,decide_eq_true hi⟩)
  · intro h i m
    obtain ⟨m,t⟩ := List.mem_filter.mp m
    have hi : 0 < i := of_decide_eq_true t
    rw [Transport.charRead_eq _ p q hi,Transport.charRead_eq _ p q hi,h i m hi]

theorem values_same (p : Primitive P) (q : Primitive Q) (ns : List Nat)
    {s t : Transport (integral P) (integral Q)} (h : (s.comp t.flip).NilError) :
    values p q ns s = values p q ns t :=
  List.map_inj_left.mpr fun _ m =>
    h.char_same p q (of_decide_eq_true (List.mem_filter.mp m).2)

theorem values_pre (p : Primitive P) (q : Primitive Q) (ns : List Nat)
    {s t : Transport (integral P) (integral Q)}
    (a : Transport (integral P) (integral P)) (h : values p q ns s = values p q ns t) :
    values p q ns (a.comp s) = values p q ns (a.comp t) := by
  unfold values at *
  apply List.map_inj_left.mpr
  intro i m
  have hi : 0 < i := of_decide_eq_true (List.mem_filter.mp m).2
  rw [Transport.charRead_comp p p q hi,Transport.charRead_comp p p q hi,
    List.map_inj_left.mp h i m]

variable (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G)
  (ns ms : List Nat)

abbrev Profile (P : Mat d d) (H : Mat e e) := Keys P H × List Nat × List Nat

def profile (u : Lift P X H Q Y G) : Profile P H :=
  (key p h q g u.property,values p q ns u.property.source,values h g ms u.property.sink)

def table (P : Mat d d) (H : Mat e e) (ns ms : List Nat) : List (Profile P H) :=
  (states P H).flatMap fun a =>
    (gapRows (periods ns)).flatMap fun b => (gapRows (periods ms)).map (a,b,·)

theorem profile_mem (u : Lift P X H Q Y G) : profile p h q g ns ms u ∈ table P H ns ms :=
  List.mem_flatMap.mpr ⟨_,key_mem p h q g u.property,
    List.mem_flatMap.mpr ⟨_,values_mem p q ns u.property.source,
      List.mem_map.mpr ⟨_,values_mem h g ms u.property.sink,rfl⟩⟩⟩

theorem table_length : (table P H ns ms).length =
    (4 * (Data.gaps P).foldr Nat.mul 1 * (Data.gaps H).foldr Nat.mul 1) *
    ((periods ns).foldr Nat.mul 1 * (periods ms).foldr Nat.mul 1) := by
  simp only [table,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat,
    states_length,gapRows_length]

theorem profile_same (u v : Lift P X H Q Y G) (a : (u.val.comp v.val.flip).NilError) :
    profile p h q g ns ms u = profile p h q g ns ms v := by
  have b := (u.property.comp v.property.flip).source_nil a
  have c := (u.property.comp v.property.flip).sink_nil a
  rw [u.property.source_comp v.property.flip,v.property.source_flip] at b
  rw [u.property.sink_comp v.property.flip,v.property.sink_flip] at c
  exact Prod.ext (key_same p h q g _ _ a)
    (Prod.ext (values_same p q ns b) (values_same h g ms c))

theorem profile_pre (a b u v : Lift P X H Q Y G)
    (eq : profile p h q g ns ms u = profile p h q g ns ms v) :
    profile p h q g ns ms (splice a b u) = profile p h q g ns ms (splice a b v) := by
  obtain ⟨k,t⟩ := Prod.mk.inj eq
  obtain ⟨x,y⟩ := Prod.mk.inj t
  let w := a.property.comp b.property.flip
  refine Prod.ext (key_pre p h q g w k) (Prod.ext ?_ ?_)
  · change values p q ns (w.comp u.property).source = values p q ns (w.comp v.property).source
    rw [w.source_comp u.property,w.source_comp v.property,values_pre p q ns w.source x]
  · change values h g ms (w.comp u.property).sink = values h g ms (w.comp v.property).sink
    rw [w.sink_comp u.property,w.sink_comp v.property,values_pre h g ms w.sink y]

namespace Reader
variable {T : Setup n} {D E : Ideal T}
  (R : Reader P X H Q Y G D E) (ht : (ordinary T).mem (time T))

def tag (x : Map T D.e E.e) := profile p h q g ns ms (R.lift x).val

theorem tag_stable : StableKey (R.tag p h q g ns ms) := by
  intro x y v w eq r s er es
  refine Eq.trans (profile_same p h q g ns ms _ _
    (R.same (R.lift r).val (splice (R.lift x).val (R.lift y).val (R.lift v).val) ?_)) ?_
  · rw [R.triple,(R.lift r).property,(R.lift x).property,(R.lift v).property,er,R.lift_reverse y]
  refine Eq.trans (profile_pre p h q g ns ms _ _ _ _ eq)
    (profile_same p h q g ns ms _ _ (R.same _ (R.lift s).val ?_))
  rw [R.triple,(R.lift s).property,(R.lift x).property,(R.lift w).property,es,R.lift_reverse y]

/-- Every sample is a signed triangular lift. The size of the sample is
chosen before the terminal lifts, independent of the two lag searches. -/
def witnesses : List (Lift P X H Q Y G) :=
  (D.samples E ht ((4 * (Data.gaps P).foldr Nat.mul 1 * (Data.gaps H).foldr Nat.mul 1) *
      ((periods ns).foldr Nat.mul 1 * (periods ms).foldr Nat.mul 1))).map fun x => (R.lift x).val

theorem profile_cover (u : Lift P X H Q Y G) :
    ∃ v ∈ R.witnesses ns ms ht, profile p h q g ns ms u = profile p h q g ns ms v := by
  obtain ⟨x,m,e⟩ := D.samples_cover E ht (table P H ns ms) (R.tag p h q g ns ms)
    (fun _ => profile_mem p h q g ns ms _) (R.tag_stable p h q g ns ms) (R.read u)
  rw [table_length] at m
  exact ⟨_,List.mem_map.mpr ⟨x,m,rfl⟩,
    (profile_same p h q g ns ms _ _ (R.same _ _ (R.lift (R.read u)).property)).symm.trans e⟩

def profiles : List (Profile P H) :=
  (R.witnesses ns ms ht).map (profile p h q g ns ms)

theorem profiles_iff (z : Profile P H) :
    z ∈ R.profiles p h q g ns ms ht ↔ ∃ u : Lift P X H Q Y G, profile p h q g ns ms u = z := by
  constructor
  · intro m
    obtain ⟨u,_,e⟩ := List.mem_map.mp m
    exact ⟨u,e⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨v,m,e⟩ := R.profile_cover p h q g ns ms ht u
    exact List.mem_map.mpr ⟨v,m,e.symm⟩

def admissible : List (Profile P H) :=
  ((R.witnesses ns ms ht).filter fun u => accept p h q g u.property).map
    (profile p h q g ns ms)

theorem admissible_iff (z : Profile P H) :
    z ∈ R.admissible p h q g ns ms ht ↔ ∃ u : Lift P X H Q Y G,
      Eligible u.property.source ∧ Eligible u.property.sink ∧ profile p h q g ns ms u = z := by
  constructor
  · intro m
    obtain ⟨u,b,e⟩ := List.mem_map.mp m
    obtain ⟨a,c⟩ := (accept_iff p h q g u.property).mp (List.mem_filter.mp b).2
    exact ⟨u,a,c,e⟩
  · rintro ⟨u,a,b,rfl⟩
    obtain ⟨v,m,e⟩ := R.profile_cover p h q g ns ms ht u
    have x := accept_same p h q g (hu:=u.property) (hv:=v.property) (Prod.mk.inj e).1
    exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨m,x ▸ (accept_iff p h q g _).mpr ⟨a,b⟩⟩,e.symm⟩

#print axioms tag_stable
#print axioms profiles_iff
#print axioms admissible_iff
end Reader
end SFTDimension.FlagTriangle
