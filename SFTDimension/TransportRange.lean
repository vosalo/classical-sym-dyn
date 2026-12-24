import SFTDimension.TransportRangeGraph

/-!
From a directed graph of integral transports to the existing signed
decision procedure. The graph must cover the requested characters,
which is the number-theoretic approximation problem. No lifts or prior
bound on lengths of paths for that approximation are needed here.
For soundness it suffices to check a finite list of orientation tests.
-/

namespace SFTDimension.Signed.Network
open FiniteImage OrbitCount
variable {d e : Nat} {X : Mat d d} {Y : Mat e e} {Q G : Type}

def rowOf (u : Transport (integral X) (integral Y)) : Row :=
  u.walk.row (counts X).length

theorem rowOf_spec (u : Transport (integral X) (integral Y))
    {i : Nat} (hi : 2 ≤ i) (lo : i < (counts X).length) :
    Decision.Table.digit (rowOf u) i = u.val i :=
  u.walk.row_spec hi lo

variable (M : Network X Y Q G)

/-- This hypothesis asks for arbitrary paths and only at the tested gaps.
It follows, for instance, from matching every ordered map up to a
character-trivial factor, at all periods. -/
def Covers : Prop :=
  ∀ U : Iso X Y, ∃ w, w ⊆ M.sys.letters ∧ ∃ eq : M.sys.eval w = M.goal,
    ∀ i, Effective.Data.Gap X i → (M.finish w eq).val i = chi U i

theorem covers_of_aligned
    (approx : ∀ t : Effective.Data X Y, ∃ w, w ⊆ M.sys.letters ∧
      ∃ (eq : M.sys.eval w = M.goal) (v : Transport (integral X) (integral X)),
        (M.finish w eq).Aligned (v.comp (Transport.ofData t)) ∧
          ∀ i, Effective.Data.Gap X i → v.val i = 0) : M.Covers := by
  intro U
  obtain ⟨t,ht⟩ := Effective.Data.covers U
  obtain ⟨w,hw,eq,v,al,z⟩ := approx t
  refine ⟨w,hw,eq,fun i g => ?_⟩
  have hi : 0 < i := by have := g.1; omega
  rw [al.val_eq hi,Transport.comp_val _ _ hi,z _ g,Nat.zero_add,Transport.ofData_val _ hi,
    Nat.mod_eq_of_lt (chi_bound _ hi),chi_ext _ U ht hi]

variable [DecidableEq Q]

def coset (h : M.sys.Reach M.goal) : Coset :=
  ⟨rowOf (M.base h),M.loops.map rowOf⟩

def candidates : List Coset :=
  if h : M.goal ∈ M.visited then [M.coset ((M.visited_iff _).mp h)] else []

def run : Bool := Unmarked.test X Y M.candidates

theorem size_bound : M.candidates.length ≤ 1 ∧ ∀ C ∈ M.candidates,
    C.generators.length ≤ M.vertices.length * M.sys.letters.length := by
  unfold candidates
  split
  · simp [coset,M.loops_length]
  · simp

/-- Only one base path and the finite list of directed tree loops need
to pass the orientation test. -/
def Oriented : Prop :=
  ∀ h : M.sys.Reach M.goal, (M.base h).Positive ∧ ∀ u ∈ M.loops, u.Positive

/-- A sufficient orientation test on finite integer matrices. -/
def check (a b : Nat) : Bool :=
  if h : M.goal ∈ M.visited then
    decide ((M.base ((M.visited_iff _).mp h)).NonnegAt a b) &&
      M.loops.all (fun u => decide (u.NonnegAt a b))
  else true

theorem oriented_of_check {a b : Nat} (pass : M.check a b = true) : M.Oriented := by
  intro h
  have hm := (M.visited_iff _).mpr h
  rw [check,dif_pos hm,Bool.and_eq_true,List.all_eq_true] at pass
  exact ⟨⟨a,b,of_decide_eq_true pass.1⟩,fun u hu => ⟨a,b,of_decide_eq_true (pass.2 u hu)⟩⟩

theorem letter_data (h : M.sys.Reach M.goal) (a : Coset.Letter)
    (ha : a ∈ (M.coset h).alphabet) :
    ∃ u ∈ M.loops, (M.coset h).vector a = rowOf u := by
  have hidx := ((M.coset h).mem_alphabet a).mp ha
  simp only [coset,List.length_map] at hidx
  exact ⟨M.loops[a.1],List.getElem_mem _,by simp [Coset.vector,coset,hidx]⟩

theorem letter (o : M.Oriented) (h : M.sys.Reach M.goal) (a : Coset.Letter)
    (ha : a ∈ (M.coset h).alphabet) :
    ∃ V : Iso X X, ∀ i, Effective.Data.Gap X i →
      signed i a.2 (Decision.Table.digit ((M.coset h).vector a) i) % i = chi V i := by
  obtain ⟨u,hu,eq⟩ := M.letter_data h a ha
  obtain ⟨U,p⟩ := ((o h).2 u hu).realize
  refine ⟨if a.2 then U.flip else U,fun i g => ?_⟩
  have hi : 0 < i := by have := g.1; omega
  rw [eq,rowOf_spec _ g.1 g.2.1,p i hi,signed]
  split
  · rw [Nat.mod_eq_of_lt (chi_bound U hi),Effective.Data.inverse U _ g.1]
  · exact Nat.mod_eq_of_lt (chi_bound U hi)

theorem real (o : M.Oriented) (h : M.sys.Reach M.goal) (w : List Coset.Letter)
    (hw : w ⊆ (M.coset h).alphabet) :
    ∃ U : Iso X Y, Agrees (counts X) (count X) (M.coset h) w (chi U) := by
  induction w with
  | nil =>
    obtain ⟨U,hu⟩ := (o h).1.realize
    refine ⟨U,fun i hi lo _ => ?_⟩
    change Decision.Table.digit (rowOf (M.base h)) i % i = _
    rw [rowOf_spec _ hi lo,Nat.mod_eq_of_lt ((M.base h).bound (by omega)),hu i (by omega)]
  | cons a w ih =>
    obtain ⟨U,hu⟩ := ih (fun _ hm => hw (List.mem_cons_of_mem _ hm))
    obtain ⟨V,hv⟩ := M.letter o h a (hw (List.mem_cons_self ..))
    refine ⟨V.thenIso U,fun i hi lo z => ?_⟩
    rw [Coset.total,chi_comp _ _ (by omega),Nat.add_mod,hu i hi lo z,hv i ⟨hi,lo,z⟩,Nat.add_comm]

/-- Every list of generators can be represented by one and the same
positive word across all the stored coordinates. -/
theorem encode (h : M.sys.Reach M.goal)
    (us : List (Transport (integral X) (integral X))) (hs : us ⊆ M.loops) :
    ∃ w, w ⊆ (M.coset h).alphabet ∧ w.length = us.length ∧
      ∀ i, 2 ≤ i → i < (counts X).length →
        (M.coset h).total i w = total us i + (M.base h).val i := by
  induction us with
  | nil =>
    refine ⟨[],by simp,rfl,fun i hi lo => ?_⟩
    change Decision.Table.digit (rowOf (M.base h)) i = 0 + _
    rw [rowOf_spec _ hi lo,Nat.zero_add]
  | cons u us ih =>
    obtain ⟨hu,p⟩ := List.cons_subset.mp hs
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu
    obtain ⟨w,hw,l,val⟩ := ih p
    let a : Coset.Letter := (j,false)
    have mem : a ∈ (M.coset h).alphabet :=
      ((M.coset h).mem_alphabet a).mpr (by simpa [coset,a])
    have vec : (M.coset h).vector a = rowOf M.loops[j] := by simp [Coset.vector,coset,a,hj]
    refine ⟨a::w,List.cons_subset.mpr ⟨mem,hw⟩,by simp [l],fun i hi lo => ?_⟩
    rw [Coset.total,vec,rowOf_spec _ hi lo,val i hi lo,total]
    change _ + M.loops[j].val i = _
    ac_rfl

theorem complete (h : M.sys.Reach M.goal) (w : List G) (hw : w ⊆ M.sys.letters)
    (eq : M.sys.eval w = M.goal) :
    ∃ v, v ⊆ (M.coset h).alphabet ∧ v.length = w.length ∧
      Agrees (counts X) (count X) (M.coset h) v (M.finish w eq).val := by
  obtain ⟨us,hs,l,g⟩ := M.generate h w hw eq
  obtain ⟨v,hv,len,c⟩ := M.encode h us hs
  refine ⟨v,hv,len.trans l,fun i hi lo _ => ?_⟩
  rw [c i hi lo,g i (by omega)]

theorem candidate_reachable (h : M.sys.Reach M.goal) :
    M.candidates = [M.coset h] := dif_pos ((M.visited_iff _).mpr h)

theorem arithmetic (o : M.Oriented) (cov : M.Covers) :
    Unmarked.Arithmetic (chi (A:=X) (B:=Y)) M.candidates := by
  constructor
  · intro C h w hw
    unfold candidates at h
    split at h
    next p =>
      obtain rfl := List.mem_singleton.mp h
      exact M.real o _ w hw
    next => contradiction
  · intro U
    obtain ⟨w,hw,eq,p⟩ := cov U
    have h : M.sys.Reach M.goal := ⟨w,hw,eq⟩
    obtain ⟨v,hv,_,ag⟩ := M.complete h w hw eq
    refine ⟨M.coset h,by simp [M.candidate_reachable h],v,hv,fun i hi lo z => ?_⟩
    exact (ag i hi lo z).trans (p i ⟨hi,lo,z⟩)

theorem ordered_iff (o : M.Oriented) (cov : M.Covers) :
    M.goal ∈ M.visited ↔ Nonempty (Iso X Y) := by
  constructor
  · intro h
    obtain ⟨U,_⟩ := (o ((M.visited_iff _).mp h)).1.realize
    exact ⟨U⟩
  · rintro ⟨U⟩
    obtain ⟨w,hw,eq,_⟩ := cov U
    exact (M.visited_iff _).mpr ⟨w,hw,eq⟩

theorem reject (x : Primitive X) (y : Primitive Y) (o : M.Oriented) (cov : M.Covers)
    (no : M.run = false) : ¬ Topology.Conjugate X Y :=
  rejected_character x y (M.arithmetic o cov) no

theorem correct (x : Primitive X) (y : Primitive Y) (o : M.Oriented) (cov : M.Covers)
    (pos : ∀ t : Representative X Y, Feasible (count X) t.path.value →
      Topology.Conjugate X Y) :
    M.run = true ↔ Topology.Conjugate X Y :=
  decide_with x y (image_iff_arithmetic.mpr (M.arithmetic o cov)) pos

end SFTDimension.Signed.Network
