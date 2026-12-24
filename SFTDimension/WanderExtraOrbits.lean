import SFTDimension.WanderExtraIntrinsic

/-!
# Conjugacy with an SFT having finitely many orbits and only fixed periodic points

This identifies the domain of the intrinsic wandering test without
reference to a presentation or a reachability relation. Orbit representatives
need only exist. The executable guard and decision procedure take the
two original matrices as input.
-/

namespace SFTDimension.WanderExtra
open Bipartite Topology Components OrbitCount PeriodBound
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {v : Fin d}

/-- Finitely many orbits under the full integer shift action.
The list may include repetitions and may be empty. -/
def FiniteOrbits (A : Mat d d) : Prop :=
  ∃ l : List (Point A), ∀ x : Point A, ∃ y ∈ l, Same x y

/-- All periodic points have least period one. -/
def PeriodicFixed (A : Mat d d) : Prop :=
  ∀ x : Point A, PeriodicPoint x → x.shift 1 = x

theorem FiniteOrbits.pull (h : FiniteOrbits B) (s : Strong A B) : FiniteOrbits A := by
  obtain ⟨F⟩ := AllSFT.block_iff.mpr s
  obtain ⟨l,p⟩ := h
  refine ⟨l.map F.inv,?_⟩
  intro x
  obtain ⟨y,m,i,e⟩ := p (F.act x)
  refine ⟨F.inv y,List.mem_map.mpr ⟨y,m,rfl⟩,i,?_⟩
  rw [← e,F.backward.shift,F.left]

theorem PeriodicFixed.pull (h : PeriodicFixed B) (s : Strong A B) : PeriodicFixed A := by
  obtain ⟨F⟩ := AllSFT.block_iff.mpr s
  rintro x ⟨n,hn,eq⟩
  exact (F.period x 1).mp (h _ ⟨n,hn,(F.period x n).mpr eq⟩)

private theorem all_loops_fixed (h : Wandering.Shape A) (x : Point A)
    (loops : ∀ i, (x.word i).src = (x.word i).dst) : x.shift 1 = x := by
  have stay (a : Arrow A) (l : a.src = a.dst) : a = Wandering.stay h a.src := by
    obtain ⟨i,j,k⟩ := a
    change i = j at l
    subst j
    have := h.1 i
    exact congrArg (fun c => Arrow.mk (R := A) i i c) (Fin.ext (by change k.val = 0; omega))
  apply Point.ext
  funext i
  change x.word (1+i) = x.word i
  rw [Int.add_comm]
  exact (stay _ (loops _)).trans
    ((congrArg (Wandering.stay h) ((x.next i).symm.trans (loops i).symm)).trans
      (stay _ (loops i)).symm)

theorem finite_of_shape (h : Wandering.Shape A) : FiniteOrbits A := by
  refine ⟨OrbitCount.fixed A 1 ++ (alphabet A).map (Wandering.crossing h),?_⟩
  intro x
  by_cases loops : ∀ i, (x.word i).src = (x.word i).dst
  · exact ⟨x,List.mem_append.mpr (.inl (mem_fixed.mpr
      ⟨by decide,all_loops_fixed h x loops⟩)),Same.refl _⟩
  obtain ⟨i,hi⟩ := Classical.not_forall.mp loops
  refine ⟨Wandering.crossing h (x.word i),List.mem_append.mpr
    (.inr (List.mem_map.mpr ⟨_,mem_alphabet _,rfl⟩)),i,?_⟩
  exact Wandering.forced h _ hi (by simp [Point.shift])

theorem HeightTwo.finite (h : HeightTwo A) : FiniteOrbits A := by
  obtain ⟨_,_,p,s⟩ := (height_iff_presentation A).mp h
  exact (finite_of_shape p).pull (AllSFT.conjugate_iff.mp s)

theorem HeightTwo.periodic (h : HeightTwo A) : PeriodicFixed A := by
  intro x hx
  have n := hx.nonwandering
  have loop := leads_iff.mp (nonwandering_iff.mp n)
  have f : Leads x (x.shift 1) := leads_iff.mpr (fun i j => loop i (1+j))
  have g : Leads (x.shift 1) x := leads_iff.mpr (fun i j => loop (1+i) j)
  exact (h _ _ _ n g f).elim id Eq.symm

/-! Any non-loop edge of such a shift can occur at most once in a point.
Two occurrences would enclose a closed walk, producing a periodic point
which moves. -/

private theorem closed_pair (h : PeriodicFixed A) {n : Nat}
    (p : Walk A v v n) (hn : 1 < n) : p.edge 0 = p.edge 1 := by
  have pos : 0 < n := by omega
  have e := h _ ⟨n,pos,p.shift_repeat pos⟩
  have a : (p.repeatPoint pos).word 0 = (p.repeatPoint pos).word 1 :=
    congrArg (fun z : Point A => z.word 0) e.symm
  have w := p.symbol pos 0 pos
  have u := p.symbol pos 1 hn
  rw [Int.natCast_zero] at w
  rw [Int.natCast_one] at u
  exact w.symm.trans (a.trans u)

private theorem at_most_one_loop (h : PeriodicFixed A) (i : Fin d) : mult A i i ≤ 1 := by
  by_cases e : mult A i i ≤ 1
  · exact e
  let a : Arrow A := ⟨i,i,⟨0,by omega⟩⟩
  let b : Arrow A := ⟨i,i,⟨1,by omega⟩⟩
  let p : Walk A i i 0 := ⟨fun _ => a,rfl,rfl,by intros; omega⟩
  let q : Walk A i i 2 := Walk.cons a rfl (Walk.cons b rfl p)
  have eq : a = b := closed_pair h q (by decide)
  have impossible : 0 = 1 := congrArg (fun o => o.copy.val) eq
  omega

private theorem no_return (h : PeriodicFixed A) (a : Arrow A) (ne : a.src ≠ a.dst)
    (r : Reach A a.dst a.src) : False := by
  obtain ⟨n,hn,⟨p⟩⟩ := r.walk a rfl
  have e : a = p.edge 0 := closed_pair h (Walk.cons a rfl p) (by omega)
  exact ne ((congrArg Arrow.src e).trans p.start)

theorem occurrence_unique (h : PeriodicFixed A) (a : Arrow A) (ne : a.src ≠ a.dst)
    (x : Point A) {i j : Int} (u : x.word i = a) (w : x.word j = a) : i = j := by
  have no_pair (i j : Int) (u : x.word i = a) (w : x.word j = a) (lt : i < j) : False := by
    have s : vertex x (i+1) = a.dst := (x.next i).symm.trans (congrArg Arrow.dst u)
    have t : vertex x j = a.src := congrArg Arrow.src w
    by_cases e : i+1 = j
    · rw [e] at s
      exact ne (t.symm.trans s)
    apply no_return h a ne
    rw [← s,← t]
    exact along x (by omega)
  have l : ¬ i < j := no_pair i j u w
  have r : ¬ j < i := no_pair j i w u
  omega

/-- For two specified non-loop arrows, every orbit realizes at most one
displacement. A finite list of orbit representatives gives a common bound. -/
theorem displacement_bound (h : FiniteOrbits A) (p : PeriodicFixed A)
    (a b : Arrow A) (na : a.src ≠ a.dst) (nb : b.src ≠ b.dst) :
    ∃ m : Int, ∀ (x : Point A) (i j : Int), x.word i = a → x.word j = b → j-i ≤ m := by
  have one (x : Point A) : ∃ m : Int, ∀ i j : Int,
      x.word i = a → x.word j = b → j-i ≤ m := by
    by_cases occ : ∃ i j, x.word i = a ∧ x.word j = b
    · obtain ⟨i,j,u,w⟩ := occ
      refine ⟨j-i,?_⟩
      intro r s hr hs
      rw [occurrence_unique p a na x hr u,occurrence_unique p b nb x hs w]
      exact Int.le_refl _
    · exact ⟨0,fun i j u w => (occ ⟨i,j,u,w⟩).elim⟩
  have many (l : List (Point A)) : ∃ m : Int, ∀ x ∈ l, ∀ i j : Int,
      x.word i = a → x.word j = b → j-i ≤ m := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons y l ih =>
      obtain ⟨m,hm⟩ := one y
      obtain ⟨n,hn⟩ := ih
      refine ⟨max m n,?_⟩
      intro x hx i j u w
      rcases List.mem_cons.mp hx with rfl|e
      · have := hm _ _ u w
        omega
      · have := hn _ e _ _ u w
        omega
  obtain ⟨l,covers⟩ := h
  obtain ⟨m,hm⟩ := many l
  refine ⟨m,?_⟩
  intro x i j u w
  obtain ⟨y,e,k,rfl⟩ := covers x
  have z := hm _ e (i-k) (j-k) (by simp [Point.shift,show k+(i-k) = i by omega,u])
    (by simp [Point.shift,show k+(j-k) = j by omega,w])
  omega

private theorem no_middle (h : FiniteOrbits A) (p : PeriodicFixed A) (s : AllSFT.Live A)
    (i t j : Fin d) (ne : i ≠ t) (ne' : j ≠ t)
    (u : 0 < mult A i t) (w : 0 < mult A t j) : mult A t t = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  let a : Arrow A := ⟨i,t,⟨0,u⟩⟩
  let b : Arrow A := ⟨t,j,⟨0,w⟩⟩
  let c : Arrow A := ⟨t,t,⟨0,pos⟩⟩
  obtain ⟨m,hm⟩ := displacement_bound h p a b ne (Ne.symm ne')
  obtain ⟨x,xe⟩ := s a
  obtain ⟨y,ye⟩ := s b
  let n : Int := max m 1 + 1
  have big : 1 < n := by omega
  let z : Point A := {
    word k := if k ≤ 0 then x.word k else if k < n then c else y.word (k-n)
    next k := by
      by_cases neg : k < 0
      · rw [if_pos (by omega),if_pos (by omega)]
        exact x.next _
      by_cases zero : k = 0
      · subst k; rw [if_pos (by omega),if_neg (by omega),if_pos (by omega),xe]
      rw [if_neg (show ¬ k ≤ 0 by omega),if_neg (show ¬ k+1 ≤ 0 by omega)]
      by_cases mid : k+1 < n
      · rw [if_pos (by omega),if_pos mid]
      by_cases last : k+1 = n
      · rw [if_pos (by omega),if_neg mid,last,Int.sub_self,ye]
      rw [if_neg (by omega),if_neg mid,show k+1-n = k-n+1 by omega]
      exact y.next _ }
  have eq : z.word n = b := by simp [z,show ¬ n ≤ 0 by omega,ye]
  have := hm z 0 n (by simp [z,xe]) eq
  omega

/-- Order the loopless vertices by the number of their predecessors.
A directed edge increases this number unless its source lies on a cycle. -/
private theorem short_of_orbits (h : FiniteOrbits A) (p : PeriodicFixed A)
    (s : AllSFT.Live A) : Short A := by
  refine ⟨at_most_one_loop p,no_middle h p s,?_⟩
  let b := fun i k => decide (Reach A k i)
  let l := fun i => (List.finRange d).filter (b i)
  refine ⟨fun i => (l i).length,?_⟩
  intro i j zi _ a
  have e : Reach A i j := Route.edge a
  have z : ¬ Reach A i i := by
    intro hi
    obtain ⟨x,periodic,eq⟩ := hi.periodic
    have dest : (x.word 0).dst = i := by
      rw [x.next]
      exact (congrArg (fun q : Point A => vertex q 0) (p x periodic)).trans eq
    have pos := Nat.zero_lt_of_lt (x.word 0).copy.isLt
    change (x.word 0).src = i at eq
    rw [eq,dest,zi] at pos
    omega
  have eq : l i = (l j).filter (b i) := by
    unfold l
    rw [List.filter_filter]
    apply List.filter_congr
    intro k _
    by_cases r : Reach A k i
    · simp [b,r,r.trans e]
    · simp [b,r]
  change (l i).length < (l j).length
  rw [eq]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨i,by simp [l,b,e], by simp [b,z]⟩

/-- The intrinsic wandering test recognizes exactly the shifts with finitely
many orbits and with no periodic orbits of length greater than one. -/
theorem height_iff_orbits (A : Mat d d) : HeightTwo A ↔ FiniteOrbits A ∧ PeriodicFixed A := by
  refine ⟨fun h => ⟨h.finite,h.periodic⟩,?_⟩
  rintro ⟨h,p⟩
  obtain ⟨e,s⟩ := trimmed_spec A
  exact (height_iff A).mpr (short_of_orbits (h.pull e.symm) (p.pull e.symm) s)

def recognizes (A : Mat d d) : Bool := accepts (trimmed A)

theorem recognizes_iff (A : Mat d d) :
    recognizes A = true ↔ FiniteOrbits A ∧ PeriodicFixed A :=
  (accepts_iff _).trans ((height_iff A).symm.trans (height_iff_orbits A))

theorem test_orbits_iff
    (h : (FiniteOrbits A ∧ PeriodicFixed A) ∨ (FiniteOrbits B ∧ PeriodicFixed B)) :
    test A B = true ↔ Conjugate A B :=
  test_iff (h.imp (height_iff_orbits A).mpr (height_iff_orbits B).mpr)

def decideOrbits
    (h : (FiniteOrbits A ∧ PeriodicFixed A) ∨ (FiniteOrbits B ∧ PeriodicFixed B)) :
    Decidable (Conjugate A B) :=
  decidable_of_iff (test A B = true) (test_orbits_iff h)

end SFTDimension.WanderExtra
