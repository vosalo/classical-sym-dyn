import SFTDimension.TransportRangeAlgebra

/-!
Extracting all-period character generators from the finite arithmetic
graph of directed integral transports. A directed transition can be a
self-loop with identity transport for an inapplicable letter. The object at
each vertex may have a different rank and need not be nonnegative. Matrix
isomorphisms are composed first and their costs are then read out.

We do not require a transition to be a permutation of the vertex set.
Loops use the inverse signed transport, not an inverse transition.
-/

namespace SFTDimension.Signed
open FiniteImage
variable {d e : Nat} {X : Mat d d} {Y : Mat e e} {Q G : Type}

structure Network (X : Mat d d) (Y : Mat e e) (Q G : Type) where
  sys : System Q G
  vertices : List Q
  bounded : sys.Bounds vertices
  goal : Q
  size : Q → Nat
  clock : (q : Q) → ZMat (size q) (size q)
  inlet : Transport (integral X) (clock sys.start)
  outlet : Transport (clock goal) (integral Y)
  edge : (q : Q) → (a : G) → Transport (clock q) (clock (sys.step q a))

namespace Network
variable (M : Network X Y Q G)

def route : (w : List G) → Transport (integral X) (M.clock (M.sys.eval w))
  | [] => M.inlet
  | a :: w => (route w).comp (M.edge (M.sys.eval w) a)

def ending (w : List G) (q : Q) (eq : M.sys.eval w = q) :
    Transport (integral X) (M.clock q) := eq ▸ M.route w

theorem ending_val (w : List G) (q : Q) (eq : M.sys.eval w = q) (i : Nat) :
    (M.ending w q eq).val i = (M.route w).val i := by
  subst q; rfl

def finish (w : List G) (eq : M.sys.eval w = M.goal) :
    Transport (integral X) (integral Y) := (M.ending w M.goal eq).comp M.outlet

variable [DecidableEq Q]

def rounds := M.vertices.length - 1

def visited := keys (M.sys.scan M.rounds)

theorem visited_iff (q : Q) : q ∈ M.visited ↔ M.sys.Reach q :=
  M.sys.exact_image M.bounded (by unfold rounds; omega) q

omit [DecidableEq Q] in
theorem reaches_start : M.sys.Reach M.sys.start := ⟨[],by simp,rfl⟩

def chosen (q : Q) (h : M.sys.Reach q) : Transport (integral X) (M.clock q) :=
  M.ending (M.sys.rep M.rounds q) q
    (M.sys.rep_spec M.bounded (by unfold rounds; omega) h).2.1

theorem chosen_start (i : Nat) :
    (M.chosen M.sys.start M.reaches_start).val i = M.inlet.val i := by
  unfold chosen
  rw [ending_val,System.rep_start]
  rfl

def base (h : M.sys.Reach M.goal) := (M.chosen M.goal h).comp M.outlet

def loopAt (q : Q) (hq : M.sys.Reach q) (a : G) (ha : a ∈ M.sys.letters) :
    Transport (integral X) (integral X) :=
  ((M.chosen q hq).comp (M.edge q a)).comp
    (M.chosen _ (M.sys.reach_step hq ha)).flip

def loops : List (Transport (integral X) (integral X)) :=
  M.visited.attach.flatMap fun q =>
    M.sys.letters.attach.map fun a =>
      M.loopAt q.val ((M.visited_iff _).mp q.property) a.val a.property

theorem loop_mem (q : Q) (hq : M.sys.Reach q) (a : G) (ha : a ∈ M.sys.letters) :
    M.loopAt q hq a ha ∈ M.loops :=
  List.mem_flatMap.mpr ⟨⟨q,(M.visited_iff q).mpr hq⟩,List.mem_attach ..,
    List.mem_map.mpr ⟨⟨a,ha⟩,List.mem_attach ..,rfl⟩⟩

theorem loops_length : M.loops.length ≤ M.vertices.length * M.sys.letters.length := by
  simp only [loops,List.length_flatMap,List.length_map,List.length_attach,List.map_const',
    List.sum_replicate_nat,visited,length_keys]
  exact Nat.mul_le_mul_right _ (M.sys.states_le M.bounded M.rounds)

def total : List (Transport (integral X) (integral X)) → Nat → Nat
  | [], _ => 0
  | u :: us, i => u.val i + total us i

private theorem close (a b c d s i : Nat) (cancel : (c+d) % i = 0) :
    (((a+b) % i + d) % i + s + c) % i = ((s+a) % i + b) % i := by
  rw [Nat.mod_add_mod (s+a) i b]
  have e : ((a+b)%i+d)%i+s+c = ((a+b)%i+d)%i+(s+c) := Nat.add_assoc .. 
  rw [e,Nat.mod_add_mod,Nat.add_assoc ((a+b)%i),Nat.mod_add_mod,← Nat.add_assoc,
    show a+b+d+(s+c) = (s+a+b)+(c+d) by ac_rfl,
    ← Nat.add_mod_mod, cancel,Nat.add_zero]

theorem decompose (w : List G) (hw : w ⊆ M.sys.letters) :
    ∃ us, us ⊆ M.loops ∧ us.length = w.length ∧
      ∀ i, 0 < i →
        (total us i + (M.chosen (M.sys.eval w) ⟨w,hw,rfl⟩).val i) % i = (M.route w).val i := by
  induction w with
  | nil =>
    refine ⟨[],by simp,rfl,fun i hi => ?_⟩
    change (0 + (M.chosen M.sys.start _).val i) % i = M.inlet.val i
    rw [M.chosen_start,Nat.zero_add,Nat.mod_eq_of_lt (M.inlet.bound hi)]
  | cons a w ih =>
    obtain ⟨ha,h⟩ := List.cons_subset.mp hw
    obtain ⟨us,hs,l,val⟩ := ih h
    let q := M.sys.eval w
    have hq : M.sys.Reach q := ⟨w,h,rfl⟩
    let next := M.sys.step q a
    have hn : M.sys.Reach next := M.sys.reach_step hq ha
    refine ⟨M.loopAt q hq a ha :: us,List.cons_subset.mpr ⟨M.loop_mem q hq a ha,hs⟩,
      by simp [l],fun i hi => ?_⟩
    rw [total,route,Transport.comp_val _ _ hi,← val i hi]
    unfold loopAt
    rw [Transport.comp_val _ _ hi,Transport.comp_val _ _ hi]
    exact close _ _ _ _ _ _ ((M.chosen next hn).flip_zero hi)

theorem generate (h : M.sys.Reach M.goal) (w : List G)
    (hw : w ⊆ M.sys.letters) (eq : M.sys.eval w = M.goal) :
    ∃ us, us ⊆ M.loops ∧ us.length = w.length ∧
      ∀ i, 0 < i → (total us i + (M.base h).val i) % i = (M.finish w eq).val i := by
  obtain ⟨us,hs,l,val⟩ := M.decompose w hw
  refine ⟨us,hs,l,fun i hi => ?_⟩
  have v := val i hi
  have e : (M.chosen (M.sys.eval w) ⟨w,hw,rfl⟩).val i =
      (M.chosen M.goal h).val i := by
    exact (show ∀ x y, (p : M.sys.Reach x) → (r : M.sys.Reach y) → x = y →
      (M.chosen x p).val i = (M.chosen y r).val i by
        intro x y p r he; subst y; rfl) _ _ _ _ eq
  rw [e] at v
  rw [base,finish,Transport.comp_val _ _ hi,Transport.comp_val _ _ hi,ending_val,
    Nat.add_mod_mod,← Nat.add_assoc,← Nat.mod_add_mod,v]

end Network
end SFTDimension.Signed
