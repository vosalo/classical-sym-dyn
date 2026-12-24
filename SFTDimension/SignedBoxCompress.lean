import SFTDimension.SignedBox

/-!
Shortening words in a signed network with bounded vertices.

At each vertex choose a return along the reverse of a fixed path from the
source. Evaluate each closed detour back at the source, where orientation
is defined. The accumulated residues together with the vertex determine all
future normalized characters. Thus a repeated state may be removed even
when some intermediate clocks are signed or singular.
-/
namespace SFTDimension.Signed.Network
open LocalDecision FiniteImage

variable {d e : Nat} {X : Mat d d} {Y : Mat e e} {Q G : Type}
  [DecidableEq Q] (M : Network X Y Q G) (x : Primitive X) (y : Primitive Y)

private def charge (q : Q) (a : G) (i : Nat) : Nat :=
  if h : q ∈ M.visited ∧ M.sys.step q a ∈ M.visited then
    let u := M.chosen q ((M.visited_iff _).mp h.1)
    let v := M.chosen (M.sys.step q a) ((M.visited_iff _).mp h.2)
    ((((u.comp (M.edge q a)).comp v.flip).normalize x x).val).val i
  else 0

/-- State of the clock together with the costs at all indices below k.
Index zero serves as a dummy and always carries the value zero. -/
def lifted (k : Nat) : System (Q × (Fin k → Fin k)) G where
  start := (M.sys.start,fun i => ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩)
  letters := M.sys.letters
  step z a := (M.sys.step z.1 a,fun i =>
    if h : 0 < i.val then ⟨((z.2 i).val + M.charge x z.1 a i.val) % i.val,
      Nat.lt_trans (Nat.mod_lt _ h) i.isLt⟩ else i)

private theorem projected (k : Nat) (w : List G) :
    ((M.lifted x k).eval w).1 = M.sys.eval w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (fun q => M.sys.step q a) ih

private def allStates (k : Nat) : List (Q × (Fin k → Fin k)) :=
  M.vertices.flatMap fun q => (vectors (List.finRange k) k).map (fun r => (q,r))

omit [DecidableEq Q] in
private theorem allStates_length (k : Nat) :
    (M.allStates k).length = M.vertices.length * k^k := by
  have v (n : Nat) : (vectors (List.finRange k) n).length = k^n := by
    induction n with
    | zero => simp [vectors]
    | succ n ih =>
      simp only [vectors,List.length_flatMap,List.length_map,ih,List.map_const',
        List.sum_replicate_nat,List.length_finRange,Nat.pow_succ,Nat.mul_comm]
  simp only [allStates,List.length_flatMap,List.length_map,v,List.map_const',
    List.sum_replicate_nat]

private theorem liftedBounds (k : Nat) : (M.lifted x k).Bounds (M.allStates k) := by
  rintro _ ⟨w,hw,rfl⟩
  refine List.mem_flatMap.mpr ⟨_,M.bounded _ ⟨w,hw,M.projected x k w |>.symm⟩,
    List.mem_map.mpr ⟨_,mem_vectors (List.mem_finRange) _,rfl⟩⟩

private theorem residue (k : Nat) (w : List G) (hw : w ⊆ M.sys.letters)
    (a : G) (ha : a ∈ M.sys.letters) (i : Fin k) (hi : 0 < i.val) :
    (((M.lifted x k).eval (a::w)).2 i).val =
      ((((M.lifted x k).eval w).2 i).val +
        ((M.loopAt (M.sys.eval w) ⟨w,hw,rfl⟩ a ha).normalize x x).val.val i.val) % i.val := by
  have h : M.sys.Reach (M.sys.eval w) := ⟨w,hw,rfl⟩
  have hp := (M.visited_iff _).mpr h
  have hq := (M.visited_iff _).mpr (M.sys.reach_step h ha)
  rw [System.eval]
  dsimp only [lifted] at *
  rw [dif_pos hi]
  dsimp only
  have proj := M.projected x k w
  unfold lifted at proj
  rw [proj,charge,dif_pos (And.intro hp hq)]
  rfl

/-- If a path at q is followed by any continuation to the target, its
normalized character is its stored cost plus the normalized character of
the fixed path to q followed by the same continuation. -/
private theorem future (k : Nat) (w : List G) (hw : w ⊆ M.sys.letters)
    (t : Transport (M.clock (M.sys.eval w)) (integral Y)) (i : Fin k) (hi : 0 < i.val) :
    (((M.route w).comp t).normalize x y).val.val i.val =
      ((((M.lifted x k).eval w).2 i).val +
        (((M.chosen _ ⟨w,hw,rfl⟩).comp t).normalize x y).val.val i.val) % i.val := by
  induction w with
  | nil =>
    change ((M.inlet.comp t).normalize x y).val.val i.val =
      (0 + (((M.chosen M.sys.start M.reaches_start).comp t).normalize x y).val.val i.val) % i.val
    rw [M.start_chosen,Nat.zero_add,Nat.mod_eq_of_lt (Transport.bound _ hi)]
  | cons a w ih =>
    obtain ⟨ha,h⟩ := List.cons_subset.mp hw
    let q := M.sys.eval w
    have hq : M.sys.Reach q := ⟨w,h,rfl⟩
    let edge := M.edge q a
    let v := M.chosen (M.sys.step q a) (M.sys.reach_step hq ha)
    let r := M.loopAt q hq a ha
    have swap :
        (((M.chosen q hq).comp (edge.comp t)).normalize x y).val.val i.val =
          ((r.normalize x x).val.val i.val +
            ((v.comp t).normalize x y).val.val i.val) % i.val := by
      rw [← Transport.normalized_comp _ _ _ hi]
      refine Transport.normalized_aligned x y ?_ hi
      apply Transport.Aligned.trans _ (Transport.detour ((M.chosen q hq).comp edge) v t).symm
      exact ⟨0,0,by simp [Transport.comp,Nat.add_assoc],fun _ => rfl⟩
    have rearrange : ((M.route (a::w)).comp t).Aligned ((M.route w).comp (edge.comp t)) := by
      rw [route]
      exact ⟨0,0,by simp [Transport.comp,Nat.add_assoc,edge,q],fun _ => rfl⟩
    rw [Transport.normalized_aligned x y rearrange hi,ih h (edge.comp t),swap,
      M.residue x k w h a ha i hi,Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
    rfl

private theorem finish_cost (k : Nat) (w : List G) (hw : w ⊆ M.sys.letters)
    (e : M.sys.eval w = M.goal) (i : Fin k) (hi : 0 < i.val) :
    ((M.finish w e).normalize x y).val.val i.val =
      ((((M.lifted x k).eval w).2 i).val +
        ((M.base ⟨w,hw,e⟩).normalize x y).val.val i.val) % i.val := by
  have aux (q : Q) (eq : M.sys.eval w = q) (out : Transport (M.clock q) (integral Y)) :
      (((M.ending w q eq).comp out).normalize x y).val.val i.val =
        ((((M.lifted x k).eval w).2 i).val +
          (((M.chosen q ⟨w,hw,eq⟩).comp out).normalize x y).val.val i.val) % i.val := by
    subst q
    exact M.future x y k w hw out i hi
  exact aux M.goal e M.outlet

/-- A word of arbitrary length can be replaced by a word shorter than
the number of augmented vertices, preserving the normalized characters
at every positive period strictly below the cutoff k. -/
theorem compress (k : Nat) (w : List G) (hw : w ⊆ M.sys.letters)
    (e : M.sys.eval w = M.goal) :
    ∃ v, v ⊆ M.sys.letters ∧ v.length < M.vertices.length * k^k ∧
      ∃ g : M.sys.eval v = M.goal, ∀ i, 0 < i → i < k →
        ((M.finish v g).normalize x y).val.val i =
          ((M.finish w e).normalize x y).val.val i := by
  let L := M.lifted x k
  let n := (M.allStates k).length - 1
  let v := L.rep n (L.eval w)
  have reached : L.Reach (L.eval w) := ⟨w,hw,rfl⟩
  have b : L.Bounds (M.allStates k) := M.liftedBounds x k
  have pos := List.length_pos_of_mem (b _ reached)
  obtain ⟨hv,eq,len⟩ := L.rep_spec b (n:=n) (by unfold n; omega) reached
  have eq' : L.eval v = L.eval w := eq
  have g : M.sys.eval v = M.goal :=
    (M.projected x k v).symm.trans ((congrArg Prod.fst eq').trans ((M.projected x k w).trans e))
  refine ⟨v,hv,?_,g,fun i hi lo => ?_⟩
  · rw [← M.allStates_length]
    change v.length ≤ n at len
    unfold n at len
    omega
  · let j : Fin k := ⟨i,lo⟩
    exact (M.finish_cost x y k v hv g j hi).trans
      ((congrArg (fun z : Q × (Fin k → Fin k) => ((z.2 j).val +
        ((M.base ⟨w,hw,e⟩).normalize x y).val.val i) % i) eq').trans
        (M.finish_cost x y k w hw e j hi).symm)

end SFTDimension.Signed.Network

namespace SFTDimension.SignedBox
open Signed Signed.Effective OrbitCount
variable {d e D H : Nat} {X : Mat d d} {Y : Mat e e}

/-- Specialization to the variable-order graph. This bounds a word
realizing the same normalized missing-period characters. It asserts no
equality of the original dimension isomorphisms. -/
theorem Chain.compress (x : Primitive X) (y : Primitive Y)
    {u : Transport (integral X) (integral Y)} (c : Chain X Y D H (integral Y) u) :
    let M := network X Y D H
    ∃ w, w ⊆ M.sys.letters ∧
      w.length < (states X Y D H).length * (counts X).length ^ (counts X).length ∧
      ∃ e : M.sys.eval w = M.goal, ∀ i, Data.Gap X i →
        ((M.finish w e).normalize x y).val.val i = (u.normalize x y).val.val i := by
  let M := network X Y D H
  obtain ⟨v,hv,e,a⟩ := c.word
  obtain ⟨w,hw,b,g,j⟩ := M.compress x y (counts X).length v hv e
  refine ⟨w,hw,b,g,fun i h => ?_⟩
  have pi : 0 < i := by have := h.1; omega
  exact (j i pi h.2.1).trans (Transport.normalized_aligned x y a pi)

end SFTDimension.SignedBox
