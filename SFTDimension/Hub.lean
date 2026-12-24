import SFTDimension.HubCount

/-!
Classification by first-return counts when deleting one marked vertex
leaves an acyclic graph. This is the dynamical criterion in §8 of
SFT-signed-paths-and-polynomial-space.

For necessity, suppose the first unequal coefficient is at n. The graph
with fewer returns of length n admits an injection into the other graph
on fixed points of the nth power of the shift. A missing return gives
a missing fixed point. This contradicts conjugacy, which makes the two
finite sets equipotent. No hypothesis that a conjugacy preserves either
mark is needed. The converse actually preserves all marked times.
-/

namespace SFTDimension.Hub
open Bipartite
variable {d e n : Nat} {A : Mat d d} {B : Mat e e} {H : Hub A} {K : Hub B}

/-- An injection obtained by the initial-segment construction cannot
omit a return of length n if the two shifts are conjugate. -/
theorem reverse_le (F : BlockIso A B)
    (h : ∀ m, m ≤ n → H.count m ≤ K.count m) : K.count n ≤ H.count n := by
  apply Nat.le_of_not_gt
  intro lt
  let v := K.unrank n ⟨H.count n,lt⟩
  let z : Fixed B n := ⟨v.val,v.property.1,v.property.2.1⟩
  let f := embed h
  obtain ⟨x,eq⟩ := periodic_surjective F f (embed_injective h) z
  let p : H.Bounded x.val n := H.bounded_period x.property.1 x.property.2
  change f.act p = v.val at eq
  have g : H.Gap x.val 0 n :=
    v.property.gap.transfer (by intro j; rw [f.hit p,eq])
  have same {y : Point B} (b : K.Gap y 0 n) (e : y = v.val) : b.segment = v := by
    subst y
    exact segment_zero _
  have w := same (f.gap p g) eq
  rw [f.segment p g] at w
  have wrong := embed_index h (Nat.le_refl n) g.segment
  change (index (f.send n _ g.segment)).val = _ at wrong
  rw [w] at wrong
  have ev : (index v).val = H.count n := by simp [v]
  exact Nat.ne_of_lt (index g.segment).isLt (wrong.symm.trans ev)

/-- Necessity applies to arbitrary conjugacies, even ones moving the hub. -/
theorem count_eq (F : BlockIso A B) (H : Hub A) (K : Hub B) (n : Nat) :
    H.count n = K.count n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.le_total (H.count n) (K.count n) with le | ge
    · exact Nat.le_antisymm le (reverse_le F (fun m hm => by
        by_cases eq : m = n
        · rwa [eq]
        · exact Nat.le_of_eq (ih m (by omega))))
    · exact Nat.le_antisymm (reverse_le F.flip (fun m hm => by
        by_cases eq : m = n
        · rwa [eq]
        · exact Nat.le_of_eq (ih m (by omega)).symm)) ge

/-- Only the coefficients through the larger graph order are needed. -/
def Match (H : Hub A) (K : Hub B) := ∀ n, n ≤ max d e → H.count n = K.count n

theorem Match.all (h : H.Match K) : H.count = K.count := by
  funext n
  by_cases hn : n ≤ max d e
  · exact h n hn
  · rw [H.count_above (by omega),K.count_above (by omega)]

noncomputable def block (h : H.Match K) : BlockIso A B :=
  let ab := fun n hn => Nat.le_of_eq (h n hn)
  let ba := fun n hn => Nat.le_of_eq (h n hn).symm
  let p : ∀ x, H.Bounded x (max d e) := fun x => H.bounded_order x (Nat.le_max_left d e)
  let q : ∀ y, K.Bounded y (max d e) := fun y => K.bounded_order y (Nat.le_max_right d e)
  { act := fun x => (embed ab).act (p x)
    inv := fun y => (embed ba).act (q y)
    left := fun x => (embed ab).recover (embed ba) (embed_left ab ba) (p x)
    right := fun y => (embed ba).recover (embed ab) (embed_left ba ab) (q y)
    m := d
    n := e
    forward := fun x y => (embed ab).local_word (p x) (p y)
    backward := fun x y => (embed ba).local_word (q x) (q y) }

theorem block_marks (h : H.Match K) (x : Point A) (i : Int) :
    H.Hit x i ↔ K.Hit ((block h).act x) i :=
  (embed (fun n hn => Nat.le_of_eq (h n hn))).hit (H.bounded_order x (Nat.le_max_left d e)) i

theorem block_iff (H : Hub A) (K : Hub B) : Nonempty (BlockIso A B) ↔ H.Match K :=
  ⟨fun ⟨F⟩ n _ => count_eq F H K n,fun h => ⟨block h⟩⟩

theorem conjugate_iff (H : Hub A) (K : Hub B) :
    Topology.Conjugate A B ↔ H.Match K :=
  Topology.block_iff.symm.trans (block_iff H K)

theorem conjugate_iff_counts (H : Hub A) (K : Hub B) :
    Topology.Conjugate A B ↔ H.count = K.count :=
  (conjugate_iff H K).trans ⟨Match.all,fun h n _ => congrFun h n⟩

/-- Finite reference test. It is not the succinct space algorithm. -/
def test (H : Hub A) (K : Hub B) : Bool :=
  decide (∀ i : Fin (max d e + 1), H.count i.val = K.count i.val)

theorem test_iff (H : Hub A) (K : Hub B) :
    H.test K = true ↔ Topology.Conjugate A B := by
  rw [test,decide_eq_true_iff,conjugate_iff H K]
  exact ⟨fun f n hn => f ⟨n,by omega⟩,fun h i => h i.val (by omega)⟩

/-- The extra universal incidence condition in the succinct input. -/
def Universal (H : Hub A) : Prop :=
  ∀ i, 0 < mult A i H.vertex ∧ 0 < mult A H.vertex i

theorem Universal.square (h : H.Universal) (i j : Fin d) : 0 < A.pow 2 (unitVec i) j := by
  let t : Tile A A := ⟨⟨i,H.vertex,⟨0,(h i).1⟩⟩,⟨H.vertex,j,⟨0,(h j).2⟩⟩,rfl⟩
  have hpos : 0 < mult (A.pow 2) i j :=
    Nat.zero_lt_of_lt (pack (show A.thenM A = A.pow 2 from rfl) t).copy.isLt
  unfold mult at hpos
  omega

theorem Universal.primitive (h : H.Universal) : Primitive A :=
  ⟨Nat.zero_lt_of_lt H.vertex.isLt,2,by decide,h.square⟩

theorem strong_iff (ha : H.Universal) (hb : K.Universal) :
    Strong A B ↔ H.Match K :=
  (Williams.conjugate_iff ha.primitive hb.primitive).symm.trans (conjugate_iff H K)

theorem steps (ha : H.Universal) (hb : K.Universal) (h : H.Match K) :
    Steps A B (4*(d+e)+2*min d e+3) :=
  Williams.quantitative ha.primitive hb.primitive (block h)

end SFTDimension.Hub
