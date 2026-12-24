import SFTDimension.Williams

/-!
Williams' equivalence for all square nonnegative integral matrices.
Only the occurrence of every edge is needed for the edge presentation.
A source or sink deletion is one elementary equivalence on the original indices.
-/
namespace SFTDimension.AllSFT
open Bipartite Williams Williams.EdgeNames
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def Live (A : Mat d d) : Prop := ∀ a : Arrow A, ∃ x : Point A, x.word 0 = a

private theorem adjacent (h : Live A) (a b : Arrow A) (link : a.dst = b.src) :
    ∃ x : Point A, x.word 0 = a ∧ x.word 1 = b := by
  obtain ⟨x, hx⟩ := h a
  obtain ⟨y, hy⟩ := h b
  let z : Point A := {
    word := fun t => if t ≤ 0 then x.word t else y.word (t-1)
    next := by
      intro t
      by_cases ht : t < 0
      · rw [if_pos (by omega), if_pos (by omega)]
        exact x.next _
      by_cases he : t = 0
      · subst t
        simpa [hx, hy] using link
      rw [if_neg (by omega), if_neg (by omega), show t+1-1 = t-1+1 by omega]
      exact y.next _ }
  exact ⟨z, hx, hy⟩

noncomputable section
open Classical
variable {X : Type}

def livePart (h : Live A) (f : X → Point A) (hf : Function.Surjective f) :
    Part X where
  size := (OrbitCount.alphabet A).length
  obs x i := name ((f x).word i)
  onto i := by
    obtain ⟨p, hp⟩ := h (read i)
    obtain ⟨x,rfl⟩ := hf p
    exact ⟨x,0,by rw [hp,name_read]⟩

theorem liveRel (h : Live A) (f : X → Point A) (hf : Function.Surjective f) :
    (livePart h f hf).rel = consecutive (A:=A) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨x,t,hx,hy⟩
    change name ((f x).word t) = i at hx
    change name ((f x).word (t+1)) = j at hy
    change (read i).dst = (read j).src
    rw [←hx,←hy,read_name,read_name]
    exact (f x).next t
  · intro eq
    obtain ⟨p,hi,hj⟩ := adjacent h (read i) (read j) eq
    obtain ⟨x,rfl⟩ := hf p
    refine ⟨x,0,?_,?_⟩
    · change name ((f x).word 0) = i
      rw [hi,name_read]
    · change name ((f x).word 1) = j
      rw [hj,name_read]

theorem liveMarkov (h : Live A) (f : X → Point A) (hf : Function.Surjective f) :
    (livePart h f hf).Markov := by
  intro x y i j agree
  have eq : (f x).word i = (f y).word j := name_inj agree
  obtain ⟨z,hz⟩ := hf (splice (f x) (f y) i j eq)
  refine ⟨z,?_,?_⟩
  · intro t ht
    change name ((f z).word t) = name ((f x).word (i+t))
    rw [hz]
    simp [splice,ht]
  · intro t ht
    change name ((f z).word t) = name ((f y).word (j+t))
    rw [hz]
    by_cases he : t = 0
    · subst t; simp [splice,eq]
    · simp [splice,show ¬ t ≤ 0 by omega]

theorem liveNumbered {X : Type} (h : Live A) (f : X → Point A) (hf : Function.Surjective f) :
    ∃ P : Part X, P.Markov ∧ Steps A P.mat 1 ∧
      ∀ x y i j, P.obs x i = P.obs y j ↔ (f x).word i = (f y).word j := by
  refine ⟨livePart h f hf, liveMarkov h f hf, ?_, ?_⟩
  · apply Steps.step (src A) (dst A) (src_dst A)
    rw [Part.mat,liveRel]
    exact dst_src A
  · intro x y i j
    exact ⟨fun eq => name_inj eq,fun eq => congrArg name eq⟩

theorem liveDecompose (rule : SplitRule (Point A)) (ha : Live A) (hb : Live B)
    (F : BlockIso A B) : Steps A B (6*F.m+4*F.n+3) := by
  obtain ⟨P,mp,sp,ep⟩ := liveNumbered ha id (fun x => ⟨x,rfl⟩)
  obtain ⟨Q,mq,sq,eq⟩ := liveNumbered hb F.act (fun y => ⟨F.inv y,F.right y⟩)
  have f : Reads P Q F.m := by
    intro x y i j w
    exact (eq x y i j).mpr (F.forward x y i j
      (fun t l h => (ep _ _ _ _).mp (w t l h)))
  have g : Reads Q P F.n := by
    intro x y i j w
    apply (ep x y i j).mpr
    have := F.backward (F.act x) (F.act y) i j
      (fun t l h => (eq _ _ _ _).mp (w t l h))
    rwa [F.left,F.left] at this
  rw [show 6*F.m+4*F.n+3 = 1+(6*F.m+4*F.n+1)+1 by omega]
  exact (sp.trans (common rule mp mq f g)).trans sq.symm

/-- Pass to the inverse if the inverse has smaller radius. This bound
concerns an unmarked chain, without identifying its map with F. -/
theorem liveBound (ha : Live A) (hb : Live B) (F : BlockIso A B) :
    Steps A B (4*(F.m+F.n)+2*min F.m F.n+3) := by
  by_cases h : F.m ≤ F.n
  · rw [Nat.min_eq_left h,show 4*(F.m+F.n)+2*F.m+3 = 6*F.m+4*F.n+3 by omega]
    exact liveDecompose (splitRule _) ha hb F
  · rw [Nat.min_eq_right (by omega),show 4*(F.m+F.n)+2*F.n+3 = 6*F.n+4*F.m+3 by omega]
    exact (liveDecompose (splitRule _) hb ha F.flip).symm

end

/-- Every edge extends indefinitely on each side, even in the presence of
wandering orbits. -/
theorem live_of_neighbors (p : ∀ a : Arrow A, ∃ b : Arrow A, b.dst = a.src)
    (s : ∀ a : Arrow A, ∃ b : Arrow A, a.dst = b.src) : Live A := by
  intro a
  let L : Nat → Arrow A := Nat.rec a (fun _ x => Classical.choose (p x))
  let R : Nat → Arrow A := Nat.rec a (fun _ x => Classical.choose (s x))
  let w : Int → Arrow A
    | .ofNat n => R n
    | .negSucc n => L (n+1)
  refine ⟨⟨w, ?_⟩, rfl⟩
  intro i
  cases i with
  | ofNat n =>
    rw [show Int.ofNat n + 1 = Int.ofNat (n+1) by rfl]
    exact Classical.choose_spec (s (R n))
  | negSucc n =>
    cases n with
    | zero => exact Classical.choose_spec (p a)
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      exact Classical.choose_spec (p (L (n+1)))

def cut (v : Fin d) : Mat d d where
  act x j := if j = v then 0 else x j
  add _ _ j := by split <;> simp
  pos _ h j := by dsimp only; split <;> first | exact h j | omega

theorem col (A : Mat d d) (v i j : Fin d) :
    mult (A.thenM (cut v)) i j = if j = v then 0 else mult A i j := by
  by_cases h : j = v <;> simp [mult, Mat.thenM, cut, h]

theorem row (A : Mat d d) (v i j : Fin d) :
    mult ((cut v).thenM A) i j = if i = v then 0 else mult A i j := by
  change (A ((cut v) (unitVec i)) j).toNat = _
  rw [show (cut v) (unitVec i) = if i = v then (fun _ => 0) else unitVec i by
    funext j
    by_cases h : i = v
    · subst i
      by_cases hj : j = v <;> simp [cut, unitVec, hj, Ne.symm, eq_comm]
    · by_cases hj : j = v <;> simp [cut, unitVec, hj, h]]
  split <;> simp [mult]

theorem by_mult {M N : Mat d e} (h : ∀ i j, mult M i j = mult N i j) : M = N := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  funext j
  rw [← mult_cast,← mult_cast,h]


private theorem peel (A : Mat d d) (l : List (Fin d))
    (hl : ∀ i j, 0 < mult A i j → i ∈ l ∧ j ∈ l) (h : ¬ Live A) :
    ∃ (v : Fin d) (T : Mat d d), v ∈ l ∧ Steps A T 1 ∧
        ∀ i j, 0 < mult T i j → 0 < mult A i j ∧ i ≠ v ∧ j ≠ v := by
  by_cases hp : ∀ a : Arrow A, ∃ b : Arrow A, b.dst = a.src
  · have hs : ¬ ∀ a : Arrow A, ∃ b : Arrow A, a.dst = b.src :=
      fun g => h (live_of_neighbors hp g)
    obtain ⟨a, ha⟩ := Classical.not_forall.mp hs
    have z (j : Fin d) : mult A a.dst j = 0 := by
      apply Classical.byContradiction
      intro hn
      exact ha ⟨⟨a.dst, j, ⟨0, Nat.pos_of_ne_zero hn⟩⟩, rfl⟩
    refine ⟨a.dst, A.thenM (cut a.dst), (hl _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.copy.isLt)).2,
      .step (cut a.dst) A (by_mult ?_) rfl, ?_⟩
    · intro i j
      rw [row]
      split
      · subst i
        exact (z _).symm
      · rfl
    · intro i j
      rw [col]
      split
      · simp
      · exact fun g => ⟨g, fun eq => by subst i; rw [z] at g; omega, by assumption⟩
  · obtain ⟨a, ha⟩ := Classical.not_forall.mp hp
    have z (i : Fin d) : mult A i a.src = 0 := by
      apply Classical.byContradiction
      intro hn
      exact ha ⟨⟨i, a.src, ⟨0, Nat.pos_of_ne_zero hn⟩⟩, rfl⟩
    refine ⟨a.src, (cut a.src).thenM A, (hl _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.copy.isLt)).1,
      .step A (cut a.src) (by_mult ?_) rfl, ?_⟩
    · intro i j
      rw [col]
      split
      · subst j
        exact (z _).symm
      · rfl
    · intro i j
      rw [row]
      split
      · simp
      · exact fun g => ⟨g, by assumption, fun eq => by subst j; rw [z] at g; omega⟩

private theorem trim_aux (A : Mat d d) (l : List (Fin d))
    (hl : ∀ i j, 0 < mult A i j → i ∈ l ∧ j ∈ l) :
    ∃ (T : Mat d d) (k : Nat), Live T ∧ Steps A T k ∧ k ≤ l.length := by
  by_cases h : Live A
  · exact ⟨A, 0, h, .refl A, Nat.zero_le _⟩
  obtain ⟨v, U, hv, s, g⟩ := peel A l hl h
  have pos : 0 < l.length := List.length_pos_of_mem hv
  have lt : (l.erase v).length < l.length := by
    rw [List.length_erase_of_mem hv]
    omega
  obtain ⟨T, k, ht, t, hk⟩ := trim_aux U (l.erase v) (by
    intro i j a
    obtain ⟨b, hi, hj⟩ := g i j a
    exact ⟨(List.mem_erase_of_ne hi).mpr (hl _ _ b).1,
           (List.mem_erase_of_ne hj).mpr (hl _ _ b).2⟩)
  exact ⟨T, 1+k, ht, s.trans t, by omega⟩
termination_by l.length

theorem trim (A : Mat d d) :
    ∃ (T : Mat d d) (k : Nat), Live T ∧ Steps A T k ∧ k ≤ d := by
  simpa only [List.length_finRange] using trim_aux A (List.finRange d)
    (fun i j _ => ⟨List.mem_finRange i,List.mem_finRange j⟩)


/-- A common bound for arbitrary presentations. The additional term
covers deleting transient sources and sinks and composing their codes. -/
theorem quantitative (F : BlockIso A B) :
    ∃ k, Steps A B k ∧ k ≤ 4*(F.m+F.n)+2*min F.m F.n+3+11*(d+e) := by
  obtain ⟨P, p, hp, sp, lp⟩ := trim A
  obtain ⟨Q, q, hq, sq, lq⟩ := trim B
  obtain ⟨g, gm, gn⟩ := sp.symm.block
  obtain ⟨t, tm, tn⟩ := sq.block
  let H := (g.thenIso F).thenIso t
  refine ⟨_, (sp.trans (liveBound hp hq H)).trans sq.symm, ?_⟩
  simp only [H, BlockIso.thenIso, gm, gn, tm, tn]
  omega

theorem block_iff : Nonempty (BlockIso A B) ↔ Strong A B := by
  constructor
  · rintro ⟨F⟩
    obtain ⟨_, s, _⟩ := quantitative F
    exact s.strong
  · exact Strong.block

/-- Two-sided edge shifts on arbitrary finite directed multigraphs,
including empty graphs, are conjugate exactly for strong shift equivalence. -/
theorem conjugate_iff : Topology.Conjugate A B ↔ Strong A B :=
  Topology.block_iff.symm.trans block_iff

theorem continuous_iff :
    (∃ F : Point A → Point B, Topology.Continuous F ∧ Topology.Commutes F ∧
        Function.Injective F ∧ Function.Surjective F) ↔ Strong A B :=
  Topology.continuous_bijection_iff.symm.trans conjugate_iff

end SFTDimension.AllSFT
