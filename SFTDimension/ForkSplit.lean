import SFTDimension.ShearRaw

/-! Source extraction for every finite graph with cofinite return times.
Vertex order and component boundaries are unconstrained. -/
namespace SFTDimension.Shear
open Bridge Bipartite LoopTransfer VertexRelabel Components BridgeDecompose BridgeTransport BridgeEnds BridgeGrowth MultiBridgeImage

theorem pow_back {d e : Nat} (q : Names d e) (A : Mat e e) (n : Nat) :
    (back q A).pow n = back q (A.pow n) := by
  induction n with
  | zero => exact (cancelNames q).symm
  | succ n ih =>
    rw [Mat.pow,ih]
    unfold back
    change (((duplication q).thenM (A.pow n)).thenM
      ((duplication (flipped q)).thenM (duplication (flipped (flipped q))))).thenM
        (A.thenM (duplication (flipped q))) = _
    rw [cancelNames]; rfl

variable {n : Nat} {B : Mat n n} {p : Fin n → Bool}

private theorem uniqueAt {L : List (Fin n)} (h : L.Nodup) {i j : Fin L.length}
    (a : L.get i = L.get j) : i = j := by
  have t := List.pairwise_iff_getElem.mp h
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with u | u | u
  · exact (t _ _ i.isLt j.isLt u a).elim
  · exact u
  · exact (t _ _ j.isLt i.isLt u a.symm).elim

theorem split_names (p : Fin n → Bool) :
    ∃ (d e : Nat) (q : Names (d+e) n), ∀ i, p (q.sigma i) = down d e i := by
  let L := (List.finRange n).filter (fun i => !p i)
  let R := (List.finRange n).filter p
  let f : Fin (L.length+R.length) → Fin n := Fin.addCases L.get R.get
  have side (i) : p (f i) = down L.length R.length i := by
    cases i using Fin.addCases with
    | left i =>
      have a : (!p (L.get i)) = true := (List.mem_filter.mp (L.get_mem i)).2
      simpa [f] using a
    | right i =>
      have a : p (R.get i) = true := (List.mem_filter.mp (R.get_mem i)).2
      simpa [f] using a
  have nd : (List.finRange n).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    simp
    intros
    omega
  have inj (i j) (eq : f i = f j) : i = j := by
    have same := (side i).symm.trans ((congrArg p eq).trans (side j))
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [f] at eq same
    · exact congrArg (Fin.castAdd R.length)
        (uniqueAt (L:=L) (List.Nodup.sublist List.filter_sublist nd) eq)
    · exact congrArg (Fin.natAdd L.length)
        (uniqueAt (L:=R) (List.Nodup.sublist List.filter_sublist nd) eq)
  have sur (i) : ∃ j, f j = i := by
    cases a : p i with
    | false =>
      obtain ⟨j,h⟩ := List.get_of_mem (show i ∈ L by simp [L,a])
      exact ⟨j.castAdd _,by simpa [f] using h⟩
    | true =>
      obtain ⟨j,h⟩ := List.get_of_mem (show i ∈ R by simp [R,a])
      exact ⟨j.natAdd _,by simpa [f] using h⟩
  let g := fun i => Classical.choose (sur i)
  have e (i) : f (g i) = i := Classical.choose_spec (sur i)
  exact ⟨_,_,⟨f,g,fun i => inj _ _ (e _),e⟩,side⟩

theorem split_closed (hp : Closed p B) :
    ∃ (d e : Nat) (q : Names (d+e) n) (Q : Mat d d) (Y : Mat d e) (G : Mat e e),
      back q B = upper Q Y G ∧ (∀ i, p (q.sigma i) = down d e i) := by
  obtain ⟨d,e,q,t⟩ := split_names p
  obtain ⟨Q,Y,G,k⟩ := decompose (d:=d) (e:=e) (f:=d) (g:=e) (back q B) (by
    intro i j
    rw [read_back]
    apply Nat.eq_zero_of_not_pos
    intro a
    have c := hp _ _ ((t _).trans (down_right i)) a
    simp [t] at c)
  exact ⟨_,_,q,Q,Y,G,k,t⟩

/-- Use a vertex minimizing the cardinality of its reflexive predecessor
set. Every predecessor can itself be reached from this vertex. -/
private theorem source_min (B : Mat n n) (pos : 0 < n) :
    ∃ v : Fin n, ∀ i, Reach B i v → Reach B v i := by
  let k := fun i => (prev B i).length
  let l := (List.finRange n).map k
  have ne : l ≠ [] := by
    have mem : k ⟨0,pos⟩ ∈ l := List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩
    exact List.ne_nil_of_mem mem
  obtain ⟨v,_,eq⟩ := List.mem_map.mp (List.min_mem ne)
  refine ⟨v,?_⟩
  intro i r
  let pred := fun t => decide (t = i ∨ Reach B t i)
  have sub : (prev B v).filter pred = prev B i := by
    unfold prev
    rw [List.filter_filter]
    apply List.filter_congr
    intro t _
    by_cases q : t = i ∨ Reach B t i
    · have a : Reach B t v := by
        rcases q with rfl|a
        · exact r
        exact a.trans r
      simp [pred,q,a]
    · simp [pred,q]
  have s : (prev B i).Sublist (prev B v) := by
    rw [←sub]; exact List.filter_sublist
  have b : k v ≤ k i := by
    rw [eq]
    exact List.min_le_of_mem (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  have m : v ∈ prev B i := by rw [s.eq_of_length_le b]; simp [prev]
  have u := of_decide_eq_true (List.mem_filter.mp m).2
  exact u.elim (fun h => by rw [h] at r ⊢; exact r) id

theorem split_source (pos : 0 < n)
    (wait : ∀ i, ∃ t, ∀ k ≥ t, 0 < mult (B.pow k) i i) :
    ∃ (d e : Nat) (q : Names (d+e) n) (Q : Mat d d) (Y : Mat d e) (G : Mat e e),
      back q B = upper Q Y G ∧ Primitive Q := by
  obtain ⟨v,src⟩ := source_min B pos
  let p := fun i => decide (¬ Reach B i v)
  have cl : Closed p B := by
    intro i j h a
    exact decide_eq_true (fun t => of_decide_eq_true h ((show Reach B i j from Route.edge a).trans t))
  obtain ⟨d,e,q,Q,Y,G,eq,s⟩ := split_closed cl
  have reach (i : Fin d) : Reach B (q.sigma (i.castAdd e)) v := by
    have h := s (i.castAdd e)
    simpa [p] using h
  have ne : 0 < d := by
    obtain ⟨k,w⟩ := wait v
    have h : Reach B v v := positive_power_reach (show 0 < k+1 by omega) (w (k+1) (by omega))
    have no := s (q.rho v)
    rw [q.right] at no
    generalize q.rho v = i at no
    cases i using Fin.addCases with
    | left i => exact Nat.zero_lt_of_lt i.isLt
    | right i => simp [p,h] at no
  have dense (i j : Fin d) : ∃ t, ∀ k ≥ t, 0 < mult (Q.pow k) i j := by
    obtain ⟨m,_,a⟩ := ((reach i).trans (src _ (reach j))).pow
    obtain ⟨l,w⟩ := wait (q.sigma (j.castAdd e))
    refine ⟨m+l,?_⟩
    intro k hk
    have t : 0 < mult ((back q B).pow k) (i.castAdd e) (j.castAdd e) := by
      rw [pow_back,read_back]
      have r := Nat.lt_of_lt_of_le (Nat.mul_pos a (w (k-m) (by omega))) (power_via B m (k-m) _ _ _)
      rwa [Nat.add_sub_of_le (by omega)] at r
    rwa [eq,power_upper,tl] at t
  obtain ⟨k,z⟩ := uniform_fin (P:=fun i k => ∀ j, 0 < mult (Q.pow k) i j)
    (fun i => uniform_fin (P:=fun j k => 0 < mult (Q.pow k) i j) (dense i))
  refine ⟨_,_,q,Q,Y,G,eq,ne,k+1,by omega,?_⟩
  intro i j
  rw [←mult_cast]
  have := z (k+1) (by omega) i j; omega

#print axioms split_source
#print axioms split_closed

end SFTDimension.Shear
