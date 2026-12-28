import SFTDimension.PeakSpace
import SFTDimension.SignedBoxSize

/-! Encoding reached marked clocks. The residue generators are retained
for the integral lattice. Only the scaled free columns are needed to
identify an entire tuple in the rational orbit of the source. -/
namespace SFTDimension.ClockTrace.Small
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open FreeCoordinateElimination FreeCoordinateElimination.MatrixRows
open OrderGraph.Normalization (scale plus zero)
open OrderGraph.CornerCoordinateEvaluation (comb read_comb inter_comb rsum)
open OrderGraph.FibreOperations (Arrow)
open IntegralRounding (sum)
variable {n m : Nat}

def first (P : Chart n) := P.vectorBasis.map (scale (P.denominator:Rat))

theorem first_span {P : Chart n} {rs : List (Row n)} (h : P.Good rs) (x : VecQ n)
    (hx : Chart.Solves rs x) : Span (first P) x := by
  have nonzero : (P.denominator:Rat) ≠ 0 := by
    have := Rat.natCast_pos.mpr P.denominator_pos
    grind
  have terms (j : Fin n) : Span (first P) (P.proj (basis j)) := by
    cases e : P.free j with
    | false => rw [h.drop j e]; exact .zero
    | true =>
      have mem : scale (P.denominator:Rat) (P.proj (basis j)) ∈ first P :=
        List.mem_map.mpr ⟨_,List.mem_map.mpr
          ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,e⟩,rfl⟩,rfl⟩
      have eq : scale (P.denominator:Rat)⁻¹
          (scale (P.denominator:Rat) (P.proj (basis j))) = P.proj (basis j) := by
        funext i
        simp only [scale,←mul_assoc,Field.inv_mul_cancel nonzero,one_mul]
      exact eq ▸ Span.times _ (Span.gen _ mem)
  have span_sum {m} (v : Fin m → VecQ n)
      (each : ∀ j, Span (first P) (v j)) :
      Span (first P) (fun i=>sum m (fun j=>v j i)) := by
    induction m with
    | zero => exact .zero
    | succ m ih => exact .add (ih _ (fun j=>each j.castSucc)) (each (Fin.last m))
  rw [←h.fix x hx,P.column_expansion h]
  exact span_sum (fun j=>scale (x j) (P.proj (basis j))) (fun j=>.times _ (terms j))

variable (T : End n)
def size := (first (centralChart T.entry)).length

theorem size_le : size T ≤ n*n := by
  unfold size first Chart.vectorBasis
  rw [List.length_map,List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem size_count : size T ≤ count T := by
  simp [size,first,count,shadowGenerators,Chart.latticeGenerators]

def idx (i : Fin (size T)) : Fin (count T) := ⟨i.val,Nat.lt_of_lt_of_le i.isLt (size_count T)⟩

theorem read_idx (i : Fin (size T)) : coords T (ClockTrace.marks T (idx T i)) =
    shadow T.entry ((first (centralChart T.entry)).get i) := by
  rw [ClockTrace.marks,(generator T (List.get_mem _ _)).2]
  simp only [shadowGenerators,Chart.latticeGenerators,List.get_eq_getElem,List.getElem_map,idx]
  unfold first
  rw [List.getElem_append_left (by exact i.isLt)]

def Early (l : Terms T) := ∀ a ∈ l, a.2.val < size T

theorem span_terms {x : Flat n} (hx : Span (first (centralChart T.entry)) x) :
    ∃ l, Early T l ∧ result T l = shadow T.entry x := by
  induction hx with
  | zero => exact ⟨[],by simp [Early],by rw [result_nil,(shadow_linear _).zero]⟩
  | gen g hg =>
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
    refine ⟨[(1,idx T i)],?_,?_⟩
    · intro a ha
      rw [List.mem_singleton] at ha
      subst a
      exact i.isLt
    · rw [result_cons,result_nil,read_idx]
      funext j
      simp only [plus,scale,zero,one_mul,add_zero]
  | add _ _ h k =>
    obtain ⟨l,u,g⟩ := h
    obtain ⟨m,v,j⟩ := k
    exact ⟨l++m,fun a ha => (List.mem_append.mp ha).elim (u a) (v a),
      by rw [result_append,g,j,(shadow_linear _).add]⟩
  | times a _ h =>
    obtain ⟨l,u,g⟩ := h
    refine ⟨l.map (fun p=>(a*p.1,p.2)),?_,by rw [result_scale,g,(shadow_linear _).mul]⟩
    intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact u p hp

theorem span_all (z : RingQ T) :
    ∃ l, Early T l ∧ z=rsum (scalars T) (ClockTrace.marks T) l := by
  obtain ⟨a,rfl⟩ := (quotient_image T).onto z
  have g : Chart.Solves (commRows T.entry) (pack a.val) :=
    (centralizes_iff _ _).mpr ((central_iff _ _).mpr a.property)
  obtain ⟨l,u,v⟩ := span_terms T (first_span (Chart.solve_good _) _ g)
  exact ⟨l,u,coords_inj T ((coords_proj T a).trans v.symm)⟩

variable {T} {a : RingQ T} {p q s : Node m (count T)}
local notation "E" => End.encoding m

def key (T : End n) (p : Node m (count T)) : Node m (size T) :=
  (p.1,fun i => p.2 (idx T i))

theorem comb_key (eq : key T q = key T s) {l : Terms T} (u : Early T l) :
    comb q l = comb s l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b,i⟩ := x
    have e : q.2 i = s.2 i := congrFun (congrArg Prod.snd eq) ⟨i.val,u (b,i) (by simp)⟩
    have g : (E).mark q i = (E).mark s i := congrArg (E).of e
    rw [comb,comb,g,ih (fun x hx=>u x (List.mem_cons_of_mem _ hx))]

theorem reconstruct (L : Frame T a p) (v : Arrow E p q) (i : Fin (count T))
    {l : Terms T} (z : ClockTrace.marks T i=rsum (scalars T) (ClockTrace.marks T) l) :
    (E).mark q i=comb q l := by
  have h : (E).mark p i=comb p l := by rw [←L.markMap,z,read_comb L]
  have e := v.mark i
  rw [h,inter_comb _ v.mark] at e
  have t := congrArg (fun x => x*v.unit.back) e
  simpa only [mul_assoc,v.unit.r,mul_one] using t.symm

theorem key_injective (L : Frame T a p) (v : Arrow E p q) (w : Arrow E p s)
    (eq : key T q = key T s) : q = s := by
  refine Prod.ext ?_ ?_
  · have h := congrArg Prod.fst eq
    exact h
  funext i
  obtain ⟨l,u,z⟩ := span_all T (ClockTrace.marks T i)
  apply End.integralMap_inj
  exact (reconstruct L v i z).trans ((comb_key eq u).trans (reconstruct L w i z).symm)

theorem reached (L : Frame T a p) {b : Nat} (h : (sys p b).Reach q) :
    Nonempty (Arrow E p q) := by
  obtain ⟨w,sub,rfl⟩ := h
  clear sub
  induction w with
  | nil => exact ⟨Arrow.id p⟩
  | cons x w ih =>
    obtain ⟨v⟩ := ih
    exact ⟨OrderGraph.FibreOperations.Source.extend L.unit rfl L.commute
      (move _ x) (marked _ x) v⟩

private theorem vlength {α : Type} (l : List α) (k : Nat) :
    (LocalDecision.vectors l k).length = l.length^k := by
  induction k with
  | zero => simp [LocalDecision.vectors]
  | succ k ih =>
    simp only [LocalDecision.vectors,List.length_flatMap,List.length_map,ih,List.map_const',
      List.sum_replicate_nat,Nat.pow_succ,Nat.mul_comm]

theorem state_count (m r b : Nat) :
    (states m r b).length = (2*b+1)^(m*m) * ((2*b+1)^(m*m))^r := by
  simp only [states,List.length_flatMap,List.length_map,vlength,List.map_const',
    List.sum_replicate_nat,SignedBox.box_length,Nat.mul_comm]

open LocalDecision
private theorem component {r : Nat} {α : Type} {l : List α} {v : Fin r → α}
    (h : v ∈ vectors l r) (i : Fin r) : v i ∈ l := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    rw [vectors,List.mem_flatMap] at h
    obtain ⟨a,ha,hv⟩ := h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => exact ih hw i
private theorem listOf {r : Nat} {α : Type} {l : List α} (g : Fin r → α) (h : ∀ i, g i ∈ l) :
    g ∈ vectors l r := by
  induction r with
  | zero =>
    rw [vectors,List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ r ih =>
    rw [vectors,List.mem_flatMap]
    refine ⟨g 0,h _,List.mem_map.mpr ⟨fun i => g i.succ,ih _ (fun i => h _),?_⟩⟩
    funext i; cases i using Fin.cases <;> simp


/-- Count a cover of the actual full graph, including the possibly unbounded starting tuple. -/
theorem reachable_bound (L : Frame T a p) (b : Nat) :
    ∃ l, (sys p b).Bounds l ∧
      l.length ≤ 1 + (2*b+1)^(m*m) * ((2*b+1)^(m*m))^(n*n) := by
  classical
  have inv (k : Node m (size T)) :
      ∃ s, ∀ q, (sys p b).Reach q → key T q = k → q = s := by
    by_cases h : ∃ q, (sys p b).Reach q ∧ key T q = k
    · obtain ⟨s,w,e⟩ := h
      exact ⟨s,fun q v g => key_injective L (Classical.choice (reached L v)) (Classical.choice (reached L w)) (g.trans e.symm)⟩
    · exact ⟨p,fun q v g => False.elim (h ⟨q,v,g⟩)⟩
  refine ⟨(key T p :: states m (size T) b).map (fun k => Classical.choose (inv k)),?_,?_⟩
  · intro q hq
    refine List.mem_map.mpr ⟨key T q,?_,(Classical.choose_spec (inv _) _ hq rfl).symm⟩
    rcases List.mem_cons.mp (closed p b q hq) with rfl|u
    · exact List.mem_cons_self ..
    · obtain ⟨z,h,t⟩ := List.mem_flatMap.mp u
      obtain ⟨f,w,rfl⟩ := List.mem_map.mp t
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨z,h,List.mem_map.mpr ⟨fun i=> f (idx T i),?_,rfl⟩⟩
      exact listOf _ (fun i => component w (idx T i))
  · rw [List.length_map,List.length_cons,state_count,Nat.add_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (size_le T))) _

/-- No prescribed arrow value here. The bound is for reaching the tuple. -/
theorem short_reach (L : Frame T a p) {b : Nat} (h : (sys p b).Reach q) :
    ∃ w, w ⊆ (sys p b).letters ∧ (sys p b).eval w = q ∧
      w.length ≤ (2*b+1)^(m*m) * ((2*b+1)^(m*m))^(n*n) := by
  obtain ⟨l,u,g⟩ := reachable_bound L b
  rw [Nat.add_comm] at g
  exact (FiniteImage.System.mem_scan (sys p b)).mp
    (((sys p b).exact_image u g q).mpr h)

#print axioms short_reach
#print axioms key_injective
#print axioms reachable_bound
end SFTDimension.ClockTrace.Small

