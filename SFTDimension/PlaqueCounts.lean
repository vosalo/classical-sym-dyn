import SFTDimension.PlaqueTransport

/-! Right/left extendibility, finite disjoint plaque unions and their
stationary dimension classes. All operations refer to actual named edges. -/
namespace SFTDimension.PlaqueCounts
open Bipartite PlaqueTransport Dim PeriodicAction
noncomputable section
open Classical
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e}

def Future (A : Mat d d) (i : Fin d) : Prop :=
  ¬ ∃ n, A.pow n (unitVec i) = fun _ => 0

def Pastable (A : Mat d d) (i : Fin d) : Prop :=
  ¬ ∃ n, ∀ j, mult (A.pow n) j i = 0

theorem killed_future {i : Fin d} (h : ¬ Future A i) (k : Nat) :
    stage A k (unitVec i) = 0 := by
  obtain ⟨n,hn⟩ := Classical.not_not.mp h
  rw [←stage_move k n (unitVec i), hn,stage_zero]

theorem row_zero_iff (i : Fin d) (n : Nat) :
    A.pow n (unitVec i) = (fun _ => 0) ↔ ∀ j, mult (A.pow n) i j = 0 := by
  constructor
  · intro h j; simp [mult,h]
  · intro h; funext j
    have g := mult_cast (A.pow n) i j
    rw [h j] at g
    exact g.symm

theorem row_zero_later {i : Fin d} {n m : Nat} (h : A.pow n (unitVec i) = fun _ => 0)
    (hle : n ≤ m) : A.pow m (unitVec i) = fun _ => 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Mat.pow_add,h,Mat.zero]

theorem col_zero_later {i : Fin d} {n m : Nat} (h : ∀ j, mult (A.pow n) j i = 0)
    (hle : n ≤ m) : ∀ j, mult (A.pow m) j i = 0 := by
  intro j
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hle
  have he : A.pow (n+r) = (A.pow r).thenM (A.pow n) := by
    apply Mat.ext; funext x; rw [Nat.add_comm,Mat.pow_add]; rfl
  rw [he,mul_sum]
  simp only [h,Nat.mul_zero]
  induction List.finRange d with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem future_step {i : Fin d} (h : Future A i) :
    ∃ a : Arrow A, a.src = i ∧ Future A a.dst := by
  apply Classical.byContradiction
  intro no
  have bounds : ∀ j : Fin d, ∃ n, ∀ m ≥ n,
      mult A i j = 0 ∨ A.pow m (unitVec j) = fun _ => 0 := by
    intro j
    by_cases hz : mult A i j = 0
    · exact ⟨0,fun _ _ => Or.inl hz⟩
    have nf : ¬ Future A j := by
      intro f
      exact no ⟨⟨i,j,⟨0,by omega⟩⟩,rfl,f⟩
    obtain ⟨n,hn⟩ := Classical.not_not.mp nf
    exact ⟨n,fun m hm => Or.inr (row_zero_later hn hm)⟩
  obtain ⟨n,hn⟩ := uniform_fin bounds
  apply h
  refine ⟨n+1,(row_zero_iff i (n+1)).mpr ?_⟩
  intro j
  have he : A.pow (n+1) = A.thenM (A.pow n) := by
    apply Mat.ext; funext x; exact (A.pow_turn n x).symm
  rw [he,mul_sum]
  have z (a : Fin d) : mult A i a * mult (A.pow n) a j = 0 := by
    rcases hn n (Nat.le_refl _) a with p|q
    · simp [p]
    · simp [(row_zero_iff a n).mp q j]
  simp only [z]
  induction List.finRange d with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem past_step {i : Fin d} (h : Pastable A i) :
    ∃ a : Arrow A, a.dst = i ∧ Pastable A a.src := by
  apply Classical.byContradiction
  intro no
  have bounds : ∀ j : Fin d, ∃ n, ∀ m ≥ n,
      mult A j i = 0 ∨ ∀ t, mult (A.pow m) t j = 0 := by
    intro j
    by_cases hz : mult A j i = 0
    · exact ⟨0,fun _ _ => Or.inl hz⟩
    have nf : ¬ Pastable A j := by
      intro f
      exact no ⟨⟨j,i,⟨0,by omega⟩⟩,rfl,f⟩
    obtain ⟨n,hn⟩ := Classical.not_not.mp nf
    exact ⟨n,fun m hm => Or.inr (col_zero_later hn hm)⟩
  obtain ⟨n,hn⟩ := uniform_fin bounds
  apply h
  refine ⟨n+1, ?_⟩
  intro j
  rw [Mat.pow,mul_sum]
  have z (a : Fin d) : mult (A.pow n) j a * mult A a i = 0 := by
    rcases hn n (Nat.le_refl _) a with p|q
    · simp [p]
    · simp [q j]
  simp only [z]
  induction List.finRange d with
  | nil => rfl
  | cons a l ih => simp [ih]

def rightNext (i : {i : Fin d // Future A i}) :
    {a : Arrow A // a.src = i.val ∧ Future A a.dst} :=
  ⟨Classical.choose (future_step i.property),Classical.choose_spec (future_step i.property)⟩

def rightEdge : (i : {i : Fin d // Future A i}) → Nat → Arrow A
  | i,0 => (rightNext i).val
  | i,n+1 => rightEdge ⟨(rightNext i).val.dst,(rightNext i).property.2⟩ n

theorem right_start (i : {i : Fin d // Future A i}) : (rightEdge i 0).src=i.val :=
  (rightNext i).property.1

theorem right_adj (i : {i : Fin d // Future A i}) (n : Nat) :
    (rightEdge i n).dst = (rightEdge i (n+1)).src := by
  induction n generalizing i with
  | zero => exact (right_start ⟨(rightNext i).val.dst,(rightNext i).property.2⟩).symm
  | succ n ih => exact ih _

def leftNext (i : {i : Fin d // Pastable A i}) :
    {a : Arrow A // a.dst = i.val ∧ Pastable A a.src} :=
  ⟨Classical.choose (past_step i.property),Classical.choose_spec (past_step i.property)⟩

def leftEdge : (i : {i : Fin d // Pastable A i}) → Nat → Arrow A
  | i,0 => (leftNext i).val
  | i,n+1 => leftEdge ⟨(leftNext i).val.src,(leftNext i).property.2⟩ n

theorem left_stop (i : {i : Fin d // Pastable A i}) : (leftEdge i 0).dst=i.val :=
  (leftNext i).property.1

theorem left_adj (i : {i : Fin d // Pastable A i}) (n : Nat) :
    (leftEdge i (n+1)).dst = (leftEdge i n).src := by
  induction n generalizing i with
  | zero => exact left_stop ⟨(leftNext i).val.src,(leftNext i).property.2⟩
  | succ n ih => exact ih _

-- The future-ray theorem does not require the matrix to be essential.
def bothPoint {i : Fin d} (l : Pastable A i) (r : Future A i) : Point A where
  word
    | .ofNat n => rightEdge ⟨i,r⟩ n
    | .negSucc n => leftEdge ⟨i,l⟩ n
  next t := by
    cases t with
    | ofNat n => exact right_adj _ _
    | negSucc n =>
      cases n with
      | zero =>
        rw [show Int.negSucc 0 + 1 = Int.ofNat 0 by decide]
        exact (left_stop ⟨i,l⟩).trans (right_start ⟨i,r⟩).symm
      | succ n =>
        simp only [show Int.negSucc (n+1)+1 = Int.negSucc n by omega]
        exact left_adj _ _

theorem both_src {i : Fin d} (l : Pastable A i) (r : Future A i) :
    ((bothPoint l r).word 0).src = i := right_start _

/-- Actual right rays have positive nonzero path rows in every power. -/
theorem ray_nonzero (f : Nat → Arrow A) (adj : ∀ n, (f n).dst = (f (n+1)).src)
    (n : Nat) : 0 < mult (A.pow n) (f 0).src (f n).src := by
  induction n with
  | zero => simp [mult,unitVec]
  | succ n ih =>
    rw [Mat.pow,mul_sum]
    apply Nat.sum_pos_iff_exists_pos.mpr
    refine ⟨_,List.mem_map.mpr ⟨(f n).src,List.mem_finRange _,rfl⟩,Nat.mul_pos ih ?_⟩
    rw [←adj n]
    exact Nat.zero_lt_of_lt (f n).copy.isLt

theorem point_future (x : Point A) (k : Int) : Future A (x.word k).src := by
  rintro ⟨n,hn⟩
  have h := ray_nonzero (fun n => x.word (k+n)) (by intro n; dsimp; rw [←Int.add_assoc]; exact x.next _) n
  simp only [Int.natCast_zero,Int.add_zero] at h
  have z := (row_zero_iff _ _).mp hn (x.word (k+n)).src
  omega

theorem point_target_future (x : Point A) (k : Int) : Future A (x.word k).dst := by
  rw [x.next k]; exact point_future x _

/-- The stable group is generated by actual past plaques, without an
essentiality assumption. A common stage kills columns with no infinite past. -/
theorem generated_by_points {u v : Dim A → Dim B} (hu : Morphism u) (hv : Morphism v)
    (h : ∀ (k : Nat) (x : Point A), u (stage A k (unitVec (x.word k).src)) =
      v (stage A k (unitVec (x.word k).src))) : u = v := by
  have step (i : Fin d) : ∃ n, ∀ m ≥ n, Pastable A i ∨ ∀ j, mult (A.pow m) j i = 0 := by
    by_cases p : Pastable A i
    · exact ⟨0,fun _ _ => Or.inl p⟩
    obtain ⟨n,hn⟩ := Classical.not_not.mp p
    exact ⟨n,fun m hm => Or.inr (col_zero_later hn hm)⟩
  obtain ⟨n,hn⟩ := uniform_fin step
  have basis (k : Nat) (i : Fin d) (hp : Pastable A i) :
      u (stage A k (unitVec i)) = v (stage A k (unitVec i)) := by
    by_cases hr : Future A i
    · let x := (bothPoint hp hr).shift (-(k:Int))
      have eq : (x.word k).src = i := by
        change ((bothPoint hp hr).word (-(k:Int)+k)).src=i
        rw [show -(k:Int)+k=0 by omega]
        exact both_src _ _
      simpa only [eq] using h k x
    · rw [killed_future hr, hu.zero,hv.zero]
  have supported (k : Nat) (w : Vec d) (hw : ∀ i, ¬ Pastable A i → w i = 0) :
      u (stage A k w) = v (stage A k w) := by
    classical
    let T : Vec d → Vec d := fun v i => if Pastable A i then v i else 0
    have H (w : Vec d) : u (stage A k (T w)) = v (stage A k (T w)) := by
      apply vec_ind (P := fun w => u (stage A k (T w)) = v (stage A k (T w)))
      · rw [show T (fun _ => 0) = (fun _ => 0) by funext i; simp [T],stage_zero,hu.zero,hv.zero]
      · intro i
        by_cases p : Pastable A i
        · have e : T (unitVec i) = unitVec i := by
            funext j
            by_cases eq : i = j
            · subst j; simp [T,p]
            · simp [T,unitVec,eq]
          rw [e]; exact basis _ i p
        · have e : T (unitVec i) = (fun _ => 0) := by
            funext j
            by_cases eq : i = j
            · subst j; simp [T,p]
            · simp [T,unitVec,eq]
          rw [e,stage_zero,hu.zero,hv.zero]
      · intro a b ha hb
        rw [show T (fun i => a i + b i) = (fun i => T a i + T b i) by funext i; by_cases q : Pastable A i <;> simp [T,q], stage_add,hu.add,hv.add,ha,hb]
      · intro a ha
        rw [show T (fun i => -a i) = (fun i => -T a i) by funext i; by_cases q : Pastable A i <;> simp [T,q],stage_neg,hu.neg,hv.neg,ha]
    have e : T w = w := by
      funext i; by_cases q : Pastable A i
      · simp [T,q]
      · simp [T,q,hw i q]
    simpa only [e] using H w
  funext z
  obtain ⟨k,w,rfl⟩ := stage_surj z
  rw [←stage_move k n w]
  apply supported
  intro i no
  have hzero := (hn n (Nat.le_refl _) i).resolve_left no
  apply vec_ind (P := fun w => A.pow n w i=0)
  · simp
  · intro j; simpa [hzero] using (mult_cast (A.pow n) j i).symm
  · intro a b ha hb; rw [Mat.add,ha,hb,Int.add_zero]
  · intro a ha; rw [Mat.neg,ha,Int.neg_zero]

/-- The quotient of nonempty left-infinite past cylinders at cut k. -/
def plaqueSetoid (A : Mat d d) (k : Nat) : Setoid (Point A) where
  r x y := Past x k y
  iseqv := ⟨fun x => Past.refl x k,fun h => h.symm,fun h g => h.trans g⟩

def Plaque (A : Mat d d) (k : Nat) := Quotient (plaqueSetoid A k)
def cut (x : Point A) (k : Nat) : Plaque A k := Quotient.mk _ x

theorem cut_eq {k : Nat} {x y : Point A} : cut x k = cut y k ↔ Past x k y :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := plaqueSetoid A k) h⟩

def sample {k : Nat} (p : Plaque A k) : Point A := Classical.choose (Quotient.exists_rep p)

theorem sample_spec {k : Nat} (p : Plaque A k) : cut (sample p) k = p :=
  Classical.choose_spec (Quotient.exists_rep p)

theorem past_src {x y : Point A} {k : Int} (h : Past x k y) : (x.word k).src=(y.word k).src := by
  rw [←show k-1+1=k by omega,←x.next,←y.next,h _ (by omega)]

def vertex {k : Nat} (p : Plaque A k) : Fin d := (sample p |>.word k).src

theorem vertex_cut (x : Point A) (k : Nat) : vertex (cut x k) = (x.word k).src :=
  past_src (cut_eq.mp (sample_spec (cut x k)))

def parent {k : Nat} (p : Plaque A (k+1)) : Plaque A k := cut (sample p) k

theorem parent_cut (x : Point A) (k : Nat) : parent (cut x (k+1)) = cut x k :=
  cut_eq.mpr ((cut_eq.mp (sample_spec (cut x (k+1)))).mono (by omega))

def cutArrow {k : Nat} (p : Plaque A (k+1)) : Arrow A := (sample p).word k

theorem cutArrow_cut (x : Point A) (k : Nat) : cutArrow (cut x (k+1))=x.word k :=
  ((cut_eq.mp (sample_spec (cut x (k+1)))) k (by omega)).symm

/-- A new point with a fixed past and one new arrow followed by any
chosen infinite right ray. -/
def appendArrow (x : Point A) (k : Int) (a : Arrow A)
    (src : a.src=(x.word k).src) (f : Future A a.dst) : Point A where
  word i := if i < k then x.word i else if i=k then a else rightEdge ⟨a.dst,f⟩ (i-k-1).toNat
  next i := by
    by_cases lo : i < k
    · rw [if_pos lo]
      by_cases boundary : i+1 = k
      · rw [if_neg (by omega),if_pos boundary,src,←boundary]
        exact x.next _
      · rw [if_pos (by omega)]; exact x.next _
    · simp only [if_neg lo,if_neg (show ¬ i+1 < k by omega),if_neg (show i+1 ≠ k by omega)]
      by_cases boundary : i=k
      · rw [if_pos boundary,show (i+1-k-1).toNat=0 by omega]
        exact (right_start ⟨a.dst,f⟩).symm
      · rw [if_neg boundary,show (i+1-k-1).toNat = (i-k-1).toNat+1 by omega]
        exact right_adj _ _

theorem append_past (x : Point A) (k : Int) (a : Arrow A)
    (src : a.src=(x.word k).src) (f : Future A a.dst) : Past x k (appendArrow x k a src f) := by
  intro t h; simp [appendArrow,h]

theorem append_at (x : Point A) (k : Int) (a : Arrow A)
    (src : a.src=(x.word k).src) (f : Future A a.dst) : (appendArrow x k a src f).word k=a := by
  simp [appendArrow]

theorem extend_past_unique {x y : Point A} {k : Int} (h : Past x k y)
    (e : x.word k = y.word k) : Past x (k+1) y := by
  intro t ht; by_cases eq : t = k
  · subst t; exact e.symm
  · exact h t (by omega)

/-- All named outgoing arrows from a prescribed vertex. -/
def outgoing (R : Mat d e) (i : Fin d) : List (Arrow R) :=
  (List.finRange e).flatMap (fun j => (List.finRange (mult R i j)).map (fun c => ⟨i,j,c⟩))

theorem outgoing_mem {i : Fin d} {a : Arrow R} : a ∈ outgoing R i ↔ a.src = i := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hj
    rfl
  · rcases a with ⟨u,j,c⟩
    intro h; change u=i at h; subst u
    exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩⟩

theorem outgoing_nodup (R : Mat d e) (i : Fin d) : (outgoing R i).Nodup := by
  have nd (n : Nat) : (List.finRange n).Nodup := by
    unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ (nd _)
    intro c c' h eq
    exact h (Fin.ext (congrArg (fun a : Arrow R => a.copy.val) eq))
  · refine List.Pairwise.imp ?_ (nd _)
    intro j j' h a ha b hb eq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨c',_,rfl⟩ := List.mem_map.mp hb
    exact h (congrArg Arrow.dst eq)

/-- Multiset of cut vertices, represented by an integer count vector. -/
def counts {r : Nat} (l : List (Fin r)) : Vec r := fun j => (l.map (fun v => unitVec v j)).sum

theorem count_cons {r : Nat} (i : Fin r) (l : List (Fin r)) : counts (i::l) =
    fun j => unitVec i j + counts l j := by rfl

theorem count_append {r : Nat} (l m : List (Fin r)) : counts (l++m) =
    fun j => counts l j + counts m j := by
  induction l with
  | nil => funext j; simp [counts]
  | cons i l ih =>
    rw [List.cons_append,count_cons,count_cons,ih]
    funext j; dsimp; omega

theorem count_congr {r : Nat} {l m : List (Fin r)} (p : l.Perm m) : counts l=counts m := by
  funext j
  induction p with
  | nil => rfl
  | cons a p ih => simp only [count_cons]; rw [ih]
  | swap a b l => simp only [count_cons]; omega
  | trans p q hp hq => exact hp.trans hq

theorem count_map_mat (R : Mat d e) (l : List (Fin d)) : R (counts l) =
    (fun j => (l.map (fun v => R (unitVec v) j)).sum) := by
  induction l with
  | nil => exact R.zero
  | cons i l ih =>
    rw [count_cons]; funext j
    rw [Mat.add,ih]
    rfl

theorem outgoing_counts (R : Mat d e) (i : Fin d) : counts ((outgoing R i).map Arrow.dst) = R (unitVec i) := by
  funext j
  have inside (v : Fin e) : counts ((List.finRange (mult R i v)).map (fun c => (⟨i,v,c⟩ : Arrow R).dst)) j =
      if v = j then (mult R i v : Int) else 0 := by
    have H (l : List (Fin (mult R i v))) :
        counts (l.map (fun c => (⟨i,v,c⟩ : Arrow R).dst)) j =
          if v = j then (l.length : Int) else 0 := by
      induction l with
      | nil => simp [counts]
      | cons c l ih =>
        simp only [List.map_cons,count_cons,ih,unitVec,List.length_cons]
        split <;> simp <;> omega
    simpa using H (List.finRange (mult R i v))
  have all (l : List (Fin e)) (nd : l.Nodup) :
      counts ((l.flatMap (fun v => (List.finRange (mult R i v)).map (fun c => (⟨i,v,c⟩ : Arrow R)))).map Arrow.dst) j =
        if j ∈ l then (mult R i j : Int) else 0 := by
    induction l with
    | nil => simp [counts]
    | cons v l ih =>
      rw [List.flatMap_cons,List.map_append,count_append,List.map_map]
      change counts ((List.finRange (mult R i v)).map (fun c => (⟨i,v,c⟩ : Arrow R).dst)) j + _ = _
      rw [inside,ih (List.nodup_cons.mp nd).2]
      by_cases eq : v=j
      · subst v; simp [(List.nodup_cons.mp nd).1]
      · simp [eq,Ne.symm eq]
  rw [outgoing,all _ (by unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega)]
  simpa using mult_cast R i j

def liveOut (R : Mat d e) (B : Mat e e) (i : Fin d) : List (Arrow R) :=
  (outgoing R i).filter (fun a => decide (Future B a.dst))

theorem liveOut_mem {i : Fin d} {a : Arrow R} : a ∈ liveOut R B i ↔
    a.src=i ∧ Future B a.dst := by
  simp [liveOut,outgoing_mem]

theorem liveOut_nodup (R : Mat d e) (B : Mat e e) (i : Fin d) : (liveOut R B i).Nodup :=
  (outgoing_nodup R i).filter _

theorem stage_filter_live (k : Nat) (l : List (Arrow R)) :
    stage B k (counts ((l.filter (fun a => decide (Future B a.dst))).map Arrow.dst)) =
      stage B k (counts (l.map Arrow.dst)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : Future B a.dst
    · simp [h,count_cons,stage_add,ih]
    · simp only [List.filter_cons,decide_eq_false h,Bool.false_eq_true,if_false,List.map_cons,count_cons,stage_add]
      rw [ih,killed_future h]
      -- `Dim` has a bespoke additive structure; zero law from same stages.
      rw [←stage_zero (A:=B) k,←stage_add]
      simp only [Int.zero_add]

theorem liveOut_weight (R : Mat d e) (B : Mat e e) (k : Nat) (i : Fin d) :
    stage B k (counts ((liveOut R B i).map Arrow.dst)) = stage B k (R (unitVec i)) := by
  rw [liveOut,stage_filter_live,outgoing_counts]

theorem attach_nd {α : Type} {l : List α} (nd : l.Nodup) : l.attach.Nodup := by
  have h : (l.attach.map Subtype.val).Nodup := by simpa using nd
  apply List.Pairwise.imp (R:=fun a b : {a : α // a ∈ l} => a.val ≠ b.val) ?_ (List.pairwise_map.mp h)
  intro a b h eq; exact h (congrArg Subtype.val eq)

def child {k : Nat} (p : Plaque A k) (a : {a // a ∈ liveOut A A (vertex p)}) : Plaque A (k+1) :=
  cut (appendArrow (sample p) k a.val (liveOut_mem.mp a.property).1 (liveOut_mem.mp a.property).2) (k+1)

theorem child_parent {k : Nat} (p : Plaque A k) (a : {a // a ∈ liveOut A A (vertex p)}) :
    parent (child p a)=p := by
  rw [child,parent_cut]
  exact (cut_eq.mpr (append_past _ _ _ _ _).symm).trans (sample_spec p)

theorem child_arrow {k : Nat} (p : Plaque A k) (a : {a // a ∈ liveOut A A (vertex p)}) :
    cutArrow (child p a)=a.val := by rw [child,cutArrow_cut,append_at]

theorem child_vertex {k : Nat} (p : Plaque A k) (a : {a // a ∈ liveOut A A (vertex p)}) :
    vertex (child p a)=a.val.dst := by
  rw [child,vertex_cut]
  change ((appendArrow .. : Point A).word (↑k+1)).src = _
  rw [←(appendArrow (sample p) k a.val (liveOut_mem.mp a.property).1 (liveOut_mem.mp a.property).2).next k,append_at]

def children {k : Nat} (p : Plaque A k) : List (Plaque A (k+1)) :=
  (liveOut A A (vertex p)).attach.map (child p)

theorem children_nd {k : Nat} (p : Plaque A k) : (children p).Nodup := by
  unfold children
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ (attach_nd (liveOut_nodup A A (vertex p)))
  intro a b neq h
  apply neq
  apply Subtype.ext
  have eq := congrArg cutArrow h
  exact (child_arrow p a).symm.trans (eq.trans (child_arrow p b))

theorem children_mem {k : Nat} (p : Plaque A k) (q : Plaque A (k+1)) : q ∈ children p ↔ parent q=p := by
  constructor
  · intro hm
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
    exact child_parent _ _
  · intro h
    let a : {a // a ∈ liveOut A A (vertex p)} := ⟨cutArrow q,liveOut_mem.mpr ⟨by
      rw [←h,parent,vertex_cut]; rfl,point_target_future _ _⟩⟩
    refine List.mem_map.mpr ⟨a,List.mem_attach _ _,?_⟩
    rw [← sample_spec q]
    change child p a = cut (sample q) (k+1)
    unfold child
    apply cut_eq.mpr
    have g : Past (sample p) k (sample q) := cut_eq.mp ((sample_spec p).trans h.symm)
    change Past (appendArrow (sample p) k a.val (liveOut_mem.mp a.property).1 (liveOut_mem.mp a.property).2) (↑k+1) (sample q)
    apply extend_past_unique
    · exact (append_past _ _ _ _ _).symm.trans g
    · rw [append_at]; rfl

def weight {k : Nat} (l : List (Plaque A k)) : Dim A := stage A k (counts (l.map vertex))

theorem weight_cons {k : Nat} (p : Plaque A k) (l : List (Plaque A k)) :
    weight (p::l) = stage A k (unitVec (vertex p)) + weight l := by
  unfold weight; rw [List.map_cons,count_cons,stage_add]

theorem weight_append {k : Nat} (l m : List (Plaque A k)) : weight (l++m) = weight l + weight m := by
  unfold weight; rw [List.map_append,count_append,stage_add]

theorem weight_nil (k : Nat) : weight (A:=A) (k:=k) []=0 := stage_zero k

theorem weight_single {k : Nat} (p : Plaque A k) : weight [p] = stage A k (unitVec (vertex p)) := by
  unfold weight; congr 1; funext j; simp [counts]

theorem children_weight {k : Nat} (p : Plaque A k) : weight (children p)=weight [p] := by
  have e : (children p).map vertex = (liveOut A A (vertex p)).map Arrow.dst := by
    unfold children
    rw [List.map_map]
    have he : vertex ∘ child p = Arrow.dst ∘ Subtype.val := funext (child_vertex p)
    rw [he,←List.map_map,List.attach_map_subtype_val]
  rw [weight,e,liveOut_weight,weight_single]
  exact stage_move k 1 _

/-- A finite disjoint union of nonempty plaques at one integer cut. -/
def Union {k : Nat} (l : List (Plaque A k)) (x : Point A) : Prop := cut x k ∈ l

def refine {k : Nat} (l : List (Plaque A k)) : List (Plaque A (k+1)) := l.flatMap children

theorem refine_nd {k : Nat} {l : List (Plaque A k)} (nd : l.Nodup) : (refine l).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro p _; exact children_nd p
  · refine List.Pairwise.imp ?_ nd
    intro p q ne x hx y hy eq
    subst y
    exact ne (((children_mem p x).mp hx).symm.trans ((children_mem q x).mp hy))

theorem refine_cover {k : Nat} (l : List (Plaque A k)) (x : Point A) :
    Union (refine l) x ↔ Union l x := by
  unfold Union refine
  simp only [List.mem_flatMap,children_mem,parent_cut]
  exact ⟨fun ⟨p,h,e⟩ => e.symm ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem refine_weight {k : Nat} (l : List (Plaque A k)) : weight (refine l)=weight l := by
  induction l with
  | nil => rw [refine,List.flatMap_nil,weight_nil,weight_nil]
  | cons p l ih =>
    change weight (children p ++ refine l) = weight (p::l)
    rw [weight_append,children_weight,ih,weight_single,weight_cons]

/-- Refinement of a plaque union to any later cut. -/
def refineTo {k : Nat} (l : List (Plaque A k)) (n : Nat) : List (Plaque A (k+n)) :=
  match n with
  | 0 => l
  | n+1 => refine (refineTo l n)

theorem refineTo_nd {k : Nat} {l : List (Plaque A k)} (nd : l.Nodup) (n : Nat) : (refineTo l n).Nodup := by
  induction n with
  | zero => exact nd
  | succ n ih => exact refine_nd ih

theorem refineTo_cover {k : Nat} (l : List (Plaque A k)) (n : Nat) (x : Point A) :
    Union (refineTo l n) x ↔ Union l x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (refine_cover ..).trans ih

theorem refineTo_weight {k : Nat} (l : List (Plaque A k)) (n : Nat) : weight (refineTo l n)=weight l := by
  induction n with
  | zero => rfl
  | succ n ih => exact (refine_weight _).trans ih

theorem same_cut_weight {k : Nat} {l m : List (Plaque A k)} (a : l.Nodup) (b : m.Nodup)
    (eq : ∀ x, Union l x ↔ Union m x) : weight l = weight m := by
  classical
  have p : l.Perm m := List.perm_iff_count.mpr (fun z => by
    rw [a.count,b.count]
    have e : z ∈ l ↔ z ∈ m := by
      simpa only [Union,sample_spec] using eq (sample z)
    simp [e])
  unfold weight; rw [count_congr (p.map _) ]

/-- Counting any two finite disjoint plaque unions for the same set of points
produces exactly the same stationary dimension class. -/
theorem union_weight_unique {k t : Nat} {l : List (Plaque A k)} {m : List (Plaque A t)}
    (a : l.Nodup) (b : m.Nodup) (eq : ∀ x, Union l x ↔ Union m x) : weight l = weight m := by
  have go {k t : Nat} {l : List (Plaque A k)} {m : List (Plaque A t)}
      (a : l.Nodup) (b : m.Nodup) (eq : ∀ x, Union l x ↔ Union m x) (le : k ≤ t) : weight l = weight m := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [←refineTo_weight l s]
    exact same_cut_weight (refineTo_nd a s) b (fun x => (refineTo_cover l s x).trans (eq x))
  by_cases le : k ≤ t
  · exact go a b eq le
  · exact (go b a (fun x => (eq x).symm) (by omega)).symm

end
end SFTDimension.PlaqueCounts
