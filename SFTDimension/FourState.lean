import SFTDimension.PeriodicAction
import SFTDimension.Endpoints
import SFTDimension.RectPositive
import SFTDimension.SignedTriangle
import SFTDimension.BridgeGrowth

/-! Explicit four-state example (r=2 in Notes/FourState/Four-state-image.md).
The unit lifts use elementary positive RS factorizations. The second part
checks the concrete weighted common expansions for every shear depth.
The identification of their actions on the stationary dimension group is
not inferred just from the existence of the weighted conjugacies. -/

namespace SFTDimension.FourState
open Bipartite Dim

def w (i : Fin 4) : Int := if i.val < 2 then 1 else -1
def u (i : Fin 4) : Int := if i.val = 0 then 1 else if i.val = 1 then -1 else 0
def v (i : Fin 4) : Int := if i.val = 2 then 1 else if i.val = 3 then -1 else 0
def N (i j : Fin 4) : Int := u i * v j
def formula (p q c f : Int) (i j : Fin 4) : Int :=
  p + q*w i*w j + c*(u i*u j + v i*v j) + f*N i j

def entries := formula 1024 16 8 8

theorem entries_large : ∀ i j : Fin 4, 999 < entries i j := by decide
def A : Mat 4 4 := Mat.fromRows entries (fun i j => by have := entries_large i j; omega)

@[simp] theorem entry (i j : Fin 4) : A (unitVec i) j = entries i j := by
  rw [A,Mat.fromRows_unit]

theorem primitive : Primitive A := ⟨by decide,1,by decide,fun i j => by
  change 0 < A (unitVec i) j
  rw [entry]
  have := entries_large i j
  omega⟩

/-- 0 = base; 1,2,3 = double the Perron, w, or Jordan unit;
4,5 = negate the w or Jordan unit. -/
def rp (k : Fin 6) : Int := if k.val = 1 then 32 else 16
def rq (k : Fin 6) : Int := if k.val = 2 then 4 else if k.val = 4 then -2 else 2
def rc (k : Fin 6) : Int := if k.val = 3 then 4 else if k.val = 5 then -2 else 2
def sp (k : Fin 6) : Int := if k.val = 1 then 8 else 16
def sq (k : Fin 6) : Int := if k.val = 2 then 1 else if k.val = 4 then -2 else 2
def sc (k : Fin 6) : Int := if k.val = 3 then 1 else if k.val = 5 then -2 else 2

def re (k : Fin 6) := formula (rp k) (rq k) (rc k) 0
def se (k : Fin 6) := formula (sp k) (sq k) (sc k) (sc k)
theorem re_pos : ∀ (k : Fin 6) (i j : Fin 4), 0 < re k i j := by decide
theorem se_pos : ∀ (k : Fin 6) (i j : Fin 4), 0 < se k i j := by decide

def R (k : Fin 6) : Mat 4 4 := Mat.fromRows (re k) (fun i j => Int.le_of_lt (re_pos k i j))
def S (k : Fin 6) : Mat 4 4 := Mat.fromRows (se k) (fun i j => Int.le_of_lt (se_pos k i j))

@[simp] theorem rEntry (k : Fin 6) (i j : Fin 4) : R k (unitVec i) j = re k i j := by
  rw [R,Mat.fromRows_unit]
@[simp] theorem sEntry (k : Fin 6) (i j : Fin 4) : S k (unitVec i) j = se k i j := by
  rw [S,Mat.fromRows_unit]

private theorem leftEntries : ∀ (k : Fin 6) (i j : Fin 4),
    ((List.finRange 4).map (fun h => (re k i h).toNat * (se k h j).toNat)).sum =
      (entries i j).toNat := by decide
private theorem rightEntries : ∀ (k : Fin 6) (i j : Fin 4),
    ((List.finRange 4).map (fun h => (se k i h).toNat * (re k h j).toNat)).sum =
      (entries i j).toNat := by decide

theorem factor_left (k : Fin 6) : (R k).thenM (S k) = A := by
  apply Mat.ext; funext x
  apply congrFun (funext (Mat.by_rows (R := (R k).thenM (S k)) (S := A) ?_)) x
  intro i; funext j
  have eq : mult ((R k).thenM (S k)) i j = mult A i j := by
    rw [mul_sum]
    simp only [mult,rEntry,sEntry,entry]
    exact leftEntries k i j
  rw [← mult_cast,← mult_cast A,eq]

theorem factor_right (k : Fin 6) : (S k).thenM (R k) = A := by
  apply Mat.ext; funext x
  apply congrFun (funext (Mat.by_rows (R := (S k).thenM (R k)) (S := A) ?_)) x
  intro i; funext j
  have eq : mult ((S k).thenM (R k)) i j = mult A i j := by
    rw [mul_sum]
    simp only [mult,rEntry,sEntry,entry]
    exact rightEntries k i j
  rw [← mult_cast,← mult_cast A,eq]

def witness (k : Fin 6) : SE A A (R k) (S k) 1 :=
  elementary_of_factors _ _ (factor_left k) (factor_right k)

def lift (k : Fin 6) : Iso A A := SE.iso (k := 0) (l := 1) (witness k)

theorem lift_image (k : Fin 6) : InImage (lift k) := Path.edge (witness k)

def unitLift (k : Fin 6) : Iso A A := (lift 0).flip.thenIso (lift k)

theorem unitLift_image (k : Fin 6) : InImage (unitLift k) := by
  change Path A A ((lift k).act ∘ (lift 0).inv)
  have h : Path A A (lift 0).inv := Path.back (witness 0)
  exact h.append (lift_image k)

theorem unitLift_stage (k : Fin 6) (n : Nat) (x : Vec 4) :
    (unitLift k).act (stage A n x) = stage A (n+1) (R k (S 0 x)) := by
  change (lift k).act ((lift 0).inv (stage A n x)) = _
  rw [show (lift 0).inv (stage A n x) = stage A (n+1) (S 0 x) from
    map_rep _ (witness 0).backward 1 n x]
  exact map_rep _ (witness k).forward 0 (n+1) (S 0 x)

theorem unitLift_code (k : Fin 6) :
    ∃ F, PeriodicAction.Traversal A A (unitLift k).act F :=
  PeriodicAction.path_iff_traversal.mp (unitLift_image k)

end SFTDimension.FourState

namespace SFTDimension.FourState
open Rectangle

/-- Tables with only unit-duration edges at the start; after m rounds
each of rows 0,1 has had one chosen edge to 2 grouped at each of the
durations 1,...,m. -/
def prepared (m : Nat) (j : Edge 4) : Int :=
  if j.src.val < 2 then
    (if j.extra = 0 then entries j.src j.dst
     else if j.extra ≤ m then entries 2 j.dst else 0) -
    (if j.extra < m ∧ j.dst = 2 then 1 else 0)
  else if j.extra = 0 then entries j.src j.dst else 0

theorem prepared_good (m : Nat) : Good (prepared m) := by
  intro j
  have h := entries_large j.src j.dst
  have h' := entries_large 2 j.dst
  unfold prepared
  by_cases a : j.src.val < 2 <;> by_cases b : j.extra = 0 <;>
    by_cases c : j.extra ≤ m <;> by_cases e : j.extra < m ∧ j.dst = 2 <;>
    simp [a,b,c,e] at h h' ⊢ <;> omega

theorem prepared_zero : prepared 0 = pad A 4 := by
  funext j
  unfold prepared pad
  have hs := j.src.isLt
  have ht := j.dst.isLt
  by_cases h : j.extra = 0 <;> simp [h,hs,ht,Bipartite.mult_cast]

def seeds (m : Nat) : List (Edge 4) := [⟨0,2,m⟩,⟨1,2,m⟩]

private theorem seeds_rect (m : Nat) : Rect (seeds m ++ []) := by
  intro i hi j hj
  simp [seeds] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp

private theorem seed_change (m : Nat) (r : Fin 4) (j : Edge 4) :
    change (prepared m) ⟨r,2,m⟩ j =
      if r = j.src then (if j.extra = m+1 then entries 2 j.dst else 0) -
        (if j.dst = 2 ∧ j.extra = m then 1 else 0) else 0 := by
  obtain ⟨i,k,q⟩ := j
  by_cases h : r = i
  · subst i
    by_cases hq : m < q
    · have eq : (q-m-1=0) = (q=m+1) := propext (by omega)
      simp [change,produce,prepared,hq,eq,Edge.mk.injEq,show m ≠ q by omega,
        show q ≠ m by omega]
    · have eq : (2 = k ∧ m = q) = (k = 2 ∧ q = m) := propext (by
        constructor <;> intro z <;> exact ⟨z.1.symm,z.2.symm⟩)
      simp [change,produce,hq,show q ≠ m+1 by omega,Edge.mk.injEq,eq]
  · simp [change,produce,h,Edge.mk.injEq]

theorem seed_algebra (m : Nat) (j : Edge 4) :
    prepared (m+1) j = prepared m j + sum (prepared m) (seeds m) j - sum (prepared m) [] j := by
  obtain ⟨i,k,q⟩ := j
  simp only [seeds,sum,seed_change,Int.sub_zero,Int.add_zero]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    have := i.isLt
    omega
  rcases hi with rfl|rfl|rfl|rfl <;>
    by_cases h0 : q=0 <;> by_cases h1 : q=m+1 <;> by_cases h2 : q=m <;>
    by_cases h3 : q<m <;> by_cases hk : k=2 <;>
    simp [prepared,h0,h1,h2,h3,hk,show (q≤m+1) = (q≤m ∨ q=m+1) by apply propext; omega,
      show (q<m+1) = (q<m ∨ q=m) by apply propext; omega] <;> omega

theorem preparation (m : Nat) : Chain (pad A 4) (prepared m) := by
  induction m with
  | zero => rw [prepared_zero]; exact .refl _
  | succ m ih =>
    exact ih.trans (.row ⟨prepared_good m,prepared_good (m+1),seeds m,[],
      seeds_rect m,by simp,seed_algebra m⟩)

/-- q is extra duration, so the shear monomial is t^(q+1)N. -/
def changed (q : Nat) (j : Edge 4) : Int :=
  prepared (q+2) j - (if j.extra = q then N j.src j.dst else 0) +
    (if j.extra = q+1 then 16*N j.src j.dst else 0)

def plusEdges (q : Nat) : List (Edge 4) := [⟨0,2,q⟩,⟨1,3,q⟩]
def minusEdges (q : Nat) : List (Edge 4) := [⟨0,3,q⟩,⟨1,2,q⟩]

theorem changed_good (q : Nat) (hq : 0 < q) : Good (changed q) := by
  intro j
  have hb := prepared_good (q+2) j
  have hN : -1 ≤ N j.src j.dst ∧ N j.src j.dst ≤ 1 := by
    exact (by decide : ∀ i j : Fin 4, -1 ≤ N i j ∧ N i j ≤ 1) _ _
  by_cases hi : j.src.val < 2
  · have hlarge (h : j.extra = q ∨ j.extra = q+1) : 998 < prepared (q+2) j := by
      have hh := entries_large 2 j.dst
      unfold prepared
      rw [if_pos hi,if_neg (by omega),if_pos (by omega)]
      split <;> omega
    unfold changed
    split <;> split <;> first | omega | (have := hlarge (by omega); omega)
  · have hzero : N j.src j.dst = 0 := by
      unfold N u
      rw [if_neg (by omega),if_neg (by omega),Int.zero_mul]
    simp [changed,hzero,hb]

theorem at_bound (m : Nat) : ∀ j : Edge 4, m < j.extra → prepared m j = 0 := by
  intro j hj
  unfold prepared
  simp [show j.extra ≠ 0 by omega, show ¬ j.extra ≤ m by omega, show ¬ j.extra < m by omega]

theorem changed_bound (q : Nat) : ∀ j : Edge 4, q+2 < j.extra → changed q j = 0 := by
  intro j hj
  simp [changed,at_bound _ _ hj,show j.extra ≠ q by omega,show j.extra ≠ q+1 by omega]

private theorem table_bounded (X : Counts 4) (m : Nat)
    (h : ∀ j : Edge 4, m < j.extra → X j = 0) : ∃ n, Bounded (lab X) n := by
  refine ⟨m+1,fun x => ?_⟩
  have hp := x.ok
  have he : x.edge.extra ≤ m := by
    apply Classical.byContradiction
    intro hn
    rw [h _ (by omega)] at hp
    omega
  unfold lab Edge.len
  omega

end SFTDimension.FourState

namespace SFTDimension.FourState
open Rectangle

theorem signs_rect (q : Nat) : Rect (plusEdges q ++ minusEdges q) := by
  intro i hi j hj
  simp [plusEdges,minusEdges] at hi hj
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;> simp

private theorem signs_disjoint (q : Nat) : ∀ i ∈ plusEdges q, i ∉ minusEdges q := by
  intro i hi hj
  simp [plusEdges,minusEdges] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with h|h <;> simp [Edge.mk.injEq] at h

theorem finite_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have := i.isLt
  omega

set_option maxHeartbeats 0 in
theorem left_algebra (q : Nat) (j : Edge 4) :
    changed q j = prepared (q+2) j + sum (prepared (q+2)) (plusEdges q) j -
      sum (prepared (q+2)) (minusEdges q) j := by
  obtain ⟨i,k,d⟩ := j
  simp only [changed,plusEdges,minusEdges,sum,Int.add_zero,change,produce]
  have e : (d-q-1=0) = (d≤q+1) := propext (by omega)
  rcases finite_cases i with rfl|rfl|rfl|rfl <;> rcases finite_cases k with rfl|rfl|rfl|rfl <;>
    by_cases h : d=q <;> by_cases k : d=q+1 <;> by_cases l : q<d <;>
    simp [Edge.mk.injEq,N,u,v,prepared,entries,formula,w,h,k,l,e,
      show (3:Fin 4).val = 3 by decide,
      show (d≤q+1) = (¬ q<d ∨ d=q+1) by apply propext; omega] <;> omega

def reverseList (L : List (Edge 4)) := L.map Edge.rev

theorem reverse_rect (q : Nat) : Rect (reverseList (plusEdges q) ++ reverseList (minusEdges q)) := by
  intro i hi j hj
  simp [reverseList,plusEdges,minusEdges,Edge.rev] at hi hj
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;> simp

private theorem reverse_disjoint (q : Nat) : ∀ i ∈ reverseList (plusEdges q), i ∉ reverseList (minusEdges q) := by
  intro i hi hj
  simp [reverseList,plusEdges,minusEdges,Edge.rev] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with h|h <;> simp [Edge.mk.injEq] at h

set_option maxHeartbeats 0 in
theorem right_algebra (q : Nat) (j : Edge 4) :
    transpose (changed q) j =
      transpose (prepared (q+2)) j +
      sum (transpose (prepared (q+2))) (reverseList (plusEdges q)) j -
      sum (transpose (prepared (q+2))) (reverseList (minusEdges q)) j := by
  obtain ⟨i,k,d⟩ := j
  simp only [reverseList,plusEdges,minusEdges,List.map_cons,List.map_nil,sum,Int.add_zero,change,produce,transpose,Edge.rev,changed]
  have e : (d-q-1=0) = (d≤q+1) := propext (by omega)
  rcases finite_cases i with rfl|rfl|rfl|rfl <;> rcases finite_cases k with rfl|rfl|rfl|rfl <;>
    by_cases h : d=q <;> by_cases k : d=q+1 <;> by_cases l : q<d <;>
    simp [Edge.mk.injEq,N,u,v,prepared,entries,formula,w,h,k,l,e,
      show (3:Fin 4).val = 3 by decide,
      show (d≤q+1) = (¬ q<d ∨ d=q+1) by apply propext; omega] <;> omega

/-- All four legal common-expansion paths exist, for every depth q+1≥2.
This constructs the time-one loop in weighted edge presentations. -/
theorem shear_moves (q : Nat) (hq : 0 < q) :
    Nonempty (Row (prepared (q+2)) (changed q)) ∧
    Nonempty (Row (transpose (prepared (q+2))) (transpose (changed q))) := by
  exact ⟨⟨prepared_good _,changed_good q hq,plusEdges q,minusEdges q,
    signs_rect q,signs_disjoint q,left_algebra q⟩,
    ⟨fun j => prepared_good _ j.rev,fun j => changed_good q hq j.rev,
    reverseList (plusEdges q),reverseList (minusEdges q),reverse_rect q,reverse_disjoint q,
    right_algebra q⟩⟩

/-- Explicit return to the original graph via the two distinct legal
recodings. This is not a statement identifying the resulting action
on the dimension triple. -/
noncomputable def shear_loop (q : Nat) (hq : 0 < q) :
    Conj (pad A 4) (pad A 4) :=
  let l := Classical.choice (shear_moves q hq).1
  let r := Classical.choice (shear_moves q hq).2
  let f := Classical.choice l.conj
  let g := Classical.choice (column_conj (table_bounded _ _ (at_bound _))
    (table_bounded _ _ (changed_bound _)) r.conj)
  let h := Classical.choice (preparation (q+2)).conj
  ((h.thenIso f).thenIso g.flip).thenIso h.flip

noncomputable def shear_code (q : Nat) (hq : 0 < q) : BlockIso A A :=
  toBlock (((identify A (Nat.le_refl 4)).thenIso (shear_loop q hq)).thenIso
    (identify A (Nat.le_refl 4)).flip)

end SFTDimension.FourState

namespace SFTDimension.FourState
open Signed Dim Bipartite

def nilMat : ZMat 4 4 := ZMat.ofRows N
def scaledNil : ZMat 4 4 := ZMat.ofRows (fun i j => 16*N i j)
def zeroMat : ZMat 4 4 := ZMat.ofRows (fun _ _ => 0)

private theorem ext_entries {T U : ZMat 4 4} (eq : ∀ i j, T.entry i j = U.entry i j) :
    T = U := by
  rw [← T.expand,← U.expand]
  congr 1
  funext i j
  exact eq i j

private theorem eq_left : (integral A).mul nilMat = scaledNil := by
  apply ext_entries
  intro i j
  rw [ZMat.formula,scaledNil,ZMat.entry_ofRows]
  simp only [integral_entry,mult_cast,entry,nilMat,ZMat.entry_ofRows]
  exact (by decide : ∀ i j : Fin 4,
    ((List.finRange 4).map (fun h => entries i h * N h j)).sum = 16*N i j) i j

private theorem eq_right : nilMat.mul (integral A) = scaledNil := by
  apply ext_entries
  intro i j
  rw [ZMat.formula,scaledNil,ZMat.entry_ofRows]
  simp only [integral_entry,mult_cast,entry,nilMat,ZMat.entry_ofRows]
  exact (by decide : ∀ i j : Fin 4,
    ((List.finRange 4).map (fun h => N i h * entries h j)).sum = 16*N i j) i j

theorem nil_commutes (x : Vec 4) : nilMat (A x) = A (nilMat x) :=
  congrArg (fun T : ZMat 4 4 => T x) (eq_left.trans eq_right.symm)

theorem nil_square (x : Vec 4) : nilMat (nilMat x) = fun _ => 0 := by
  have eq : nilMat.mul nilMat = zeroMat := by
    apply ext_entries
    intro i j
    rw [ZMat.formula,zeroMat,ZMat.entry_ofRows]
    simp only [nilMat,ZMat.entry_ofRows]
    exact (by decide : ∀ i j : Fin 4,
      ((List.finRange 4).map (fun h => N i h * N h j)).sum = 0) i j
  change (nilMat.mul nilMat) x = _
  rw [eq]
  funext j
  simp only [zeroMat,ZMat.ofRows,Int.mul_zero]
  rfl

private theorem pow_large (n : Nat) (i j : Fin 4) :
    1 ≤ A.pow (n+1) (unitVec i) j := by
  induction n generalizing j with
  | zero => change 1 ≤ A (unitVec i) j
            rw [entry]
            have := entries_large i j
            omega
  | succ n ih =>
    rw [← mult_cast]
    have p := BridgeGrowth.power_via A (n+1) 1 i i j
    change mult (A.pow (n+1)) i i * mult (A.pow 1) i j ≤ mult (A.pow (n+1+1)) i j at p
    have a : 1 ≤ mult (A.pow (n+1)) i i := by
      have := ih i
      rw [← mult_cast] at this
      omega
    have b : 1 ≤ mult (A.pow 1) i j := by
      have := entries_large i j
      change 1 ≤ mult A i j
      have e := mult_cast A i j
      rw [entry] at e
      omega
    have h := Nat.mul_le_mul a b
    omega

private theorem nil_range : ∀ i j : Fin 4, -1 ≤ N i j ∧ N i j ≤ 1 := by decide

def shearFactor (n : Nat) (neg : Bool) : Mat 4 4 :=
  Mat.fromRows (fun i j => A.pow (n+1) (unitVec i) j + (if neg then -N i j else N i j))
    (fun i j => by
      have p := pow_large n i j
      have h := nil_range i j
      cases neg <;> simp <;> omega)

theorem shearFactor_apply (n : Nat) (neg : Bool) (x : Vec 4) :
    shearFactor n neg x = fun j => A.pow (n+1) x j + (if neg then -nilMat x j else nilMat x j) := by
  apply vec_ind (P := fun x => shearFactor n neg x =
    fun j => A.pow (n+1) x j + (if neg then -nilMat x j else nilMat x j)) <;> try assumption
  · simp
  · intro i
    rw [shearFactor,Mat.fromRows_unit]
    funext j
    have h : nilMat (unitVec i) j = N i j := ZMat.entry_ofRows _ _ _
    rw [h]
  · intro a b ha hb
    funext j
    rw [(shearFactor n neg).add,ha,hb,(A.pow (n+1)).add,nilMat.add]
    cases neg <;> simp <;> omega
  · intro a ha
    funext j
    rw [(shearFactor n neg).neg,ha,(A.pow (n+1)).neg,nilMat.neg]
    cases neg <;> simp <;> omega

private theorem nil_pow (n : Nat) (x : Vec 4) : nilMat (A.pow n x) = A.pow n (nilMat x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Mat.pow_succ,nil_commutes,ih,Mat.pow_succ]

private theorem shear_comm (n : Nat) (b : Bool) (x : Vec 4) :
    shearFactor n b (A x) = A (shearFactor n b x) := by
  rw [shearFactor_apply,shearFactor_apply,A.pow_turn,nil_commutes]
  funext j
  rw [A.add]
  cases b <;> simp [A.neg]

private theorem shear_inverse_product (n : Nat) (b : Bool) (x : Vec 4) :
    shearFactor n (!b) (shearFactor n b x) = A.pow ((n+1)+(n+1)) x := by
  rw [shearFactor_apply,shearFactor_apply,A.pow_add (n+1) (n+1) x]
  cases b <;> simp only [Bool.not_false,Bool.not_true, Bool.false_eq_true, if_false, if_true]
  all_goals
    funext j
    rw [(A.pow (n+1)).add,nilMat.add,nil_pow]
    simp only [(A.pow (n+1)).neg,nilMat.neg,nil_square,Int.add_zero,Int.neg_zero]
    omega

/-- An actual ordered dimension-group automorphism with representative
A^(n+1)+N at stage n+1 and inverse A^(n+1)−N. This checks the algebraic
target of the recut construction, separately from its dynamical realization. -/
def shearIso (n : Nat) : Iso A A :=
  SE.iso (k := n+1) (l := n+1)
    ⟨shear_comm n false,shear_comm n true,
      shear_inverse_product n false,shear_inverse_product n true⟩

theorem shearIso_stage (n m : Nat) (x : Vec 4) :
    (shearIso n).act (stage A m x) =
      stage A (m+(n+1)) (fun j => A.pow (n+1) x j + nilMat x j) := by
  change (late (n+1) ∘ map (shearFactor n false) (shear_comm n false)) (stage A m x) = _
  rw [map_rep _ _ _ m x,shearFactor_apply]
  rfl

end SFTDimension.FourState

namespace SFTDimension.FourState
open Signed Dim

def inverseMultiple : ZMat 4 4 := ZMat.ofRows (formula 1 64 512 (-512))

private theorem inverse_identity : (integral A).mul inverseMultiple =
    ZMat.ofRows (fun i j => if i = j then 16384 else 0) := by
  apply ext_entries
  intro i j
  rw [ZMat.formula,ZMat.entry_ofRows]
  simp only [integral_entry,Bipartite.mult_cast,entry,inverseMultiple,ZMat.entry_ofRows]
  exact (by decide : ∀ i j : Fin 4,
    ((List.finRange 4).map (fun h => entries i h * formula 1 64 512 (-512) h j)).sum =
      (if i = j then 16384 else 0)) i j

private theorem scale_identity (x : Vec 4) :
    (ZMat.ofRows (fun i j : Fin 4 => if i = j then 16384 else 0)) x =
      fun j => 16384*x j := by
  apply vec_ind (P := fun x => (ZMat.ofRows (fun i j : Fin 4 => if i = j then 16384 else 0)) x =
      fun j => 16384*x j) <;> try assumption
  · simp
  · intro i
    funext j
    rw [show (ZMat.ofRows (fun i j : Fin 4 => if i = j then 16384 else 0))
      (unitVec i) j = _ from ZMat.entry_ofRows _ _ _]
    unfold unitVec
    split <;> simp
  · intro x y hx hy
    funext j
    rw [ZMat.add,hx,hy,Int.mul_add]
  · intro x hx
    funext j
    rw [ZMat.neg,hx,Int.mul_neg]

theorem injective : Function.Injective A.act := by
  intro x y eq
  have he := congrArg inverseMultiple.act eq
  change ((integral A).mul inverseMultiple) x = ((integral A).mul inverseMultiple) y at he
  rw [inverse_identity,scale_identity,scale_identity] at he
  funext j
  have h := congrFun he j
  omega

theorem pow_injective (n : Nat) : Function.Injective (A.pow n).act := by
  induction n with
  | zero => intro x y h; exact h
  | succ n ih => intro x y h; exact ih (injective h)

private theorem all_even : ∀ i j : Fin 4, entries i j % 2 = 0 := by decide

private theorem even_image (x : Vec 4) (j : Fin 4) : A x j % 2 = 0 := by
  apply vec_ind (P := fun x => A x j % 2 = 0)
  · simp
  · intro i; rw [entry]; exact all_even i j
  · intro x y h g; rw [A.add]; omega
  · intro x h; rw [A.neg]; omega

/-- The shear's minimal possible stationary representative delay is its
specified exponent. This is an algebraic lower bound, not an asserted
coding radius theorem. -/
theorem shear_min_delay (n k : Nat) (R : Mat 4 4) (h : Represents (shearIso n).act R k) :
    n+1 ≤ k := by
  by_cases hk : n+1 ≤ k
  · exact hk
  let x : Vec 4 := unitVec 0
  have eq := (h 0 x).symm.trans (shearIso_stage n 0 x)
  simp only [Nat.zero_add] at eq
  obtain ⟨t,ht⟩ := eq_stage.mp eq
  let m := t+k+(n+1)
  have he := ht m (by unfold m; omega)
  rw [show m-k = (n+1-k)+(m-(n+1)) by unfold m; omega,
    A.pow_add] at he
  have e := pow_injective (m-(n+1)) he
  have e2 := congrFun e 2
  have p := even_image (A.pow (n-k) (R x)) 2
  rw [show n+1-k=(n-k)+1 by omega,Mat.pow_succ] at e2
  have q := even_image (A.pow n x) 2
  have z : nilMat x 2 = 1 := by
    change (ZMat.ofRows N).entry 0 2 = 1
    rw [ZMat.entry_ofRows]
    decide
  rw [Mat.pow_succ,z] at e2
  omega

end SFTDimension.FourState
