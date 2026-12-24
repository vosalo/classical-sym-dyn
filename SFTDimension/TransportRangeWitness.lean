import SFTDimension.TransportRange

/-!
Actual nonnegative shift equivalences for the basis extracted from an
oriented network. No fixed bound on the positive powers needs to be
provided. The same word compares the characters at all periods at once.
-/
namespace SFTDimension.Signed
open Effective
variable {d e : Nat} {X : Mat d d} {Y : Mat e e} {Q G : Type}

namespace Transport
variable (u : Transport (integral X) (integral Y))

private theorem eventual {n : Nat} {M : Mat n n} (R : ZMat d n)
    (a t : Nat) (atime : a ≤ t) (h : ∀ i j, 0 ≤ (R.mul ((integral M).iter a)).entry i j) :
    ∀ i j, 0 ≤ (R.mul ((integral M).iter t)).entry i j := by
  intro i j
  change 0 ≤ (integral M).iter t (R (unitVec i)) j
  rw [← Nat.add_sub_of_le atime,iter_add,ZMat.iter_integral M (t-a)]
  exact (M.pow (t-a)).pos _ (h i) j

theorem simultaneous (p : u.Positive) : ∃ n, u.NonnegAt n n := by
  obtain ⟨a,b,h,g⟩ := p
  exact ⟨a+b,eventual u.R a (a+b) (by omega) h,eventual u.S b (a+b) (by omega) g⟩

private def advance (p : ∃ n, u.NonnegAt n n) (n : Nat)
    (past : ∀ i < n, ¬ u.NonnegAt i i) : {m // u.NonnegAt m m} :=
  if h : u.NonnegAt n n then ⟨n,h⟩
  else advance p (n+1) (fun i hi => by
    by_cases e : i = n
    · exact e ▸ h
    · exact past _ (by omega))
termination_by Classical.choose p - n
decreasing_by
  have ht := Classical.choose_spec p
  have hn : n < Classical.choose p := by
    rcases Nat.lt_trichotomy n (Classical.choose p) with a|a|a
    · exact a
    · rw [← a] at ht; contradiction
    · exact (past _ a ht).elim
  omega

def positiveData (p : u.Positive) : {t : Data X Y // u.Aligned (ofData t)} :=
  let n := u.advance (u.simultaneous p) 0 (fun _ lt => (Nat.not_lt_zero _ lt).elim)
  let P := Mat.fromRows (u.R.mul ((integral Y).iter n.val)).entry n.property.1
  let Q := Mat.fromRows (u.S.mul ((integral X).iter n.val)).entry n.property.2
  have hP : integral P = u.R.mul ((integral Y).iter n.val) := ZMat.expand _
  have hQ : integral Q = u.S.mul ((integral X).iter n.val) := ZMat.expand _
  have se : SE X Y P Q (u.k+n.val+(u.l+n.val)) := by
    apply integral_iff.mp
    rw [hP,hQ]
    constructor
    · intro x
      change (integral Y).iter n.val (u.R (integral X x)) = _
      rw [u.se.forward,ZMat.turn]
      rfl
    · intro x
      change (integral X).iter n.val (u.S (integral Y x)) = _
      rw [u.se.backward,ZMat.turn]
      rfl
    · intro x
      change (integral X).iter n.val (u.S ((integral Y).iter n.val (u.R x))) = _
      rw [u.se.power_back,u.se.rs,← iter_add,← iter_add]
      congr 2
      omega
    · intro y
      change (integral Y).iter n.val (u.R ((integral X).iter n.val (u.S y))) = _
      rw [u.se.power,u.se.sr,← iter_add,← iter_add]
      congr 2
      omega
  ⟨⟨P,Q,u.k+n.val,u.l+n.val,se⟩,n.val,0,by
    change n.val+u.k = 0+(u.k+n.val)
    omega,by
    intro x
    change _ = integral P x
    rw [hP]
    rfl⟩

theorem positiveData_val (p : u.Positive) {i : Nat} (hi : 0 < i) :
    chi (u.positiveData p).val.iso i = u.val i :=
  (((u.positiveData p).property.val_eq hi).trans (ofData_val _ hi)).symm

end Transport

namespace Network
variable (M : Network X Y Q G)

/-- Some transports can agree at every coordinate even when they are
distinct on the dimension group. The equality here concerns characters. -/
def Full : Prop :=
  ∀ U : Iso X Y, ∃ w, w ⊆ M.sys.letters ∧ ∃ eq : M.sys.eval w = M.goal,
    ∀ i, 0 < i → (M.finish w eq).val i = chi U i

theorem Full.covers {N : Network X Y Q G} (h : N.Full) : N.Covers := by
  intro U
  obtain ⟨w,sp,eq,v⟩ := h U
  exact ⟨w,sp,eq,fun i g => v i (by have := g.1; omega)⟩

variable [DecidableEq Q]

def witnesses (o : M.Oriented) (h : M.sys.Reach M.goal) :
    Data X Y × List (Data X X) :=
  ⟨((M.base h).positiveData (o h).1).val,
    M.loops.attach.map (fun u => (u.val.positiveData ((o h).2 u.val u.property)).val)⟩

theorem witnesses_bound (o : M.Oriented) (h : M.sys.Reach M.goal) :
    (M.witnesses o h).2.length ≤ M.vertices.length * M.sys.letters.length := by
  simp only [witnesses,List.length_map,List.length_attach]
  exact M.loops_length

/-- Composition of nonnegative data can be performed without a new
search for maps or a call to a classical existence theorem. -/
def before (a : Data X X) (b : Data X Y) : Data X Y :=
  ⟨a.P.thenM b.P,b.Q.thenM a.Q,a.k+b.k,b.l+a.l,
    integral_iff.mp ((Transport.ofData a).comp (Transport.ofData b)).se⟩

def expand (b : Data X Y) : List (Data X X) → Data X Y
  | [] => b
  | a :: w => before a (expand b w)

theorem before_val (a : Data X X) (b : Data X Y) {i : Nat} (hi : 0 < i) :
    chi (before a b).iso i = (chi a.iso i + chi b.iso i) % i := by
  rw [← Transport.ofData_val _ hi,← Transport.ofData_val _ hi,← Transport.ofData_val _ hi]
  exact ((Transport.ofData a).comp_val (Transport.ofData b) hi)

theorem lift_list (o : M.Oriented) (h : M.sys.Reach M.goal)
    (us : List (Transport (integral X) (integral X))) (hs : us ⊆ M.loops) :
    ∃ vs, vs ⊆ (M.witnesses o h).2 ∧ vs.length = us.length ∧
      ∀ i, 0 < i → chi (expand (M.witnesses o h).1 vs).iso i =
        (total us i + (M.base h).val i) % i := by
  induction us with
  | nil =>
    refine ⟨[],by simp,rfl,fun i hi => ?_⟩
    rw [total,Nat.zero_add,Nat.mod_eq_of_lt ((M.base h).bound hi)]
    exact (M.base h).positiveData_val (o h).1 hi
  | cons u us ih =>
    obtain ⟨hu,p⟩ := List.cons_subset.mp hs
    obtain ⟨vs,hv,l,a⟩ := ih p
    let x := (u.positiveData ((o h).2 _ hu)).val
    have mem : x ∈ (M.witnesses o h).2 :=
      List.mem_map.mpr ⟨⟨u,hu⟩,List.mem_attach ..,rfl⟩
    refine ⟨x :: vs,List.cons_subset.mpr ⟨mem,hv⟩,by simp [l],fun i hi => ?_⟩
    rw [expand,before_val _ _ hi,a i hi,show chi x.iso i = u.val i from
      u.positiveData_val _ hi,total,Nat.add_mod_mod,Nat.add_assoc]

/-- Every ordered character sequence is realized by a positive word
in the fixed finite list followed by the chosen base. Conversely every
such word gives an actual ordered isomorphism by construction. -/
theorem all_periods (o : M.Oriented) (cov : M.Full) (h : M.sys.Reach M.goal) (U : Iso X Y) :
    ∃ vs, vs ⊆ (M.witnesses o h).2 ∧
      ∀ i, 0 < i → chi (expand (M.witnesses o h).1 vs).iso i = chi U i := by
  obtain ⟨w,hw,eq,v⟩ := cov U
  obtain ⟨us,hs,_,a⟩ := M.generate h w hw eq
  obtain ⟨vs,hv,_,b⟩ := M.lift_list o h us hs
  exact ⟨vs,hv,fun i hi => (b _ hi).trans ((a _ hi).trans (v _ hi))⟩

end Network
end SFTDimension.Signed
