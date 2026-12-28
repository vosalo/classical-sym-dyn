import SFTDimension.BridgeCharacter

/-! A common downstream attachment can enforce a return modulus without
changing the obstruction detected by the first two blocks. -/
namespace SFTDimension.Shear
open Bipartite Bridge BridgeGrowth Signed Signed.Effective BridgeTransport BridgeEnds
open MultiBridgeImage Components PreparedActualExistence PeriodicAction PlaqueAction
variable {d e f k : Nat} {P : Mat d d} {Q : Mat e e} {R : Mat d e} {S : Mat e d}
  {Y : Mat e f} {G : Mat f f}

/-- Concatenate the identity with any optional direct connector to the tail. -/
def entryRow (Z : Mat e f) : Mat e (e+f) where
  act x := cat x (Z x)
  add x y i := by
    cases i using Fin.addCases with
    | left j => simp [cat]
    | right j => simp only [cat,Fin.addCases_right]; exact Z.add _ _ _
  pos x h i := by
    cases i using Fin.addCases with
    | left j => simp only [cat,Fin.addCases_left]; exact h _
    | right j => simp only [cat,Fin.addCases_right]; exact Z.pos _ h _

private def takeHead (T : Mat d (e+f)) : Mat d e where
  act x := top (T x)
  add x y j := T.add x y (j.castAdd f)
  pos x h j := T.pos x h (j.castAdd f)

private theorem starts (X : Mat d (e+f)) (h : ∀ i : Fin e, ∃ t, 0 < mult X t (i.castAdd f))
    (y : Rooted Q Y G) : Rooted P X (upper Q Y G) := by
  intro j
  cases j using Fin.addCases with
  | left i =>
    obtain ⟨t,a⟩ := h i
    exact ⟨0,t,a⟩
  | right j =>
    obtain ⟨n,i,w⟩ := y j
    obtain ⟨v,u,g⟩ := split_pos w
    obtain ⟨t,a⟩ := h i
    let H := upper Q Y G
    have e1 : 0 < mult H (i.castAdd f) (v.natAdd e) := by unfold H; rwa [upper_lr]
    have e2 : 0 < mult (H.pow n) (v.natAdd e) (j.natAdd e) := by unfold H; rwa [power_upper,upper_rr]
    have eq : H.pow (1+n) = H.thenM (H.pow n) := Mat.ext (funext (H.pow_add 1 n))
    exact ⟨1+n,t,by rw [eq]; exact then_pos a (then_pos e1 e2)⟩

theorem connector_tail_read (p : Primitive P) (q : Primitive Q) (a : SE P Q R S k)
    (y : Rooted Q Y G) (hg : ∀ j, Reach G j j) (Z : Mat e f)
    (w : Strong (upper P (R.thenM (entryRow Z)) (upper Q Y G))
                (upper Q (entryRow Z) (upper Q Y G))) :
    Attains P Q (integral R) := by
  obtain ⟨n,hn,b⟩ := powers_positive q
  have rq : ∀ i, Reach Q i i := fun i => positive_power_reach hn (b _ (Nat.le_refl _) i i)
  have rg : ∀ j, Reach (upper Q Y G) j j := by
    intro j
    cases j using Fin.addCases with
    | left i =>
      exact positive_power_reach hn (by rw [power_upper,upper_ll]; exact b _ (Nat.le_refl _) i i)
    | right j =>
      obtain ⟨m,hm,t⟩ := (hg j).pow
      exact positive_power_reach hm (by rw [power_upper,upper_rr]; exact t)
  have h1 : Rooted P (R.thenM (entryRow Z)) (upper Q Y G) := by
    refine starts _ (fun i => ?_) y
    obtain ⟨t,l⟩ := se_column a rq i
    exact ⟨t,by simpa only [mult,Mat.thenM,entryRow,cat,Fin.addCases_left] using l⟩
  have h2 : Rooted Q (entryRow Z) (upper Q Y G) :=
    starts _ (fun i => ⟨i,by simp [mult,entryRow,cat,unitVec]⟩) y
  obtain ⟨_,h⟩ := w.product
  obtain ⟨D,T,E,rfl,u,v⟩ := rooted_restrict p q h1 h2 rg rg h
  obtain ⟨F,V,J,rfl,ef,_⟩ := rooted_restrict q q y y hg hg v
  obtain ⟨_,m,b⟩ := PairedProduct.enrich u
  obtain ⟨_,r,g⟩ := PairedProduct.enrich ef
  let s : Data P Q := ⟨_,_,0,m,by rw [Nat.zero_add]; exact b.se⟩
  let t : Data P Q := ⟨_,_,0,k+r,by rw [Nat.zero_add]; exact compose_se a g.se⟩
  let W := takeHead (e:=e) (f:=f) T
  have eq (x : Vec d) (j : Fin e) :
      s.P x j + Q (W x) j = t.P x j + W (P x) j := by
    have z := congrArg (fun z => bot (d:=e) (e:=e+f) z (j.castAdd f))
      ((BridgeProducts.shift_equivalence h).choose_spec.choose_spec.forward
        (cat x (fun _ : Fin (e+f) => 0)))
    have first (D : Mat e e) (V : Mat e f) (J : Mat f f) (x : Vec (e+f)) :
        upper D V J x (j.castAdd f) = D (top x) j := by simp [upper,cat]
    have use {a : Nat} (X : Mat d (e+f)) (U : Mat d a) (W : Mat (e+f) (e+f)) :
        upper U X W (cat x (fun _ : Fin (e+f) => 0)) = cat (U x) (X x) := by
      simp only [upper,top_cat,bot_cat,Mat.zero,Int.add_zero]
    simp only [use] at z
    have botu {a b : Nat} (U : Mat a b) (X : Mat a (e+f)) (W : Mat (e+f) (e+f)) (v : Vec a) (w : Vec (e+f)) :
        bot (upper U X W (cat v w)) (j.castAdd f) = X v (j.castAdd f) + W w (j.castAdd f) := by
      simp only [upper,bot_cat,top_cat]
    simp only [botu,first,Mat.thenM,entryRow,top_cat] at z
    simp only [cat,Fin.addCases_left] at z
    change D x j + Q (top (T x)) j = F (R x) j + top (T (P x)) j
    exact z.symm.trans (Int.add_comm _ _)
  exact Attains.cancel_right ef a.forward
    (comm_transfer p q s t rfl W eq (Attains.of_product u))

theorem connector_tail_iff (p : Primitive P) (q : Primitive Q) (a : SE P Q R S k)
    (y : Rooted Q Y G) (hg : ∀ j, Reach G j j) (Z : Mat e f) :
    Strong (upper P (R.thenM (entryRow Z)) (upper Q Y G))
           (upper Q (entryRow Z) (upper Q Y G)) ↔ Attains P Q (integral R) :=
  ⟨connector_tail_read p q a y hg Z,fun w => connector_pull w _ _⟩

theorem connector_tail_decision (p : Primitive P) (q : Primitive Q) (v : Data P Q)
    (y : Rooted Q Y G) (hg : ∀ j, Reach G j j) (Z : Mat e f) :
    let A := upper P (v.P.thenM (entryRow Z)) (upper Q Y G)
    let B := upper Q (entryRow Z) (upper Q Y G)
    Ordinary A B ∧ (Strong A B ↔ ∃ F : BlockIso P Q, canonical F = v.iso.act) ∧
      (RawMatrixDecision.SSE (mult A) (mult B) ↔ Compatible v.iso) := by
  dsimp only
  have eq : Strong (upper P (v.P.thenM (entryRow Z)) (upper Q Y G))
      (upper Q (entryRow Z) (upper Q Y G)) ↔ ∃ F : BlockIso P Q, canonical F = v.iso.act := by
    rw [realizes_iff_path,←attain_path (V:=v.iso.act) (map_rep v.P v.h.forward v.k) v.h.forward]
    exact connector_tail_iff p q v.h y hg Z
  rw [RawMatrixDecision.sse_iff,RawMatrixDecision.write_mult,RawMatrixDecision.write_mult]
  exact ⟨⟨_,_,_,connector_se v.h (entryRow Z) (upper Q Y G)⟩,eq,
    eq.trans (ExactRange.canonical_range p q v.iso)⟩

#print axioms connector_tail_iff
#print axioms connector_tail_decision
end SFTDimension.Shear

namespace SFTDimension.Shear
open Bipartite Bridge BridgeGrowth Signed Signed.Effective BridgeTransport BridgeEnds
open MultiBridgeImage Components PreparedActualExistence PeriodicAction PlaqueAction
variable {d e f k : Nat} {P : Mat d d} {Q : Mat e e} {R : Mat d e} {S : Mat e d}

theorem Ordinary.routes {A : Mat d d} {B : Mat e e} (a : Ordinary A B) : RouteCondition A B := by
  obtain ⟨_,_,_,b⟩ := ordinary_prune.mpr a
  let m := joint (prune A).M (prune B).M
  have pos : 0 < m := Nat.lcm_pos (modulus_pos _) (modulus_pos _)
  exact (at_joint (prune A).recurrent (prune B).recurrent).mp
    (same_of_se pos (prune A).recurrent (prune B).recurrent (Wheel.pad pos b) (Nat.dvd_mul_left _ _))

namespace Tail
def next (i : Fin (f+1)) : Fin (f+1) :=
  ⟨(i.val+1)%(f+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def cycle (f : Nat) : Mat (f+1) (f+1) :=
  Mat.fromRows (fun i => unitVec (next i)) (by
    intro i j
    simp only [unitVec]
    split <;> decide)

theorem cycle_power (i : Fin (f+1)) (n : Nat) :
    (cycle f).pow n (unitVec i) =
      unitVec (⟨(i.val+n)%(f+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (f+1)) := by
  induction n with
  | zero =>
    simp only [Mat.pow,Mat.id,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]
  | succ n ih =>
    rw [Mat.pow_succ,ih]
    simp only [cycle,Mat.fromRows_unit,next,Nat.mod_add_mod,Nat.add_assoc]

theorem cycle_recurrent (i : Fin (f+1)) : Reach (cycle f) i i := by
  apply positive_power_reach (n:=f+1) (Nat.succ_pos _)
  simp [mult,cycle_power,unitVec,Nat.mod_eq_of_lt i.isLt]

theorem cycle_return (n : Nat) (h : 0 < mult ((cycle f).pow n) 0 0) : f+1 ∣ n := by
  apply Classical.byContradiction; intro x
  have ne : n%(f+1) ≠ 0 := fun t => x (Nat.dvd_of_mod_eq_zero t)
  simp [mult,cycle_power,unitVec,Fin.ext_iff,ne] at h

theorem clear_dvd {X : Mat d (e+(f+1))} {Y : Mat e (f+1)} {n : Nat} (_hn : 0 < n)
    (w : Aperiodic ((upper P X (upper Q Y (cycle f))).pow n)) : f+1 ∣ n := by
  let A := upper P X (upper Q Y (cycle f))
  let j := ((0 : Fin (f+1)).natAdd e).natAdd d
  have recu : Reach A j j := by
    obtain ⟨t,u,z⟩ := (cycle_recurrent (0 : Fin (f+1))).pow
    apply positive_power_reach u
    unfold A j
    rwa [power_upper,upper_rr,power_upper,upper_rr]
  have z : Reach (A.pow n) j j := by
    obtain ⟨t,u,h⟩ := recu.pow
    apply positive_power_reach u
    rw [CycleFire.pow_mul]
    exact (show Cyclic.Reach A j j t from h).repeat n
  obtain ⟨s,o⟩ := (recurrent_wait_iff _).mpr w j z
  have dv (l : Nat) (le : s ≤ l) : f+1 ∣ l*n := by
    have u := o l le
    unfold j at u
    rw [CycleFire.pow_mul,power_upper,upper_rr,power_upper,upper_rr] at u
    exact cycle_return _ u
  have g := dv (s+1) (Nat.le_succ _)
  rw [Nat.succ_mul] at g
  exact (Nat.dvd_add_iff_right (dv s (Nat.le_refl _))).mpr g

def feed (e f : Nat) : Mat e f :=
  Mat.fromRows (fun _ _ => 1) (fun _ _ => by dsimp only; decide)

theorem fed (q : Primitive Q) : Rooted Q (feed e (f+1)) (cycle f) := by
  intro i
  exact ⟨0,⟨0,q.1⟩,by simp [feed,mult,Mat.pow,Mat.thenM,Mat.id,Mat.fromRows_unit]⟩

def row (e f : Nat) := entryRow (zero e (f+1))

def block (P : Mat d d) (R : Mat d e) (Q : Mat e e) (f : Nat) :=
  upper P (R.thenM (row e f)) (upper Q (feed e (f+1)) (cycle f))

def liftR (R : Mat d e) (f : Nat) :=
  upper R (zero d (e+(f+1))) (Mat.id (e+(f+1)))

def liftS (Q : Mat e e) (S : Mat e d) (f k : Nat) :=
  let H := upper Q (feed e (f+1)) (cycle f)
  upper S (bridgePower Q (row e f) H k) (H.pow k)

theorem lift_se (a : SE P Q R S k) (f : Nat) :
    SE (block P R Q f) (block Q (Mat.id e) Q f) (liftR R f) (liftS Q S f k) k :=
  connector_se a _ _

theorem single_edge (a : SE P Q R S k) (h : k ≤ f+1)
    {n : Nat} (hn : 0 < n)
    (w : Aperiodic ((block P R Q f).pow n) ∨ Aperiodic ((block Q (Mat.id e) Q f).pow n)) :
    PairedProduct ((block P R Q f).pow n) ((block Q (Mat.id e) Q f).pow n)
      (liftR R f) ((liftS Q S f k).thenM ((block P R Q f).pow (n-k))) 1 := by
  have dv : f+1 ∣ n := w.elim (fun x => clear_dvd hn x) (fun x => clear_dvd hn x)
  exact .edge (PowerLift.power_edge (lift_se a f) (Nat.le_trans h (Nat.le_of_dvd hn dv)))

theorem passes (a : SE P Q R S k) (h : k ≤ f+1) :
    alignedTest (block P R Q f) (block Q (Mat.id e) Q f) = true :=
  (alignedTest_iff.trans single_witness).mpr
    ⟨_,_,_,lift_se a f,fun _ hn w => (single_edge a h hn w).forget⟩

/-- Attach a cycle of length at least the lag. Every clearing
power comparison then admits a single elementary edge. Time one
still detects the original prescribed action. -/
theorem criterion (p : Primitive P) (q : Primitive Q) (v : Data P Q)
    (h : v.k+v.l ≤ f+1) :
    let A := block P v.P Q f
    let B := block Q (Mat.id e) Q f
    Ordinary A B ∧ routeTest A B = true ∧ alignedTest A B = true ∧
      (Strong A B ↔ ∃ F : BlockIso P Q, canonical F = v.iso.act) ∧
      (RawMatrixDecision.SSE (mult A) (mult B) ↔ Compatible v.iso) := by
  have u := connector_tail_decision p q v (fed (f:=f) q) cycle_recurrent (zero e (f+1))
  exact ⟨u.1,routeTest_iff.mpr (Ordinary.routes u.1),passes v.h h,u.2⟩

#print axioms single_edge
#print axioms criterion
end Tail
end SFTDimension.Shear
