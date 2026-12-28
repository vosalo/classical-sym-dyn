import SFTDimension.WatchFinal

/-! A finite disjunction of partial tests can decide without a single
alignment that is forced on all maps. Different tests may use different
clearing exponents. -/
namespace SFTDimension.Shear.Recur
open Signed Signed.Effective Bridge FlagTriangle BridgeEnds BridgeTransport MultiBridgeImage Watch
variable {d e n : Nat} {A : Mat d d} {B : Mat e e}

structure Sheet (A : Mat d d) (B : Mat e e) where
  obs : Observation A B
  n : Nat
  pos : 0 < n
  left : Wait (A.pow n)
  right : Wait (B.pow n)
  exactTest : ∀ u h, Attains A B u.R ↔ obs.test u h = true ∧ Attains (A.pow n) (B.pow n) u.R

def Covered (l : List (Sheet A B)) :=
  ∀ v : Data A B, ∃ s ∈ l, OK s.obs.flags (Transport.ofData v)

def Sheet.run (s : Sheet A B) := Watch.joint s.obs s.n

theorem Sheet.sound (s : Sheet A B) (h : s.run = true) : Strong A B := by
  obtain ⟨u,i,g⟩ := Watch.sound s.obs s.right h
  obtain ⟨_,_,p,_⟩ := ((s.exactTest u i).mpr g).2
  exact p.strong

private theorem after_power {J : ZMat d d} {K : ZMat e e} {R : ZMat d e}
    (h : (J.mul R).mul K = J.mul R) (g : Good (integral B) K) (n : Nat) :
    (J.mul (R.mul (integral (B.pow n)))).mul K = J.mul (R.mul (integral (B.pow n))) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let T := J.mul (R.mul (integral (B.pow n)))
    change (T.mul (integral B)).mul K = T.mul (integral B)
    have i : T.mul K = T := ih
    rw [←i]
    exact congrArg (fun M => T.mul M) g.2

theorem Sheet.complete (c : Sheet A B) {R : Mat d e} {S : Mat e d}
    {k : Nat} (b : SE A B R S k) (f : Product A B R)
    (ok : Across c.obs.flags (integral R) ∧ Back c.obs.flags (integral S)) :
    c.run = true := by
  let s := c.obs
  let n := c.n
  have hn := c.pos
  have x := c.left
  have y := c.right
  let U : Data (Twin A n) (Twin B n) :=
    ⟨_,_,k+1,0,diag_se (se_power (Wheel.pad hn b)) (se_power (Wheel.pad hn b))⟩
  obtain ⟨t,m,w⟩ := menus_cover (twice_wait x) (twice_wait y) _ (Nat.le_refl _) U
  let u := Transport.ofData U
  have e : OK (graphFlags A B) u :=
    ⟨(Shear.graph_across _ _ _).mpr ⟨R,rfl,b.forward⟩,
      (Shear.graph_back _ _ _).mpr ⟨_,rfl,(Wheel.pad hn b).backward⟩⟩
  have i : OK (constraints A B s.flags) u := by
    apply OK.concat.mpr
    refine ⟨e,(nest_across _ _).mpr ⟨(projection e).1,?_⟩,(nest_back _ _).mpr ⟨(projection e).2,?_⟩⟩
    · change Across _ (dst (integral (doubleMap R)))
      rw [←zdouble_integral,zlast_double]
      exact ok.1
    · change Back _ (dst (integral (doubleMap (Wheel.extendReverse A S k n))))
      rw [←zdouble_integral,zlast_double]
      exact fun i j => after_power (ok.2 i j) (s.good i j).1 _
  refine List.any_eq_true.mpr ⟨t,m,(together (lift s n) t).run_iff.mpr ⟨u,OK.concat.mpr ⟨i,w⟩,?_⟩⟩
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(fun h => ((c.exactTest _ (flags i)).mp h).1) ?_,(t.correct u w).mpr (Attains.of_product (product_diag (power_product hn f) (power_product hn f)))⟩
  change Attains _ _ (dst (integral (doubleMap R)))
  rw [←zdouble_integral,zlast_double]
  exact Attains.of_product f

theorem run_iff {l : List (Sheet A B)} (h : Covered l) :
    l.any Sheet.run = true ↔ Strong A B := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨s,_,a⟩; exact s.sound a
  · intro a
    obtain ⟨R,f⟩ := a.product
    obtain ⟨S,k,b⟩ := BridgeProducts.shift_equivalence f
    obtain ⟨s,t,z⟩ := h ⟨R,S,k,0,b⟩
    exact ⟨s,t,s.complete b f z⟩

def Sheet.check (v : Data A B) (s : Sheet A B) :=
  if h : OK s.obs.flags (Transport.ofData v) then
    s.obs.test _ h && dagMarked (returnData v s.pos)
  else false

theorem check_iff {l : List (Sheet A B)} (h : Covered l) (v : Data A B) :
    l.any (Sheet.check v) = true ↔ Attains A B (integral v.P) := by
  rw [List.any_eq_true]
  have yes (s : Sheet A B) (i : OK s.obs.flags (Transport.ofData v)) :
      s.check v = true ↔ Attains A B (integral v.P) := by
    rw [Sheet.check,dif_pos i,Bool.and_eq_true,dagMarked_iff s.left s.right]
    exact (s.exactTest _ i).symm
  constructor
  · rintro ⟨s,_,a⟩
    by_cases i : OK s.obs.flags (Transport.ofData v)
    · exact (yes s i).mp a
    rw [Sheet.check,dif_neg i] at a
    contradiction
  · intro a
    obtain ⟨s,m,i⟩ := h v
    exact ⟨s,m,(yes s i).mpr a⟩

#print axioms run_iff
#print axioms check_iff
end SFTDimension.Shear.Recur
