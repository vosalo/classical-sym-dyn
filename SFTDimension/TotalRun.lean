import SFTDimension.TotalProbe

/-! The doubled presentation encodes the time-one action while the flags
need only be invariant under the chosen power. The decoded delays are
multiples of that power. -/
namespace SFTDimension.Shear.Full
open Signed Signed.Effective Bridge FlagTriangle BridgeEnds BridgeTransport MultiBridgeImage Watch
variable {d e n : Nat} {A : Mat d d} {B : Mat e e}

private theorem fit {L : List (ZMat d d × ZMat e e)} {u : Pairing A B n}
    (h : OK (constraints A B L) u) : Fit n L (decode u (OK.concat.mp h).1) :=
  ⟨⟨Nat.dvd_mul_left n u.k,Nat.dvd_mul_left n u.l⟩,Watch.flags h⟩

def Probe.lift (s : Probe n A B) : Observation (Twin A n) (Twin B n) where
  flags := constraints A B s.flags
  good i hi := by
    rcases List.mem_append.mp hi with a|a
    · exact graph_good A B n i a
    · exact nest_good (A.pow n) (zero d d) (B.pow n) (zero e e) s.good i a
  K := s.K
  states := s.states
  key _ h := s.key _ (fit h)
  test _ h := s.test _ (fit h)
  mem _ h := s.mem _ (fit h)
  respects _ _ h g eq := s.respects _ _ (fit h) (fit g) eq
  same _ _ h g eq := s.same _ _ (fit h) (fit g) (Watch.nil _ _ eq)
  pre _ _ _ _ a b u v w z eq := Full.pre_eq s _ _ _ _ _ _ (fit a) (fit b) (fit u) (fit v)
    (fit w) (fit z) (triple _ _ _ _) (triple _ _ _ _) eq

def Probe.run (s : Probe n A B) : Bool :=
  (menus (d+d) (Twin A n) (Twin B n)).any fun t => (together s.lift t).run

def decideList (l : List (Probe n A B)) : Bool := l.any Probe.run

theorem Probe.sound (s : Probe n A B) (y : Wait (B.pow n)) (h : s.run = true) :
    Strong A B := by
  obtain ⟨t,_,g⟩ := List.any_eq_true.mp h
  obtain ⟨u,i,j⟩ := (together s.lift t).run_iff.mp g
  have e : OK (constraints A B s.flags) u ∧ OK t.flags u := OK.concat.mp i
  have a := (Bool.and_eq_true _ _).mp j
  have w := Watch.down y u (OK.concat.mp e.1).1 ((t.correct u e.2).mp a.2)
  obtain ⟨_,_,p,_⟩ := ((s.correct _ (fit e.1) w).mp a.1).2
  exact p.strong

theorem list_iff {l : List (Probe n A B)} (hn : 0 < n) (x : Wait (A.pow n))
    (y : Wait (B.pow n)) (h : Covers l) : decideList l = true ↔ Strong A B := by
  rw [decideList,List.any_eq_true]
  constructor
  · rintro ⟨s,_,a⟩
    exact s.sound y a
  intro a
  obtain ⟨R,f⟩ := a.product
  obtain ⟨S,k,b⟩ := BridgeProducts.shift_equivalence f
  let V : Data A B := ⟨_,_,(k+1)*n,0,Wheel.pad hn b⟩
  obtain ⟨s,r,ok⟩ := h V (Nat.dvd_mul_left n (k+1))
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
      exact ok.2
  refine ⟨s,r,List.any_eq_true.mpr ⟨t,m,(together s.lift t).run_iff.mpr ⟨u,OK.concat.mpr ⟨i,w⟩,?_⟩⟩⟩
  have z := Attains.of_product (product_diag (power_product hn f) (power_product hn f))
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨(s.correct _ (fit i) (Watch.down y u e z)).mpr ?_,(t.correct u w).mpr z⟩
  change Attains _ _ (dst (integral (doubleMap R)))
  rw [←zdouble_integral,zlast_double]
  exact Attains.of_product f

#print axioms list_iff
end SFTDimension.Shear.Full
