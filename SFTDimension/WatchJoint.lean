import SFTDimension.WatchDecode
import SFTDimension.WatchClock

namespace SFTDimension.Shear.Watch
open Signed Signed.Effective Bridge FlagTriangle BridgeEnds BridgeTransport MultiBridgeImage
variable {d e n : Nat} {A : Mat d d} {B : Mat e e}

theorem pre_eq (s : Observation A B)
    (a b u v w z : Arrow A B) (ha : OK s.flags a) (hb : OK s.flags b) (hu hv hw hz)
    (e : w = (a.comp b.flip).comp u) (k : z = (a.comp b.flip).comp v)
    (same : s.key u hu = s.key v hv) :
    s.key w hw = s.key z hz := by
  subst w z
  exact s.pre a b u v ha hb hu hv hw hz same

def lift (s : Observation A B) (n : Nat) : Observation (Twin A n) (Twin B n) where
  flags := constraints A B s.flags
  good := good s.good n
  K := s.K
  states := s.states
  key _ h := s.key _ (flags h)
  test _ h := s.test _ (flags h)
  mem _ h := s.mem _ (flags h)
  respects _ _ h g eq := s.respects _ _ (flags h) (flags g) eq
  same _ _ h g eq := s.same _ _ (flags h) (flags g) (nil _ _ eq)
  pre _ _ _ _ a b u v w z eq := pre_eq s _ _ _ _ _ _ (flags a) (flags b) (flags u) (flags v)
    (flags w) (flags z) (triple _ _ _ _) (triple _ _ _ _) eq

def together (s : Observation A B) (t : Panel A B) : Observation A B where
  flags := s.flags ++ t.flags
  good i h := (List.mem_append.mp h).elim (s.good i) (t.good i)
  K := s.K × t.K
  states := s.states.flatMap fun i => t.states.map (i,·)
  key u h := (s.key u (OK.concat.mp h).1,t.key u (OK.concat.mp h).2)
  test u h := s.test u (OK.concat.mp h).1 && t.test u (OK.concat.mp h).2
  mem u h := List.mem_flatMap.mpr ⟨_,s.mem u _,List.mem_map.mpr ⟨_,t.mem u _,rfl⟩⟩
  respects u v h g eq := by
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    rw [s.respects _ _ _ _ a,t.respects _ _ _ _ b]
  same u v h g eq := Prod.ext (s.same _ _ _ _ eq) (t.same _ _ _ _ eq)
  pre a b u v i j k l w z eq := by
    obtain ⟨p,q⟩ := Prod.mk.inj eq
    exact Prod.ext (s.pre _ _ _ _ (OK.concat.mp i).1 (OK.concat.mp j).1 _ _ _ _ p)
      (t.pre _ _ _ _ (OK.concat.mp i).2 (OK.concat.mp j).2 _ _ _ _ q)

def joint (s : Observation A B) (n : Nat) : Bool :=
  (menus (d+d) (Twin A n) (Twin B n)).any fun t => (together (lift s n) t).run

theorem down (y : Wait (B.pow n)) (u : Pairing A B n) (h : OK (graphFlags A B) u)
    (a : Attains (Twin A n) (Twin B n) u.R) :
    Attains (A.pow n) (B.pow n) (decode u h).R := by
  have p := projection h
  obtain ⟨k,R,r,w⟩ := a.2
  have eq : advanced u.R (B.pow n) (zero e e) (B.pow n) k = integral R := ZMat.ext (funext w)
  obtain ⟨D,T,E,rfl,_,v⟩ := restrict_exact (twice_wait y) u p k eq r
  have g := (parts p.1 (B.pow n) (zero e e) (B.pow n) k).2.2
  rw [eq,dst_upper] at g
  exact Attains.early p.sink.se.forward k ((Attains.of_product v).cast g)

theorem sound (s : Observation A B) (y : Wait (B.pow n)) (h : joint s n = true) :
    ∃ (v : Arrow A B) (f : OK s.flags v), s.test v f = true ∧ Attains (A.pow n) (B.pow n) v.R := by
  obtain ⟨t,_,g⟩ := List.any_eq_true.mp h
  obtain ⟨u,i,j⟩ := (together (lift s n) t).run_iff.mp g
  have e : OK (constraints A B s.flags) u ∧ OK t.flags u := OK.concat.mp i
  have a := (Bool.and_eq_true _ _).mp j
  exact ⟨_,flags e.1,a.1,down y u (OK.concat.mp e.1).1 ((t.correct u e.2).mp a.2)⟩

theorem complete (s : Observation A B) (hn : 0 < n) (x : Wait (A.pow n)) (y : Wait (B.pow n))
    (ok : ∀ v : Data A B, OK s.flags (Transport.ofData v))
    (yes : ∀ u h, Attains A B u.R → s.test u h = true)
    (a : Strong A B) : joint s n = true := by
  obtain ⟨R,f⟩ := a.product
  obtain ⟨S,k,b⟩ := BridgeProducts.shift_equivalence f
  let V : Data A B := ⟨_,_,(k+1)*n,0,Wheel.pad hn b⟩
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
      exact (ok V).1
    · change Back _ (dst (integral (doubleMap (Wheel.extendReverse A S k n))))
      rw [←zdouble_integral,zlast_double]
      exact (ok V).2
  refine List.any_eq_true.mpr ⟨t,m,(together (lift s n) t).run_iff.mpr ⟨u,OK.concat.mpr ⟨i,w⟩,?_⟩⟩
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨yes _ (flags i) ?_,(t.correct u w).mpr (Attains.of_product (product_diag (power_product hn f) (power_product hn f)))⟩
  change Attains _ _ (dst (integral (doubleMap R)))
  rw [←zdouble_integral,zlast_double]
  exact Attains.of_product f

#print axioms sound
#print axioms complete
end SFTDimension.Shear.Watch
