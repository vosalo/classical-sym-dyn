import SFTDimension.TotalProbe

/-! Pair the finite tests on the two diagonal restrictions of a signed map. -/
namespace SFTDimension.Shear.Full
open Signed Signed.Effective Bridge FlagTriangle Components
variable {d e r f n : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}
  {L : List (ZMat d d × ZMat r r)} {M : List (ZMat e e × ZMat f f)}
  {u : Arrow (upper P X H) (upper Q Y G)}

theorem Fit.cut (h : Fit n (combined L M) u) : Preserves u := by
  obtain ⟨z,_⟩ := combined_ok.mp h.2
  exact z

theorem Fit.head (h : Fit n (combined L M) u) : Fit n L h.cut.source := by
  obtain ⟨_,a,_⟩ := combined_ok.mp h.2
  exact ⟨h.1,a⟩

theorem Fit.tail (h : Fit n (combined L M) u) : Fit n M h.cut.sink := by
  obtain ⟨_,_,b⟩ := combined_ok.mp h.2
  exact ⟨h.1,b⟩

def join (s : Probe n P Q) (t : Probe n H G) (p : Components.Irreducible P)
    (X : Mat d e) (Y : Mat r f) (hn : 0 < n) (w : Wait ((upper Q Y G).pow n)) :
    Probe n (upper P X H) (upper Q Y G) where
  flags := combined s.flags t.flags
  good := combined_good s.good t.good
  K := s.K × t.K
  states := s.states.flatMap fun a => t.states.map (a,·)
  key _ h := (s.key _ h.head,t.key _ h.tail)
  test _ h := s.test _ h.head && t.test _ h.tail
  mem _ h := List.mem_flatMap.mpr ⟨_,s.mem _ h.head,List.mem_map.mpr ⟨_,t.mem _ h.tail,rfl⟩⟩
  respects _ _ _ _ eq := by
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    rw [s.respects _ _ _ _ a,t.respects _ _ _ _ b]
  same _ _ h g eq := by
    have a := (h.cut.comp g.cut.flip).source_nil eq
    have b := (h.cut.comp g.cut.flip).sink_nil eq
    rw [h.cut.source_comp g.cut.flip] at a
    rw [h.cut.sink_comp g.cut.flip] at b
    exact Prod.ext (s.same _ _ h.head g.head a) (t.same _ _ h.tail g.tail b)
  pre _ _ _ _ ha hb hu hv hw hz eq := by
    obtain ⟨c,z⟩ := Prod.mk.inj eq
    apply Prod.ext
    · apply pre_eq s _ _ _ _ _ _ ha.head hb.head hu.head hv.head hw.head hz.head _ _ c
      · exact (Preserves.source_comp (ha.cut.comp hb.cut.flip) hu.cut).trans
          (by rw [ha.cut.source_comp hb.cut.flip]; rfl)
      · exact (Preserves.source_comp (ha.cut.comp hb.cut.flip) hv.cut).trans
          (by rw [ha.cut.source_comp hb.cut.flip]; rfl)
    · apply pre_eq t _ _ _ _ _ _ ha.tail hb.tail hu.tail hv.tail hw.tail hz.tail _ _ z
      · exact (Preserves.sink_comp (ha.cut.comp hb.cut.flip) hu.cut).trans
          (by rw [ha.cut.sink_comp hb.cut.flip]; rfl)
      · exact (Preserves.sink_comp (ha.cut.comp hb.cut.flip) hv.cut).trans
          (by rw [ha.cut.sink_comp hb.cut.flip]; rfl)
  correct _ h a := by
    rw [Bool.and_eq_true,s.correct _ h.head (power_head hn w h.cut a),
      t.correct _ h.tail (Recur.power_tail hn w h.cut a)]
    exact (signed_diagonal p (Watch.Criterion.recurrent hn w) h.cut n a).symm

#print axioms join
end SFTDimension.Shear.Full
