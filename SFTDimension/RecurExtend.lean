import SFTDimension.RecurChange
import SFTDimension.RecurCut
import SFTDimension.RecurShape

namespace SFTDimension.Shear.Recur
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
variable {d e r f m n : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

def moreObs (s : Observation H G) (p : Primitive P) (q : Primitive Q) (X : Mat d e)
    (Y : Mat r f) : Observation (upper P X H) (upper Q Y G) where
  flags := fork X H Y G s.flags
  good := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|a
    · exact ⟨good_proj fan_cl,good_proj fan_cl⟩
    · exact nest_good P X Q Y s.good j a
  K := Readout × s.K
  states := (readouts P).flatMap fun a => s.states.map (a,·)
  key _ h := (readout p q h.whole.source,s.key _ h.rest)
  test _ h := h.whole.source.passes p q && s.test _ h.rest
  mem u h := List.mem_flatMap.mpr ⟨_,readout_mem p q _,List.mem_map.mpr ⟨_,s.mem _ h.rest,rfl⟩⟩
  respects u v h g eq := by
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    rw [readout_passes p q a,s.respects _ _ _ _ b]
  same u v h g eq := by
    have a := (h.whole.comp g.whole.flip).source_nil eq
    have b := (h.whole.comp g.whole.flip).sink_nil eq
    rw [h.whole.source_comp g.whole.flip] at a
    rw [h.whole.sink_comp g.whole.flip] at b
    exact Prod.ext (readout_same p q a) (s.same _ _ h.rest g.rest b)
  pre a b u v ha hb hu hv hw hz eq := by
    obtain ⟨c,z⟩ := Prod.mk.inj eq
    apply Prod.ext
    · change readout p q ((ha.whole.comp hb.whole.flip).comp hu.whole).source =
        readout p q ((ha.whole.comp hb.whole.flip).comp hv.whole).source
      rw [Preserves.source_comp (ha.whole.comp hb.whole.flip) hu.whole,Preserves.source_comp (ha.whole.comp hb.whole.flip) hv.whole]
      exact readout_pre p q _ c
    · apply Watch.pre_eq s _ _ _ _ _ _ ha.rest hb.rest hu.rest hv.rest hw.rest hz.rest _ _ z
      · exact (Preserves.sink_comp (ha.whole.comp hb.whole.flip) hu.whole).trans
          (by rw [ha.whole.sink_comp hb.whole.flip]; rfl)
      · exact (Preserves.sink_comp (ha.whole.comp hb.whole.flip) hv.whole).trans
          (by rw [ha.whole.sink_comp hb.whole.flip]; rfl)

def Sheet.more (s : Sheet H G) (p : Primitive P) (q : Primitive Q)
    (X : Mat d e) (Y : Mat r f) : Sheet (upper P X H) (upper Q Y G) where
  obs := moreObs s.obs p q X Y
  n := s.n
  pos := s.pos
  left := Watch.wait_root s.pos p X s.left
  right := Watch.wait_root s.pos q Y s.right
  exactTest u h := by
    have w := Watch.wait_root s.pos q Y s.right
    have ok : OK (fork X H Y G s.obs.flags) u := h
    have z := fork_iff p q (Watch.Criterion.recurrent s.pos w) ok.whole
      (ok.1 _ List.mem_cons_self) (ok.2 _ List.mem_cons_self)
    change Attains _ _ u.R ↔
      (ok.whole.source.passes p q && s.obs.test _ ok.rest) = true ∧ _
    rw [Bool.and_eq_true,Transport.passes_iff,←eligible_iff,eligible p q]
    constructor
    · intro a
      obtain ⟨i,j⟩ := z.mp a
      exact ⟨⟨i,((s.exactTest _ ok.rest).mp j).1⟩,Watch.signed_power s.pos a⟩
    · rintro ⟨⟨i,j⟩,v⟩
      exact z.mpr ⟨i,(s.exactTest _ ok.rest).mpr ⟨j,power_tail s.pos w ok.whole v⟩⟩

theorem covered_cut {l : List (Sheet H G)} (hl : Covered l) (p : Primitive P) (q : Primitive Q)
    (v : Data (upper P X H) (upper Q Y G))
    (c : Carries (down d e) (down r f) v.P) (z : Carries (down r f) (down d e) v.Q) :
    ∃ s ∈ l.map (fun k => k.more p q X Y), OK s.obs.flags (Transport.ofData v) := by
  obtain ⟨D,T,E,F,U,J,a,b,_,g⟩ := aligned_parts v.h c z
  obtain ⟨s,m,t⟩ := hl ⟨E,J,v.k,v.l,g⟩
  refine ⟨_,List.mem_map.mpr ⟨s,m,rfl⟩,?_⟩
  have h : Preserves (Transport.ofData v) :=
    ⟨by change Tri (integral v.P); rw [a]; exact tri_upper _ _ _,
     by change Tri (integral v.Q); rw [b]; exact tri_upper _ _ _⟩
  have part : OK s.obs.flags h.sink := by
    change Across s.obs.flags (dst (integral v.P)) ∧ Back s.obs.flags (dst (integral v.Q))
    rw [a,b,dst_upper,dst_upper]; exact t
  have rest := OK.combine h part
  constructor
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|k
    · exact keeps_nat.mpr (fan_carries p v.h z)
    · exact rest.1 _ k
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|k
    · exact keeps_nat.mpr (fan_carries q v.h.flip c)
    · exact rest.2 _ k

end SFTDimension.Shear.Recur
