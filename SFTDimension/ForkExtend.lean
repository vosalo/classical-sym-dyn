import SFTDimension.ForkCut
namespace SFTDimension.Shear
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
variable {d e r f m : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

variable {L : List (ZMat e e × ZMat f f)} {u v : Arrow (upper P X H) (upper Q Y G)}

def fork (X : Mat d e) (H : Mat e e) (Y : Mat r f) (G : Mat f f)
    (L : List (ZMat e e × ZMat f f)) :=
  (proj (fan X H),proj (fan Y G)) :: nest d r L

theorem OK.strip (h : OK (fork X H Y G L) u) : OK (nest d r L) u :=
  ⟨fun i j => h.1 i (List.mem_cons_of_mem _ j),fun i j => h.2 i (List.mem_cons_of_mem _ j)⟩

theorem OK.whole (h : OK (fork X H Y G L) u) : Preserves u := h.strip.outer

theorem OK.rest (h : OK (fork X H Y G L) u) : OK L h.whole.sink := h.strip.inner

theorem OK.rule (h : OK (fork X H Y G L) u) (p : Primitive P) (q : Primitive Q)
    (w : Wait (upper Q Y G)) :
    Attains (upper P X H) (upper Q Y G) u.R ↔ Attains P Q (src u.R) ∧ Attains H G (dst u.R) :=
  fork_iff p q w h.whole (h.1 _ List.mem_cons_self) (h.2 _ List.mem_cons_self)

theorem Panel.pre_eq (s : Panel H G)
    (a b u v w z : Arrow H G) (ha : OK s.flags a) (hb : OK s.flags b) (hu hv hw hz)
    (e : w = (a.comp b.flip).comp u) (k : z = (a.comp b.flip).comp v)
    (same : s.key u hu = s.key v hv) :
    s.key w hw = s.key z hz := by
  subst w z
  exact s.pre a b u v ha hb hu hv hw hz same

def Panel.more (s : Panel H G) (p : Primitive P) (q : Primitive Q) (X : Mat d e)
    (Y : Mat r f) (w : Wait (upper Q Y G)) : Panel (upper P X H) (upper Q Y G) where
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
    · apply s.pre_eq _ _ _ _ _ _ ha.rest hb.rest hu.rest hv.rest hw.rest hz.rest _ _ z
      · exact (Preserves.sink_comp (ha.whole.comp hb.whole.flip) hu.whole).trans
          (by rw [ha.whole.sink_comp hb.whole.flip]; rfl)
      · exact (Preserves.sink_comp (ha.whole.comp hb.whole.flip) hv.whole).trans
          (by rw [ha.whole.sink_comp hb.whole.flip]; rfl)
  correct u h := by
    rw [Bool.and_eq_true,Transport.passes_iff,←eligible_iff,eligible p q,s.correct,h.rule p q w]
    rfl


def Covered (l : List (Panel H G)) := ∀ v : Data H G, ∃ s ∈ l, OK s.flags (Transport.ofData v)

theorem covered_cut {l : List (Panel H G)} (hl : Covered l) (p : Primitive P) (q : Primitive Q)
    (w : Wait (upper Q Y G)) (v : Data (upper P X H) (upper Q Y G))
    (c : Carries (down d e) (down r f) v.P) (z : Carries (down r f) (down d e) v.Q) :
    ∃ s ∈ l.map (fun k => k.more p q X Y w), OK s.flags (Transport.ofData v) := by
  obtain ⟨D,T,E,F,U,J,a,b,_,g⟩ := aligned_parts v.h c z
  obtain ⟨s,m,t⟩ := hl ⟨E,J,v.k,v.l,g⟩
  refine ⟨_,List.mem_map.mpr ⟨s,m,rfl⟩,?_⟩
  have h : Preserves (Transport.ofData v) :=
    ⟨by change Tri (integral v.P); rw [a]; exact tri_upper _ _ _,
     by change Tri (integral v.Q); rw [b]; exact tri_upper _ _ _⟩
  have part : OK s.flags h.sink := by
    change Across s.flags (dst (integral v.P)) ∧ Back s.flags (dst (integral v.Q))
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

#print axioms Panel.more
#print axioms covered_cut
end SFTDimension.Shear
