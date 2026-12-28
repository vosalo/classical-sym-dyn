import SFTDimension.ShearNest
import SFTDimension.ShearRooted
import SFTDimension.ShearScheme

namespace SFTDimension.Shear
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
variable {d e r f : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

def Scheme.basic (p : Primitive P) (q : Primitive Q) : Scheme P Q where
  flags := []
  good := by simp [GoodList]
  K := Readout
  states := readouts P
  key u _ := readout p q u
  test u _ := u.passes p q
  mem _ _ := readout_mem p q _
  respects _ _ _ _ := readout_passes p q
  same _ _ _ _ := readout_same p q
  pre a b _ _ _ _ _ _ _ _ := readout_pre p q (a.comp b.flip)
  forced _ := by simp [OK,Across,Back]
  correct u _ := by rw [Transport.passes_iff,←eligible_iff,eligible p q]

variable {L : List (ZMat e e × ZMat f f)} {u v : Arrow (upper P X H) (upper Q Y G)}

theorem OK.outer (h : OK (nest d r L) u) : Preserves u :=
  ⟨((nest_across _ _).mp h.1).1,((nest_back _ _).mp h.2).1⟩

theorem OK.inner (h : OK (nest d r L) u) : OK L h.outer.sink :=
  ⟨((nest_across _ _).mp h.1).2,((nest_back _ _).mp h.2).2⟩

theorem OK.combine (h : Preserves u) (g : OK L h.sink) : OK (nest d r L) u :=
  ⟨(nest_across _ _).mpr ⟨h.1,g.1⟩,(nest_back _ _).mpr ⟨h.2,g.2⟩⟩

theorem Scheme.force_integral (s : Scheme H G) (v : Arrow H G)
    {D : Mat e f} {E : Mat f e} (a : v.R = integral D) (b : v.S = integral E) :
    OK s.flags v := by
  have se : SE H G D E (v.k+v.l) := integral_iff.mp (by rw [←a,←b]; exact v.se)
  have z := s.forced ⟨D,E,v.k,v.l,se⟩
  unfold OK; rw [a,b]; exact z

theorem Scheme.force_pair (s : Scheme H G) (t : Data (upper P X H) (upper Q Y G))
    (a : ∃ D T E F U J, t.P = upper (D : Mat d r) T (E : Mat e f) ∧
        t.Q = upper (F : Mat r d) U (J : Mat f e)) :
    OK (nest d r s.flags) (Transport.ofData t) := by
  obtain ⟨D,T,E,F,V,J,c,z⟩ := a
  have h : Preserves (Transport.ofData t) :=
    ⟨by change Tri (integral t.P); rw [c]; exact tri_upper _ _ _,
     by change Tri (integral t.Q); rw [z]; exact tri_upper _ _ _⟩
  apply OK.combine h
  apply s.force_integral h.sink (D:=E) (E:=J)
  · change dst (integral t.P) = _; rw [c,dst_upper]
  · change dst (integral t.Q) = _; rw [z,dst_upper]

theorem Scheme.pre_eq (s : Scheme H G)
    (a b u v w z : Arrow H G) (ha : OK s.flags a) (hb : OK s.flags b) (hu hv hw hz)
    (e : w = (a.comp b.flip).comp u) (k : z = (a.comp b.flip).comp v)
    (same : s.key u hu = s.key v hv) :
    s.key w hw = s.key z hz := by
  subst w z
  exact s.pre a b u v ha hb hu hv hw hz same

def Scheme.extend (s : Scheme H G) (p : Primitive P) (q : Primitive Q)
    (X : Mat d e) (Y : Mat r f)
    (tri : ∀ t : Data (upper P X H) (upper Q Y G), ∃ D T E F U J,
      t.P = upper (D : Mat d r) T (E : Mat e f) ∧ t.Q = upper (F : Mat r d) U (J : Mat f e))
    (rule : ∀ u : Arrow (upper P X H) (upper Q Y G), Preserves u →
      (Attains (upper P X H) (upper Q Y G) u.R ↔ Attains P Q (src u.R) ∧ Attains H G (dst u.R))) :
    Scheme (upper P X H) (upper Q Y G) where
  flags := nest d r s.flags
  good := nest_good P X Q Y s.good
  K := Readout × s.K
  states := (readouts P).flatMap fun a => s.states.map (a,·)
  key _ h := (readout p q h.outer.source,s.key _ h.inner)
  test _ h := h.outer.source.passes p q && s.test _ h.inner
  mem u h := List.mem_flatMap.mpr ⟨_,readout_mem p q _,List.mem_map.mpr ⟨_,s.mem _ h.inner,rfl⟩⟩
  respects u v h g eq := by
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    rw [readout_passes p q a,s.respects _ _ _ _ b]
  same u v h g eq := by
    have a := (h.outer.comp g.outer.flip).source_nil eq
    have b := (h.outer.comp g.outer.flip).sink_nil eq
    rw [h.outer.source_comp g.outer.flip] at a
    rw [h.outer.sink_comp g.outer.flip] at b
    exact Prod.ext (readout_same p q a) (s.same _ _ h.inner g.inner b)
  pre a b u v ha hb hu hv hw hz eq := by
    obtain ⟨c,z⟩ := Prod.mk.inj eq
    apply Prod.ext
    · change readout p q ((ha.outer.comp hb.outer.flip).comp hu.outer).source =
        readout p q ((ha.outer.comp hb.outer.flip).comp hv.outer).source
      rw [Preserves.source_comp (ha.outer.comp hb.outer.flip) hu.outer,Preserves.source_comp (ha.outer.comp hb.outer.flip) hv.outer]
      exact readout_pre p q _ c
    · apply s.pre_eq _ _ _ _ _ _ ha.inner hb.inner hu.inner hv.inner hw.inner hz.inner _ _ z
      · exact (Preserves.sink_comp (ha.outer.comp hb.outer.flip) hu.outer).trans
          (by rw [ha.outer.sink_comp hb.outer.flip]; rfl)
      · exact (Preserves.sink_comp (ha.outer.comp hb.outer.flip) hv.outer).trans
          (by rw [ha.outer.sink_comp hb.outer.flip]; rfl)
  forced t := s.force_pair t (tri t)
  correct u h := by
    rw [Bool.and_eq_true,Transport.passes_iff,←eligible_iff,eligible p q,s.correct,rule u h.outer]
    rfl

end SFTDimension.Shear
