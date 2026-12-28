import SFTDimension.WatchJoint
import SFTDimension.WatchCut

namespace SFTDimension.Shear.Watch
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open MultiBridgeImage Bipartite PreparedActualExistence PeriodicAction PlaqueAction
variable {d e r f n : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f} {A : Mat d d} {B : Mat e e}

structure Criterion (A : Mat d d) (B : Mat e e) (n : Nat) where
  obs : Observation A B
  pos : 0 < n
  left : Wait (A.pow n)
  right : Wait (B.pow n)
  forced : ∀ t : Data A B, OK obs.flags (Transport.ofData t)
  exactTest : ∀ u h, Attains A B u.R ↔ obs.test u h = true ∧ Attains (A.pow n) (B.pow n) u.R

namespace Criterion
variable (c : Criterion A B n)

def run := joint c.obs n

theorem run_iff : c.run = true ↔ Strong A B := by
  constructor
  · intro h
    obtain ⟨u,i,g⟩ := sound c.obs c.right h
    obtain ⟨_,_,p,_⟩ := ((c.exactTest u i).mpr g).2
    exact p.strong
  · exact complete c.obs c.pos c.left c.right c.forced (fun u i a => ((c.exactTest u i).mp a).1)

def marked (t : Data A B) :=
  c.obs.test _ (c.forced t) && dagMarked (returnData t c.pos)

theorem marked_iff (t : Data A B) :
    c.marked t = true ↔ ∃ F : BlockIso A B, canonical F = t.iso.act := by
  rw [marked,Bool.and_eq_true,dagMarked_iff c.left c.right,realizes_iff_path,
    ←attain_path (V:=t.iso.act) (map_rep t.P t.h.forward t.k) t.h.forward]
  exact (c.exactTest _ (c.forced t)).symm

theorem recurrent {M : Mat d d} (hn : 0 < n) (w : Wait (M.pow n)) : ∀ i, Reach M i i := by
  intro i
  obtain ⟨t,h⟩ := w i
  have a := h (t+1) (by omega)
  rw [CycleFire.pow_mul] at a
  exact positive_power_reach (Nat.mul_pos (Nat.succ_pos _) hn) a

def base (l : Layers A n) (x : Wait (A.pow n)) (y : Wait (B.pow n)) : Criterion A B n where
  obs := {
    flags := []
    good := by simp [GoodList]
    K := Unit
    states := [()]
    key := fun _ _ => ()
    test := fun _ _ => true
    mem := by simp
    respects := by intros; rfl
    same := by intros; rfl
    pre := by intros; rfl }
  pos := l.pos
  left := x
  right := y
  forced _ := by simp [OK,Across,Back]
  exactTest u _ := by
    exact ⟨fun a => ⟨rfl,signed_power l.pos a⟩,fun a => signed_clock l (recurrent l.pos y) u a.2⟩

end Criterion
theorem Criterion.force_integral (s : Criterion H G n) (v : Arrow H G)
    {D : Mat e f} {E : Mat f e} (a : v.R = integral D) (b : v.S = integral E) :
    OK s.obs.flags v := by
  have se : SE H G D E (v.k+v.l) := integral_iff.mp (by rw [←a,←b]; exact v.se)
  have z := s.forced ⟨D,E,v.k,v.l,se⟩
  unfold OK; rw [a,b]; exact z

theorem Criterion.force_pair (s : Criterion H G n) (t : Data (upper P X H) (upper Q Y G))
    (a : ∃ D T E F U J, t.P = upper (D : Mat d r) T (E : Mat e f) ∧
        t.Q = upper (F : Mat r d) U (J : Mat f e)) :
    OK (nest d r s.obs.flags) (Transport.ofData t) := by
  obtain ⟨D,T,E,F,V,J,c,z⟩ := a
  have h : Preserves (Transport.ofData t) :=
    ⟨by change Tri (integral t.P); rw [c]; exact tri_upper _ _ _,
     by change Tri (integral t.Q); rw [z]; exact tri_upper _ _ _⟩
  apply OK.combine h
  apply s.force_integral h.sink (D:=E) (E:=J)
  · change dst (integral t.P) = _; rw [c,dst_upper]
  · change dst (integral t.Q) = _; rw [z,dst_upper]

def observeCut (s : Observation H G) (p : Primitive P) (q : Primitive Q)
    (X : Mat d e) (Y : Mat r f)
    : Observation (upper P X H) (upper Q Y G) where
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
    · apply pre_eq s _ _ _ _ _ _ ha.inner hb.inner hu.inner hv.inner hw.inner hz.inner _ _ z
      · exact (Preserves.sink_comp (ha.outer.comp hb.outer.flip) hu.outer).trans
          (by rw [ha.outer.sink_comp hb.outer.flip]; rfl)
      · exact (Preserves.sink_comp (ha.outer.comp hb.outer.flip) hv.outer).trans
          (by rw [ha.outer.sink_comp hb.outer.flip]; rfl)

def Criterion.extend (s : Criterion H G n) (p : Primitive P) (q : Primitive Q)
    (x : Rooted P X H) (y : Rooted Q Y G) :
    Criterion (upper P X H) (upper Q Y G) n where
  obs := observeCut s.obs p q X Y
  pos := s.pos
  left := wait_root s.pos p X s.left
  right := wait_root s.pos q Y s.right
  forced t := s.force_pair t (rooted_auto p q x y (recurrent s.pos s.right) (recurrent s.pos s.left) t.h)
  exactTest u h := by
    have hg := recurrent s.pos s.right
    have hh := recurrent s.pos s.left
    have tr : OK (nest d r s.obs.flags) u := h
    have a := tr.outer
    have rule : Attains (upper P X H) (upper Q Y G) u.R ↔ Attains P Q (src u.R) ∧ Attains H G (dst u.R) :=
      universal_cut_iff p q x y hg hh (L:=u.R) a.1 u.se.forward
    change Attains (upper P X H) (upper Q Y G) u.R ↔
      (a.source.passes p q && s.obs.test _ tr.inner) = true ∧ _
    rw [Bool.and_eq_true,Transport.passes_iff,←eligible_iff,eligible p q]
    constructor
    · intro w
      obtain ⟨i,j⟩ := rule.mp w
      exact ⟨⟨i,((s.exactTest _ tr.inner).mp j).1⟩,signed_power s.pos w⟩
    · rintro ⟨⟨i,j⟩,v⟩
      exact rule.mpr ⟨i,(s.exactTest _ tr.inner).mpr ⟨j,powered_tail s.pos p q x y hg hh a v⟩⟩

#print axioms Criterion.extend
#print axioms Criterion.run_iff
#print axioms Criterion.marked_iff
end SFTDimension.Shear.Watch
