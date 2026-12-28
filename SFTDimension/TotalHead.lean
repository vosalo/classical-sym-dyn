import SFTDimension.TotalProbe

/-! Read an irreducible pair at the period of the first graph. The maps
remain unchanged, while their aligned delays are measured in periods. -/
namespace SFTDimension.Shear.Full
open Signed Signed.Effective Components
variable {d e n p : Nat} {A : Mat d d} {B : Mat e e}

private theorem scale_three (hp : 0 < p) {a b u : Arrow A B}
    (i : Aligned p a) (j : Aligned p b) (k : Aligned p u)
    (w : Aligned p ((a.comp b.flip).comp u)) :
    scale hp _ w = ((scale hp a i).comp (scale hp b j).flip).comp (scale hp u k) := by
  rw [scale_comp hp (i.comp j.flip) k,scale_comp hp i j.flip,scale_flip hp j]

private def liftHead (c : Layers A p) (y : ∀ i, Reach B i i) (dv : p ∣ n)
    (s : Panel (A.pow p) (B.pow p)) : Probe n A B where
  flags := s.flags
  good := by
    intro i hi
    have a := Watch.ok_power (s.good i hi).1 (n/p)
    have b := Watch.ok_power (s.good i hi).2 (n/p)
    rw [CycleFire.pow_mul,Nat.div_mul_cancel dv] at a b
    exact ⟨a,b⟩
  K := s.K
  states := s.states
  key u h := s.key (scale c.pos u (h.1.of_dvd dv)) h.2
  test u h := s.test (scale c.pos u (h.1.of_dvd dv)) h.2
  mem _ _ := s.mem _ _
  respects _ _ _ _ eq := s.respects _ _ _ _ eq
  same u v h g eq := by
    apply s.same
    have z := scale_nil c.pos ((h.1.of_dvd dv).comp (g.1.of_dvd dv).flip) eq
    rw [scale_comp c.pos (h.1.of_dvd dv) (g.1.of_dvd dv).flip,scale_flip c.pos (g.1.of_dvd dv)] at z
    exact z
  pre a b u v ha hb hu hv hw hz eq := by
    exact s.pre_eq (scale c.pos a (ha.1.of_dvd dv)) (scale c.pos b (hb.1.of_dvd dv))
      (scale c.pos u (hu.1.of_dvd dv)) (scale c.pos v (hv.1.of_dvd dv))
      (scale c.pos _ (hw.1.of_dvd dv)) (scale c.pos _ (hz.1.of_dvd dv))
      ha.2 hb.2 hu.2 hv.2 hw.2 hz.2 (scale_three _ _ _ _ _) (scale_three _ _ _ _ _) eq
  correct u h _ := (s.correct (scale c.pos u (h.1.of_dvd dv)) h.2).trans
    (Watch.signed_clock_iff c y u)

local instance (A : Mat d d) : Decidable (Components.Irreducible A) := by
  unfold Components.Irreducible
  infer_instance

def heads (n : Nat) (A : Mat d d) (B : Mat e e) : List (Probe n A B) :=
  if p : Components.Irreducible A then
    if y : ∀ i, Reach B i i then
      if dv : (Combine.cyclic p).period ∣ n then
        let c := Recur.clock (Combine.cyclic p)
        (Shear.menus d (A.pow (Combine.cyclic p).period) (B.pow (Combine.cyclic p).period)).map
          (liftHead c y dv)
      else []
    else []
  else []

theorem heads_cover (p : Components.Irreducible A) (q : Components.Irreducible B)
    (x : Wait (A.pow n)) : Covers (heads n A B) := by
  intro v lag
  obtain ⟨dv,a,b⟩ := period_data p q x v
  let k := (Combine.cyclic p).period
  have t : k ∣ v.k+v.l := Nat.dvd_trans dv lag
  have h : SE A B v.P v.Q ((v.k+v.l)/k*k) := by
    rw [Nat.div_mul_cancel t]; exact v.h
  let w : Data (A.pow k) (B.pow k) := ⟨v.P,v.Q,(v.k+v.l)/k,0,se_power h⟩
  obtain ⟨s,m,g⟩ := Shear.menus_cover a b d (Nat.le_refl _) w
  have y (i) := q.2 i i
  rw [heads,dif_pos p,dif_pos y,dif_pos dv]
  exact ⟨_,List.mem_map.mpr ⟨s,m,rfl⟩,g⟩

#print axioms heads_cover
end SFTDimension.Shear.Full
