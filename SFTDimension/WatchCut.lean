import SFTDimension.WatchSingleton
import SFTDimension.WatchRoot
import SFTDimension.WatchClock

/-! When a primitive source feeds a graded tail, the only
additional test beyond the powered product is the primitive source action
at its true return time. The tail may have arbitrary internal order. -/
namespace SFTDimension.Shear.Watch
open Signed Bridge BridgeGrowth Bipartite Components MultiBridgeImage FlagTriangle
variable {d e r f n : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
    {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

theorem source_power (hn : 0 < n) (p : Primitive P) : Primitive (P.pow n) := by
  obtain ⟨l,hl,b⟩ := powers_positive p
  refine ⟨p.1,l,hl,fun i j => ?_⟩
  rw [CycleFire.pow_mul,←mult_cast,Int.natCast_pos]
  exact b _ (Nat.le_mul_of_pos_right _ hn) _ _

theorem powered_tail (hn : 0 < n) (p : Primitive P) (q : Primitive Q)
    (x : Rooted P X H) (y : Rooted Q Y G)
    (hg : ∀ j, Reach G j j) (hh : ∀ i, Reach H i i)
    {u : Arrow (upper P X H) (upper Q Y G)} (h : Preserves u)
    (a : Attains ((upper P X H).pow n) ((upper Q Y G).pow n) u.R) :
    Attains (H.pow n) (G.pow n) (dst u.R) := by
  obtain ⟨j,_,D,_,w,eq,_,_⟩ := powered_pair u a
  rw [power_upper,power_upper] at w
  obtain ⟨L,T,E,rfl,_,v⟩ := rooted_restrict (source_power hn p) (source_power hn q)
    (root_power hn p x) (root_power hn q y) (power_recurrent hn hg) (power_recurrent hn hh) w
  obtain ⟨_,_,s⟩ := parts h.1 Q Y G (j*n)
  unfold advanced at s
  rw [eq,dst_upper,←CycleFire.pow_mul] at s
  have t : ∀ z, dst u.R (H z) = G (dst u.R z) := h.sink.se.forward
  exact Attains.early (P:=H.pow n) (Q:=G.pow n) (commute t n) j ((Attains.of_product v).cast s)

theorem cut_iff (c : Layers H n) (p : Primitive P) (q : Primitive Q)
    (x : Rooted P X H) (y : Rooted Q Y G)
    (hg : ∀ j, Reach G j j) (hh : ∀ i, Reach H i i)
    {u : Arrow (upper P X H) (upper Q Y G)} (h : Preserves u) :
    Attains (upper P X H) (upper Q Y G) u.R ↔ Attains P Q (src u.R) ∧
      Attains ((upper P X H).pow n) ((upper Q Y G).pow n) u.R := by
  have e := universal_cut_iff p q x y hg hh (L:=u.R) h.1 u.se.forward
  constructor
  · intro a
    exact ⟨(e.mp a).1,signed_power c.pos a⟩
  · rintro ⟨s,a⟩
    exact e.mpr ⟨s,signed_clock c hg h.sink (powered_tail c.pos p q x y hg hh h a)⟩

#print axioms cut_iff
end SFTDimension.Shear.Watch
