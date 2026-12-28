import SFTDimension.ForkLayer
import SFTDimension.CycleCountable

namespace SFTDimension.Shear
open Bipartite Components BridgeGrowth MultiBridgeImage LocalCost
variable {d e p : Nat} {A : Mat d d} {B : Mat e e}

theorem late_origin (h : Cyclic.Irreducible A) :
    ∃ t, ∀ k ≥ t, Cyclic.Reach A h.origin h.origin (h.period*k) := by
  obtain ⟨i,hi⟩ := (h.vertex_iff _).mpr h.origin_color
  obtain ⟨t,_,g⟩ := powers_positive h.primitive
  have extend (k : Nat) (j) (r : Cyclic.Reach h.matrix i j k) :
      Cyclic.Reach A (h.vertex i) (h.vertex j) (h.period*k) := by
    induction k generalizing j with
    | zero => rw [r.eq_zero,Nat.mul_zero]; exact .zero _ _
    | succ k ih =>
      obtain ⟨w,a,b⟩ := r.split
      rw [Nat.mul_succ]
      apply (ih w a).add
      change 0 < mult h.matrix w j at b
      rw [h.entry] at b
      exact b
  exact ⟨t,fun k le => by simpa only [hi] using extend k i (g k le i i)⟩

theorem late_loop (h : Cyclic.Irreducible A) (i) :
    ∃ t, ∀ k ≥ t, Cyclic.Reach A i i (h.period*k) := by
  obtain ⟨t,g⟩ := late_origin h
  obtain ⟨n,_,x⟩ := h.2 i h.origin
  obtain ⟨m,_,y⟩ := h.2 h.origin i
  obtain ⟨r,er⟩ := h.divides (x.add y)
  refine ⟨r+t,fun k hk => ?_⟩
  have walk := (x.add (g (k-r) (by omega))).add y
  rw [Nat.add_right_comm,er,← Nat.mul_add,Nat.add_sub_of_le (by omega : r ≤ k)] at walk
  exact walk

def Clears (A : Mat d d) (p : Nat) :=
  ∀ C : Component A, (Combine.cyclic C.irreducible).period ∣ p

theorem pow_aperiodic (hp : 0 < p) : Aperiodic (A.pow p) ↔ Clears A p := by
  rw [Aperiodic,←recurrent_wait_iff]
  constructor
  · intro w C
    let h := Combine.cyclic C.irreducible
    let v := C.members.get h.origin
    have vr : Reach A v v := Component.internal (C.members.get_mem _) (C.members.get_mem _)
    obtain ⟨n,hn,g⟩ := vr.pow
    have vp : Reach (A.pow p) v v := by
      apply positive_power_reach hn
      rw [CycleFire.pow_mul]
      exact (show Cyclic.Reach A v v n from g).repeat p
    obtain ⟨t,f⟩ := w v vp
    have k (l : Nat) (u : t ≤ l) : h.period ∣ l*p := by
      have z := f l u
      rw [CycleFire.pow_mul] at z
      exact h.divides ((reach_component C h.origin h.origin _).mpr z)
    have a := k t (by omega)
    have b := k (t+1) (by omega)
    rw [Nat.succ_mul] at b
    exact (Nat.dvd_add_iff_right a).mpr b
  · intro g i hi
    obtain ⟨n,hn,z⟩ := hi.pow
    rw [CycleFire.pow_mul] at z
    have v := positive_power_reach (Nat.mul_pos hn hp) z
    let C := Component.atVertex v
    have m : i ∈ C.members := mem_vertices.mpr ⟨v,v⟩
    obtain ⟨j,hj⟩ := List.get_of_mem m
    let h := Combine.cyclic C.irreducible
    obtain ⟨t,f⟩ := late_loop h j
    obtain ⟨r,hr⟩ := g C
    have rp : 0 < r := Nat.pos_of_ne_zero (by intro a; rw [a,Nat.mul_zero] at hr; omega)
    refine ⟨t,fun k le => ?_⟩
    rw [CycleFire.pow_mul,Nat.mul_comm k,hr,Nat.mul_assoc,←hj]
    exact (reach_component C j j _).mp (f _ (Nat.le_trans le (Nat.le_mul_of_pos_left k rp)))

theorem clears_fact {m : Nat} (le : d ≤ m) : Clears A (fact m) := by
  intro C
  let h := Combine.cyclic C.irreducible
  let c : Layers C.matrix h.period := ⟨h.positive,h.color,h.small,h.advances⟩
  have b := layer_bound (fun i => C.irreducible.2 i i) h.1 c
  have s : C.members.length ≤ d := by
    obtain ⟨v,_,eq⟩ := C.spec
    rw [←eq,vertices]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  exact CycleFire.dvd_fact le _ h.positive (Nat.le_trans b s)

def atPower (A : Mat d d) (B : Mat e e) (p : Nat) :=
  goodReturn (A.pow p) (B.pow p)

theorem power_decision (hp : 0 < p) (h : Clears A p) :
    atPower A B p = true ↔ Strong (A.pow p) (B.pow p) :=
  goodReturn_iff ((pow_aperiodic hp).mpr h)

theorem necessary_power (hp : 0 < p) (h : Clears A p) (q : Strong A B) :
    atPower A B p = true := by
  obtain ⟨_,u⟩ := q.product
  exact (power_decision hp h).mpr (power_product hp u).strong

end SFTDimension.Shear
