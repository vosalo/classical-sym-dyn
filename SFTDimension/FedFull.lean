import SFTDimension.FedMod
import SFTDimension.FedCriterion
import SFTDimension.FedNormalize

namespace SFTDimension.CycleFire
open Bridge Bipartite MissingPeriod

variable {d e r f n m a : Nat} {P : Mat d d} {Q : Mat r r} {G : Mat f f} {H : Mat e e}
 {X : Mat d e} {Y : Mat r f}

theorem scalar_all {D : Mat 1 1} (ha : 0 < a) (hm : 0 < m)
    (u : Product (scalar a) (scalar a) D) :
    ∃ b ∈ scalarList a (a^m-1), mult D 0 0 % (a^m-1) = b % (a^m-1) := by
  by_cases h : a = 1
  · subst a
    obtain ⟨k,g⟩ := scalar_dvd u
    rw [Nat.one_pow,Nat.dvd_one] at g
    exact ⟨1,by simp [scalarList],by rw [g]⟩
  apply scalar_cover ha _ u
  cases m
  · contradiction
  rename_i t
  rw [Nat.pow_succ]
  have := Nat.le_mul_of_pos_left a (show 0 < a^t from Nat.pow_pos ha)
  omega

def scalarTest (a m : Nat) (X : Mat 1 e) (H : Mat e e) (Y : Mat 1 f) (G : Mat f f) :=
  (alignments H G).any fun E => (scalarList a (a^m-1)).any fun b =>
    sameTest (scalar a) G (X.thenM E) ((scalar b).thenM Y)

theorem scalar_decision {X : Mat 1 e} {Y : Mat 1 f} (ha : 0 < a)
    (he : 0 < e) (hf : 0 < f) (hn : 0 < n) (hm : 0 < m)
    (hc : H.pow n = Mat.id e) (gc : G.pow m = Mat.id f)
    (u : Fed (scalar a) X H) (v : Fed (scalar a) Y G) :
    scalarTest a m X H Y G = true ↔ Strong (upper (scalar a) X H) (upper (scalar a) Y G) := by
  have p := scalar_primitive ha
  rw [fed_iff p p he hf hn hm hc gc u v]
  simp only [scalarTest,List.any_eq_true,sameTest_iff]
  constructor
  · rintro ⟨E,t,b,w,s⟩
    exact ⟨E,t,_,scalar_sound ha w,s⟩
  · rintro ⟨E,t,D,h,s⟩
    obtain ⟨b,w,g⟩ := scalar_all ha hm h
    rw [scalar_read D] at s
    exact ⟨E,t,b,w,s.trans (scalar_same Y gc g)⟩

def fullTest (a m : Nat) (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f) :=
  match normal P a, normal Q a with
  | some D, some V => scalarTest a m (D.thenM X) H (V.thenM Y) G
  | _, _ => false

theorem full_decision (p : Primitive P) (q : Primitive Q)
    (he : 0 < e) (hf : 0 < f) (hn : 0 < n) (hm : 0 < m)
    (hc : H.pow n = Mat.id e) (gc : G.pow m = Mat.id f)
    (u : Fed P X H) (v : Fed Q Y G)
    (ha : 0 < a) (h : Strong (scalar a) P ∨ Strong (scalar a) Q) :
    fullTest a m P X H Q Y G = true ↔ Topology.Conjugate (upper P X H) (upper Q Y G) := by
  rw [AllSFT.conjugate_iff]
  have necessary (s : Strong (upper P X H) (upper Q Y G)) :
      (normal P a).isSome ∧ (normal Q a).isSome := by
    obtain ⟨_,_,_,pd,_⟩ := fed_necessary he hf hn hm hc gc u v s
    rw [normal_iff p ha,normal_iff q ha]
    exact h.elim (fun t => ⟨t,t.trans pd.strong⟩) (fun t => ⟨t.trans pd.strong.symm,t⟩)
  unfold fullTest
  cases s : normal P a with
  | none => exact iff_of_false (by simp) (fun e => by have := (necessary e).1; simp [s] at this)
  | some D =>
    cases t : normal Q a with
    | none => exact iff_of_false (by simp) (fun e => by have := (necessary e).2; simp [t] at this)
    | some V =>
      have x := normal_sound s
      have y := normal_sound t
      have l := BridgeProducts.left x X H
      have r := BridgeProducts.left y Y G
      exact (scalar_decision ha he hf hn hm hc gc (u.pull (scalar_primitive ha) x)
        (v.pull (scalar_primitive ha) y)).trans
        ⟨fun z => l.symm.trans (z.trans r),fun z => l.trans (z.trans r.symm)⟩

def IsFull (P : Mat d d) := ∃ a, 0 < a ∧ Strong (scalar a) P

def fullGuard (P : Mat d d) :=
  decide (0 < trace P) && (normal P (trace P)).isSome

theorem fullGuard_iff (p : Primitive P) : fullGuard P = true ↔ IsFull P := by
  rw [fullGuard,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨_,ha,(normal_iff p ha).mp h⟩
  · rintro ⟨a,ha,h⟩
    rw [scalar_trace h]
    exact ⟨ha,(normal_iff p ha).mpr h⟩

#print axioms full_decision
end SFTDimension.CycleFire
