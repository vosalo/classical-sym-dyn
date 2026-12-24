import SFTDimension.SignedIndependence

/-!
Relative signed sign–gyration on ordered time isomorphisms.

Existence is supplied by the integral lift. The cost is independent
of both the chosen representative and the chosen factorization.
For a specified signed walk no choices are needed to compute its row.
-/
namespace SFTDimension.Signed
open Periodic PeriodicAction OrbitCount

variable {d e f k n : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}

structure Realizer (U : Iso A B) where
  R : Mat d e
  k : Nat
  w : Walk (integral A) (integral B) (integral R) k
  represents : Represents U.act R k

noncomputable def realizeIso (U : Iso A B) : Realizer U :=
  Classical.choice (by
    obtain ⟨R,k,h,⟨w⟩⟩ := lift_iso U
    exact ⟨R,k,w,h⟩)

noncomputable def chi (U : Iso A B) : Nat → Nat := (realizeIso U).w.value

theorem chi_bound (U : Iso A B) (hn : 0 < n) : chi U n < n := (realizeIso U).w.bound hn

theorem chi_read (U : Iso A B) {R : Mat d e}
    (w : Walk (integral A) (integral B) (integral R) k) (h : Represents U.act R k)
    (hn : 0 < n) : chi U n = w.value n :=
  represents_independent _ _ (realizeIso U).represents h hn

theorem chi_comp (U : Iso A B) (V : Iso B C) (hn : 0 < n) :
    chi (U.thenIso V) n = (chi U n + chi V n) % n := by
  let p := realizeIso U
  let q := realizeIso V
  have h : Represents (U.thenIso V).act (p.R.thenM q.R) (p.k+q.k) :=
    p.represents.comp q.represents
  rw [chi_read (U.thenIso V) (R:=p.R.thenM q.R) (p.w.comp q.w) h hn,Walk.value]
  rfl

theorem chi_ext (U V : Iso A B) (h : U.act = V.act) (hn : 0 < n) :
    chi U n = chi V n := by
  have p := (realizeIso V).represents
  rw [← h] at p
  exact chi_read U (realizeIso V).w p hn

theorem chi_identity (A : Mat d d) (hn : 0 < n) : chi (Iso.ident A) n = 0 :=
  chi_read _ (R:=Mat.id _) (.nil _) (fun _ _ => rfl) hn

theorem chi_sub (U V : Iso A A) (hn : 0 < n) :
    chi (remove U V) n = (chi U n + n - chi V n) % n := by
  have he : ((remove U V).thenIso V).act = U.act := funext (fun x => V.right (U.act x))
  have h := chi_ext _ _ he hn
  rw [chi_comp _ _ hn] at h
  have ha := chi_bound (remove U V) hn
  have hb := chi_bound V hn
  by_cases small : chi (remove U V) n + chi V n < n
  · rw [Nat.mod_eq_of_lt small] at h
    rw [← h,show ∀ x y : Nat, x+y+n-y = x+n by intros; omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt ha]
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small),Nat.mod_eq_of_lt (by omega)] at h
  rw [show chi U n + n - chi V n = chi (remove U V) n by omega,Nat.mod_eq_of_lt ha]

noncomputable def characters (A : Mat d d) : Characters A where
  val := chi
  bound U _ h := chi_bound U (by omega)
  sub U V _ h := chi_sub U V (by omega)

theorem readout (U : Iso A B) (F : BlockIso A B) (p : Traversal A B U.act F)
    (hn : 0 < n) : sg (action F) n = chi U n := by
  obtain ⟨R,k,w,h,eq⟩ := traversal p
  exact (eq n hn).symm.trans (chi_read U w h hn).symm

theorem necessity (A : Mat d d) (B : Mat e e) :
    Decision.Necessity (count A) (chi (A:=A) (B:=B)) :=
  PeriodicAction.necessity (fun U F p _ hn => readout U F p (by omega))

theorem factorization (A : Mat d d) : Factorization (count A) (characters A) :=
  necessity A A

theorem row_matches (U : Iso A B) {R : Mat d e}
    (w : Walk (integral A) (integral B) (integral R) k) (h : Represents U.act R k) :
    (table A []).Matches (count A) (w.row (table A []).N) (chi U) := by
  intro i hi lo _
  rw [w.row_spec hi lo,chi_read U w h (by omega)]

theorem path_passes (U : Iso A B) {R : Mat d e}
    (w : Walk (integral A) (integral B) (integral R) k) (h : Represents U.act R k)
    (p : Path A B U.act) : passes w = true :=
  Decision.Table.test_of_feasible (stored []) (row_matches U w h)
    (Decision.feasible_of_match (necessity A B U p))

theorem passes_iff (U : Iso A B) {R : Mat d e}
    (w : Walk (integral A) (integral B) (integral R) k) (h : Represents U.act R k)
    (ha : Primitive A) (hd : 1 < d) :
    passes w = true ↔ Feasible (count A) (chi U) :=
  ⟨Decision.Table.feasible_of_test (stored []) (tail ha hd []) (row_matches U w h),
    Decision.Table.test_of_feasible (stored []) (row_matches U w h)⟩

theorem reject (ha : Primitive A) (hb : Primitive B) (rows : List (List Nat))
    (cover : (table A rows).Covers (count A) (chi (A:=A) (B:=B)))
    (test : (table A rows).accept = false) : ¬ Topology.Conjugate A B :=
  fun p => Decision.Table.reject (stored rows) cover (necessity A B) test
    ((Williams.conjugate_iff ha hb).mp p)

end SFTDimension.Signed
