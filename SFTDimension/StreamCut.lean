import SFTDimension.StreamAction
import SFTDimension.LayerCutWords
import SFTDimension.DelayedReplaced

/-!
A one-layer correction on the same integral free module on which the
cut is performed. No map to a postulated symbol group is required.
-/
namespace SFTDimension.Stream
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear Recut
open Lean.Grind AddCommMonoid AddCommGroup
variable {d n k : Nat} {W : Space}
open Idx

def triple (j : Fin d) : Poly.Triple (Idx d) := ⟨a,b,old j,by simp,by simp,by simp⟩

theorem run_up (j : Fin d) (p : Nat) :
    run (Poly.up (triple j) p) = E (M d) (T.power p) := by
  rw [Poly.up,run_e,letter,dif_neg (triple j).ab]
  apply auto_ext; intro x; rfl

theorem run_lo (j : Fin d) (p : Nat) :
    run (Poly.lo (triple j) p) = H (M d) (T.power p) := by
  rw [Poly.lo,run_e,letter,dif_neg (Ne.symm (triple j).ab)]
  apply auto_ext; intro x; rfl

theorem neg_e (u : Hom T T) : (E (M d) u).inv = E (M d) u.minus := by
  symm
  apply auto_ext; rintro ⟨c,i,z⟩
  rw [e_eval]
  change (c,(i + -u z,z)) = (c + -0,(i + -(u z),z + -0))
  simp [neg_zero,add_zero]

theorem neg_h (u : Hom T T) : (H (M d) u).inv = H (M d) u.minus := by
  symm
  apply auto_ext; rintro ⟨c,i,z⟩
  rw [h_eval]
  change (c,(i,z + -u i)) = (c + -0,(i + -0,z + -(u i)))
  simp [neg_zero,add_zero]

theorem run_sw (j : Fin d) : run (Poly.sw (triple j)) = s (M d) T := by
  rw [Poly.sw,run_mul,run_mul,run_inv,run_up,run_lo,neg_h]
  rfl

theorem run_l (j : Fin d) (p q : Nat) :
    run (Poly.wl (triple j) p q) = Ahat (M d) (T.power q) (T.power p) := by
  rw [Poly.wl,run_mul,run_mul,run_inv,run_sw,run_up,run_lo,neg_e]
  rfl

theorem run_r (j : Fin d) (p q : Nat) :
    run (Poly.wr (triple j) p q) = Bhat (M d) (T.power q) (T.power p) := by
  rw [Poly.wr,run_mul,run_mul,run_sw,run_lo,run_lo]
  rfl


variable {C : Hom (M d) (M d)} {x : Hom T (M d)} {y : Hom (M d) T} {f : Hom T T}
    {π : Nat → Hom (Board d) W} {u v : Word d}

/-- A common physical source for all choices of the phase. The choices
come from the concrete integral cyclic quotient. At the selected phase
the two precomposed maps differ by a product of deep transvections. -/
theorem correct (j : Fin d) (hn : 0 < n) (hk : n+1 ≤ k)
    (hu : Delayed k (run u).f) (hv : Delayed k (run v).f)
    (rel : Poly.Rel (n-1) false u v)
    (hC : Delayed 1 C) (hx : Deep k x) (hy : Deep k y) (hf : Delayed (n+1) f)
    (kill : ∀ r, r < n+1 →
      Kills (π r) (dst C x (suffixMap (n+1) r y) r (suffixMap (n+1) r f))) :
    ∃ r, r < n+1 ∧ ∃ L R,
      Cut C x (suffixMap (n+1) r y) r (suffixMap (n+1) r f) (π r) (n+1) k L R ∧
      (∀ w, L.f (src C x y (n+1) f w) =
        dst C x (suffixMap (n+1) r y) r (suffixMap (n+1) r f) (R.f w)) ∧
      Apart T (n+1) ((run u).comp L.inv) ((run v).comp R.inv) := by
  obtain ⟨r,hr,h⟩ := Poly.cut_rel (triple j) hn rel (last_entry hu hv hk)
  have e := apart h
  rw [run_mul,Poly.rc,run_inv,run_mul,run_inv,run_r,run_l] at e
  obtain ⟨L,R,hcut⟩ := one_cut_high (y := suffixMap (n+1) r y)
    (b := suffixMap (n+1) r f) hC hx (hy.post (T.power _)) hr hk
    (fun z => map_cong (T.power _) (hf z)) (kill r hr)
  refine ⟨r,hr,L,R,hcut,?_,(hcut.precompose_iff (regularFree (Z d)) (regularFree (Z 1)) hk).mpr e⟩
  intro w
  rw [←common_source hr]
  exact hcut.intertwine _

