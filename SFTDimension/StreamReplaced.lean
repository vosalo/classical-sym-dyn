import SFTDimension.StreamEquiv
import SFTDimension.StreamBasis

/-!
Physical replacement and equality of integral word classes.
-/
namespace SFTDimension.Stream
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear Recut
open Lean.Grind AddCommMonoid AddCommGroup
open Idx
variable {d n k : Nat} {U V X Y : Auto (Board d)}

theorem eq_upper {u v : Hom T T} (h : Match (n+1) u v) :
    EqualAt n (E (M d) u) (E (M d) v) := by
  obtain ⟨w,hw,_⟩ := scalar_word (i := (a : Idx d)) (j := b) (n:=0)
    (by simp) v (fun z => ⟨v z,rfl⟩)
  have he : run w = E (M d) v := auto_ext hw
  obtain ⟨q,hq,hl⟩ := scalar_word (i := (a : Idx d)) (j := b) (n:=n+1)
    (by simp) (u.plus v.minus) (fun z => by
      rw [Hom.plus_fn,Hom.minus_fn,←sub_eq_add_neg]; exact h z)
  have hq' : run q = E (M d) (u.plus v.minus) := auto_ext hq
  refine ⟨w*q,w,?_,he,.join (.mul (.r w) (hl n (by omega))) (.exactEq (fun _ => rfl))⟩
  rw [run_mul,he,hq']
  apply auto_ext
  rintro ⟨c,i,z⟩
  rw [comp_apply,e_eval,e_eval,e_eval,Hom.plus_fn,Hom.minus_fn,add_assoc,add_assoc,
    neg_add_cancel,add_zero]

theorem eq_lower {u v : Hom T T} (h : Match (n+1) u v) :
    EqualAt n (H (M d) u) (H (M d) v) := by
  obtain ⟨w,hw,_⟩ := scalar_word (i := (b : Idx d)) (j := a) (n:=0)
    (by simp) v (fun z => ⟨v z,rfl⟩)
  have he : run w = H (M d) v := auto_ext hw
  obtain ⟨q,hq,hl⟩ := scalar_word (i := (b : Idx d)) (j := a) (n:=n+1)
    (by simp) (u.plus v.minus) (fun z => by
      rw [Hom.plus_fn,Hom.minus_fn,←sub_eq_add_neg]; exact h z)
  have hq' : run q = H (M d) (u.plus v.minus) := auto_ext hq
  refine ⟨w*q,w,?_,he,.join (.mul (.r w) (hl n (by omega))) (.exactEq (fun _ => rfl))⟩
  rw [run_mul,he,hq']
  apply auto_ext
  rintro ⟨c,i,z⟩
  rw [comp_apply,h_eval,h_eval,h_eval,Hom.plus_fn,Hom.minus_fn,add_assoc,add_assoc,
    neg_add_cancel,add_zero]

theorem replaced (h : Replaced (n+1) U V) : EqualAt n U V := by
  induction h with
  | e h => exact eq_upper h
  | h h => exact eq_lower h
  | @j u h =>
    obtain ⟨w,e,s⟩ := column u h
    exact ⟨w,1,e,rfl,s n (by omega)⟩
  | @k' u h =>
    obtain ⟨w,e,s⟩ := row u h
    exact ⟨w,1,e,rfl,s n (by omega)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | comp _ _ i j => exact i.mul j
  | inv _ ih => exact ih.inv


variable {C : Hom (M d) (M d)} {x : Hom T (M d)} {y : Hom (M d) T} {f : Hom T T}
    {W : Space} {π : Nat → Hom (Board d) W}

theorem update {r : Nat} {L R : Auto (Board d)} {u v : Word d} (j : Fin d)
    (cut : Cut C x y r f (π r) (n+1) k L R)
    (hk : n+1 ≤ k)
    (h : Poly.Rel n false u (v * Poly.rc (triple j) (n+1-r) r)) :
    EqualAt n ((run u).comp L.inv) ((run v).comp R.inv) := by
  have e : EqualAt n (run u) (run (v * Poly.rc (triple j) (n+1-r) r)) :=
    ⟨_,_,rfl,rfl,h⟩
  rw [run_mul,Poly.rc,run_inv,run_mul,run_inv,run_r,run_l] at e
  have left := e.self.mul (replaced (cut.cancelL.weaken hk)).inv
  have right := (show EqualAt n (run v) (run v) from ⟨v,v,rfl,rfl,.r v⟩).mul
    (replaced cut.reduceR).inv
  exact left.trans (e.trans right.symm)

def Ready (n k : Nat) (U V : Auto (Board d)) :=
  Delayed k U.f ∧ Delayed k V.f ∧ EqualAt n U V

theorem ready_zero {u v : Word d} (a : Delayed k (run u).f) (b : Delayed k (run v).f)
    (hk : 0 < k) : Ready 0 k (run u) (run v) :=
  ⟨a,b,u,v,rfl,rfl,initial a b hk⟩

theorem pre_delay {L : Auto (Board d)} (u : Delayed k U.f) (h : Delayed k L.f) :
    Delayed k (U.comp L.inv).f :=
  fun z => (u (L.g z)).trans (invDelay h z)

/-- The corrected pair is usable at the next layer without increasing
the rank or strengthening the delay on the self-loop terms. -/
theorem ready_step (j : Fin d) (hk : n+2 ≤ k)
    (pair : Ready n k U V)
    (hC : Delayed 1 C) (hx : Deep k x) (hy : Deep k y) (hf : Delayed (n+2) f)
    (kill : ∀ r, r < n+2 →
      Kills (π r) (dst C x (suffixMap (n+2) r y) r (suffixMap (n+2) r f))) :
    ∃ r, r < n+2 ∧ ∃ L R,
      Cut C x (suffixMap (n+2) r y) r (suffixMap (n+2) r f) (π r) (n+2) k L R ∧
      (∀ w, L.f (src C x y (n+2) f w) =
        dst C x (suffixMap (n+2) r y) r (suffixMap (n+2) r f) (R.f w)) ∧
      Ready (n+1) k (U.comp L.inv) (V.comp R.inv) := by
  obtain ⟨hu,hv,u,v,rfl,rfl,rel⟩ := pair
  obtain ⟨r,hr,h⟩ := Poly.cut_rel (n:=n+1) (triple j) (by omega) rel (last_entry hu hv hk)
  obtain ⟨L,R,hcut⟩ := one_cut_high (y := suffixMap (n+2) r y)
    (b := suffixMap (n+2) r f) hC hx (hy.post (T.power _)) hr hk
    (fun z => map_cong (T.power _) (hf z)) (kill r hr)
  refine ⟨r,hr,L,R,hcut,?_,pre_delay hu hcut.lateL,pre_delay hv hcut.lateR,
    update (π:=π) j hcut hk h⟩
  intro w
  rw [←common_source hr]
  exact hcut.intertwine _

end SFTDimension.Stream

