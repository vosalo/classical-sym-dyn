import SFTDimension.ShearRaw
import SFTDimension.ExactRange

/-! No cross-component obstruction to a prescribed ordered isomorphism
when every source component is a singleton or has all periods from two on. -/
namespace SFTDimension.Shear
open Bridge Signed Signed.Effective FlagTriangle PreparedActualExistence
open PeriodicAction PlaqueAction
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def Supplied (A : Mat d d) := TwoVertex.FullSupply A ∨ MissingPeriod.hasCutoff A = false

theorem supplied (p : Primitive A) (q : Primitive B) (h : Supplied A) (v : Data A B) :
    Attains A B (integral v.P) := by
  apply (attain_path (V:=v.iso.act) (map_rep v.P v.h.forward v.k) v.h.forward).mpr
  rcases h with f|na
  · exact (realizes_iff_path _).mp (ExactRange.every_map p q f v.iso)
  have nb : MissingPeriod.hasCutoff B=false := (cutoff_equal v.iso p q).symm.trans na
  have hd := cutoff_false_dim p na
  have he := cutoff_false_dim q nb
  subst d
  subst e
  have a := cutoff_false_full p na
  have b := cutoff_false_full q nb
  subst A
  subst B
  exact FullRange.surjective (by decide : 0<1) v.iso

namespace Stack
def Supply : {d : Nat} → Stack d → Prop
  | _,.base P => Supplied (matrix P)
  | _,.add P _ H => Supplied (matrix P) ∧ H.Supply

variable {s : Stack d} {t : Stack e}
theorem every_product (p : s.Valid) (q : t.Valid) (f : s.Supply)
    (v : Data s.mat t.mat) : Attains s.mat t.mat (integral v.P) := by
  induction s generalizing e with
  | base P =>
    cases t with
    | base Q => exact supplied p q f v
    | add Q Y G =>
      rw [Valid] at q
      exact (impossible q.1 (recurs q.2.2) (size q.2.2) p ⟨v.Q,v.P,v.k,v.l,v.h.flip⟩).elim
  | add P X H ih =>
    rw [Valid] at p
    rw [Supply] at f
    cases t with
    | base Q => exact (impossible p.1 (recurs p.2.2) (size p.2.2) q v).elim
    | add Q Y G =>
      rw [Valid] at q
      obtain ⟨D,T,E,F,V,J,c,z⟩ := rooted_auto p.1 q.1 p.2.1 q.2.1
        (recurs q.2.2) (recurs p.2.2) v.h
      have a : Preserves (Transport.ofData v) :=
        ⟨by change Tri (integral v.P); rw [c]; exact tri_upper _ _ _,
         by change Tri (integral v.Q); rw [z]; exact tri_upper _ _ _⟩
      apply (rich_iff p.1 q.1 (rich q.2.2) p.2.1 q.2.1 (recurs q.2.2)
        (recurs p.2.2) (L:=integral v.P) a.1 v.h.forward).mpr
      rw [c,src_upper,dst_upper]
      have m := a.source.se
      have n := a.sink.se
      change IntegralSE (integral (matrix P)) (integral (matrix Q))
        (src (integral v.P)) (src (integral v.Q)) (v.k+v.l) at m
      change IntegralSE (integral H.mat) (integral G.mat)
        (dst (integral v.P)) (dst (integral v.Q)) (v.k+v.l) at n
      rw [c,z,src_upper,src_upper] at m
      rw [c,z,dst_upper,dst_upper] at n
      exact ⟨supplied p.1 q.1 f.1 ⟨D,F,v.k,v.l,integral_iff.mp m⟩,
        ih p.2.2 q.2.2 f.2 ⟨E,J,v.k,v.l,integral_iff.mp n⟩⟩

theorem every_map (p : s.Valid) (q : t.Valid) (f : s.Supply) (u : Iso s.mat t.mat) :
    ∃ F : BlockIso s.mat t.mat, canonical F = u.act := by
  obtain ⟨R,S,k,l,a,z⟩ := present u
  rw [z,realizes_iff_path]
  exact (attain_path (map_rep R a.forward k) a.forward).mp (every_product p q f ⟨R,S,k,l,a⟩)

theorem ordinary_iff (p : s.Valid) (q : t.Valid) (f : s.Supply) :
    (∃ R S n, SE s.mat t.mat R S n) ↔ RawMatrixDecision.SSE s.array t.array := by
  rw [RawMatrixDecision.sse_iff,s.read,t.read]
  constructor
  · rintro ⟨R,S,n,a⟩
    obtain ⟨_,_,w,_⟩ := (every_product p q f ⟨R,S,n,0,a⟩).2
    exact w.strong
  · intro u
    obtain ⟨R,w⟩ := u.product
    obtain ⟨S,n,h⟩ := BridgeProducts.shift_equivalence w
    exact ⟨R,S,n,h⟩

#print axioms every_map
#print axioms ordinary_iff
end Stack
end SFTDimension.Shear
