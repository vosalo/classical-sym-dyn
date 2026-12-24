import SFTDimension.TransportNormalized
import SFTDimension.JointSigned

/-!
Sign normalization is functorial on the actual ordered dimension
isomorphisms. Equality of their periodic characters would not imply
equality of these maps. Singular presentations are allowed.
-/
namespace SFTDimension.Signed.Transport
open Effective
variable {d e f : Nat} {A : ZMat d d} {B : ZMat e e} {C : ZMat f f}
  {X : Mat d d} {Y : Mat e e} {Z : Mat f f}

theorem Aligned.symm {u v : Transport A B} (h : u.Aligned v) : v.Aligned u := by
  obtain ⟨a,b,t,p⟩ := h
  exact ⟨b,a,t.symm,fun x => (p x).symm⟩

theorem Aligned.trans {u v w : Transport A B} (h : u.Aligned v) (g : v.Aligned w) :
    u.Aligned w := by
  obtain ⟨a,b,t,p⟩ := h
  obtain ⟨c,d,s,q⟩ := g
  refine ⟨a+c,d+b,by omega,fun x => ?_⟩
  rw [iter_add,iter_add,p,← q,← iter_add,← iter_add,Nat.add_comm b c]

theorem Aligned.compose {u v : Transport A B} {w z : Transport B C}
    (h : u.Aligned v) (g : w.Aligned z) :
    (u.comp w).Aligned (v.comp z) := by
  obtain ⟨a,b,t,p⟩ := h
  obtain ⟨c,d,s,q⟩ := g
  refine ⟨a+c,b+d,?_,fun x => ?_⟩
  · change a+c+(u.k+w.k) = b+d+(v.k+z.k)
    omega
  change C.iter (a+c) (w.R (u.R x)) = C.iter (b+d) (z.R (v.R x))
  rw [iter_add,iter_add,← w.se.power,← z.se.power,p,q]

theorem aligned_data (u v : Data X Y) :
    (ofData u).Aligned (ofData v) ↔ u.iso.act = v.iso.act := by
  have p : Represents u.iso.act u.P u.k := map_rep _ u.h.forward u.k
  have q : Represents v.iso.act v.P v.k := map_rep _ v.h.forward v.k
  constructor
  · rintro ⟨a,b,s,e⟩
    change a+u.k = b+v.k at s
    funext x
    obtain ⟨n,z,rfl⟩ := Dim.stage_surj x
    have hz := e z
    rw [ZMat.iter_integral,ZMat.iter_integral] at hz
    change Y.pow a (u.P z) = Y.pow b (v.P z) at hz
    rw [p.pad a,q.pad b,show u.k+a=v.k+b by omega]
    exact congrArg (Dim.stage Y _) hz
  intro act
  obtain ⟨m,hm⟩ := align (P:=u.P) (Q:=v.P) (B:=Y) (k:=u.k) (l:=v.k)
    (fun x => by
      have h := p 0 x
      rw [act] at h
      simpa only [Nat.zero_add] using h.symm.trans (q 0 x))
  refine ⟨m+u.k+v.k-u.k,m+u.k+v.k-v.k,?_,?_⟩
  · simp only [ofData]; omega
  rw [ZMat.iter_integral,ZMat.iter_integral]
  exact hm _ (by omega)

variable {u v : Transport (integral X) (integral Y)}
  {w : Transport (integral Y) (integral Z)}

theorem positive_of_data (s : Data X Y) : (ofData s).Positive := by
  refine ⟨0,0,?_,?_⟩
  · intro i j
    change 0 ≤ (integral s.P).entry i j
    simp
  · intro i j
    change 0 ≤ (integral s.Q).entry i j
    simp

theorem Aligned.norm (x : Primitive X) (y : Primitive Y) (h : u.Aligned v) :
    (u.normalize x y).val.Aligned (v.normalize x y).val := by
  have p := (u.normalize x y).property.1
  have q := (v.normalize x y).property.1
  rcases (u.normalize x y).property.2 with a|a <;>
      rcases (v.normalize x y).property.2 with b|b <;> rw [a,b] <;> rw [a] at p <;> rw [b] at q
  · exact h
  · exact (v.opposite_false x (v.positive_of_ahead x y (ahead_aligned h (pos_ahead p))) q).elim
  · exact (v.opposite_false x q (v.opposite.positive_of_ahead x y
      (ahead_aligned (aligned_opposite h) (pos_ahead p)))).elim
  · exact aligned_opposite h

theorem aligned_ordinary (x : Primitive X) (y : Primitive Y) :
    (u.normalize x y).val.Aligned (ofData (u.ordinary x y)) :=
  ((u.normalize x y).val.positiveData (u.normalize x y).property.1).property

theorem Aligned.ordinary_act (x : Primitive X) (y : Primitive Y) (h : u.Aligned v) :
    (u.ordinary x y).iso.act = (v.ordinary x y).iso.act :=
  (aligned_data _ _).mp
    ((aligned_ordinary x y).symm.trans ((h.norm x y).trans (aligned_ordinary x y)))

theorem ordinary_data (s : Data X Y) (x : Primitive X) (y : Primitive Y) :
    ((ofData s).ordinary x y).iso.act = s.iso.act := by
  have g : ((ofData s).normalize x y).val = ofData s :=
    ((ofData s).normalize x y).property.2.resolve_right (fun he =>
      (ofData s).opposite_false x (positive_of_data s)
        (he ▸ ((ofData s).normalize x y).property.1))
  have p := aligned_ordinary (u:=ofData s) x y
  rw [g] at p
  exact (aligned_data _ _).mp p.symm

theorem normalize_comp_eq (x : Primitive X) (y : Primitive Y) (z : Primitive Z) :
    ((u.comp w).normalize x z).val =
      (u.normalize x y).val.comp (w.normalize y z).val := by
  let v := (u.normalize x y).val.comp (w.normalize y z).val
  have pv : v.Positive :=
    positive_comp x z (u.normalize x y).property.1 (w.normalize y z).property.1
  change _ = v
  have uv : v = u.comp w ∨ v = (u.comp w).opposite := by
    unfold v
    rcases (u.normalize x y).property.2 with a|a <;>
      rcases (w.normalize y z).property.2 with b|b <;> rw [a,b]
    · exact Or.inl rfl
    · right; simp only [comp,opposite,mul_opp,opp_mul]
    · right; simp only [comp,opposite,mul_opp,opp_mul]
    · left; simp only [comp,opposite,mul_opp,opp_mul,opp_opp]
  have pg := ((u.comp w).normalize x z).property.1
  rcases ((u.comp w).normalize x z).property.2 with a|a <;> rw [a] at pg ⊢ <;>
      rcases uv with b|b <;> rw [b] at pv ⊢
  · exact ((u.comp w).opposite_false x pg pv).elim
  · exact ((u.comp w).opposite_false x pv pg).elim

theorem ordinary_comp (x : Primitive X) (y : Primitive Y) (z : Primitive Z) :
    ((u.comp w).ordinary x z).iso.act =
      ((u.ordinary x y).iso.thenIso (w.ordinary y z).iso).act := by
  rw [← JointSigned.comp_act,← aligned_data]
  have h := aligned_ordinary (u:=u.comp w) x z
  rw [normalize_comp_eq x y z] at h
  exact h.symm.trans ((aligned_ordinary x y).compose (aligned_ordinary y z))

/-- The arithmetic comparison needs only signed matrices for its units.
The map into ordered automorphisms is recovered here at the original clocks. -/
structure Coordinates (G : Type) [Mul G] [One G] (X : Mat d d) where
  repr : G → Transport (integral X) (integral X)
  unit : (repr 1).Aligned (ofData (JointSigned.ident X))
  mult : ∀ a b, (repr (a*b)).Aligned ((repr a).comp (repr b))
  full : ∀ s : Data X X, ∃ a, (repr a).Aligned (ofData s)

namespace Coordinates
variable {G : Type} [Mul G] [One G] (c : Coordinates G X)

def toParam (x : Primitive X) : DenseImage.Param G X where
  f g := ((c.repr g).ordinary x x).iso
  one := (c.unit.ordinary_act x x).trans
    ((ordinary_data _ x x).trans (JointSigned.id_act X))
  mul a b := ((c.mult a b).ordinary_act x x).trans (ordinary_comp x x x)
  onto U := by
    obtain ⟨s,hs⟩ := Data.covers U
    obtain ⟨a,p⟩ := c.full s
    exact ⟨a,(p.ordinary_act x x).trans ((ordinary_data s x x).trans hs)⟩

def letters (x : Primitive X) (l : List G) : List (Data X X) :=
  l.map fun g => (c.repr g).ordinary x x

theorem encodes (x : Primitive X) (l : List G) :
    DenseImage.Encodes (c.toParam x) (c.letters x l) l :=
  fun g h => ⟨(c.repr g).ordinary x x,List.mem_map.mpr ⟨g,h,rfl⟩,rfl⟩

end Coordinates
end SFTDimension.Signed.Transport

