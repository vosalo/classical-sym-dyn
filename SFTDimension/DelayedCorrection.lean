import SFTDimension.DelayedPair

/-!
# Exact corrections for a pair of different presentations

With one doubled presentation and one scalar, the same-class hypothesis
gives products of delayed ordinary rectangles on both sides. A higher
precision choice of a small-block representative is needed only for the
difference. The product is checked on generators and relations, including
the trivial action of the added block. No prefix norm bound is asserted.
-/
namespace SFTDimension.Precision
open Whitehead Interpolate PresentationModel Lean.Grind AddCommMonoid AddCommGroup
variable {T V W X : Space} {m k h : Nat} {A B C D : Auto V}

theorem Normal.delay (a : Normal T m A) : Delayed m A.f := by
  induction a with
  | one => exact fun x => .refl _ _
  | root u v _ eq =>
    intro x
    refine ⟨u (v x),?_⟩
    rw [eq,u.power,add_comm,add_sub_cancel]
  | @mul a b _ _ i j => exact fun x => (i (b.f x)).trans (j x)

theorem Normal.triv (a : Normal T m A) : Apart T m A (ident _) := a
theorem Apart.inv (p : Apart T k A B) : Apart T k A.inv B.inv := by
  have e := (Apart.refl A.inv).mul (p.symm.mul (.refl B.inv))
  rw [show B.comp B.inv = ident _ from auto_ext B.right,undo'] at e
  exact e

theorem Apart.residual (e : Apart T m A B) (c : Normal T m C) (d : Normal T m D) :
    Apart T m (A.comp C.inv) (B.comp D.inv) :=
  e.mul (c.triv.trans d.triv.symm).inv

theorem delayed_residual (e : ∀ z, Cong h (A.f z) (C.f z)) : Delayed h (A.comp C.inv).f := by
  intro z
  have h₁ := e (C.g z)
  rw [C.right] at h₁
  exact h₁

/-- Block order (copy, live, scalar). -/
abbrev Doubled (T V : Space) := direct (direct V V) T

def inflate (T : Space) (F : Hom V V) : Hom (Doubled T V) (Doubled T V) :=
  join ((block V F).comp (first (direct V V) T)) (second (direct V V) T)

def read (T : Space) (p : Hom V W) : Hom (Doubled T V) W :=
  p.comp ((second V V).comp (first (direct V V) T))

def expanded (T : Space) (P : Presentation V W) : Presentation (Doubled T V) W where
  F := inflate T P.F
  π := read T P.π
  inj := by
    intro x y he
    have a := congrArg (fun z => z.1.1) he
    have b := congrArg (fun z => z.1.2) he
    have c := congrArg Prod.snd he
    exact Prod.ext (Prod.ext a (P.inj b)) c
  onto := by
    intro w
    obtain ⟨x,hx⟩ := P.onto w
    exact ⟨((0,x),0),hx⟩
  exactAt x := by
    change P.π x.1.2 = 0 ↔ _
    rw [P.exactAt]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨((x.1.1,a),x.2),Prod.ext (Prod.ext rfl ha) rfl⟩
    · rintro ⟨z,hz⟩
      exact ⟨z.1.2,congrArg (fun a => a.1.2) hz⟩
  normalized z := cong_direct (cong_direct (.refl _ _) (P.normalized z.1.2)) (.refl _ _)

def route (T : Space) (A B : Auto V) := pad T (pair A B)
def live (T : Space) (A : Auto V) := route T (ident _) A

def Handoff (T : Space) (l : Nat) (A : Auto (Doubled T V)) : Prop :=
  ∃ n, Shear.Word (fun D => D = projection (direct V V) T ∨
    D = Shear.opp (projection (direct V V) T)) (Shear.Slots.nil _ T) l n A.f

theorem correct_pair (reg : Regular V) (s : Split T V)
    (close : ∀ z, Cong k (A.f z) (C.f z)) (hk : 2*m+2 ≤ k)
    (e : Apart T k A B) (c : Normal T k C) (d : Normal T k D) :
    let P := A.comp C.inv
    let Q := B.comp D.inv
    Handoff T (m+1) (route T P.inv P) ∧ Handoff T (m+1) (route T P.inv Q) := by
  obtain ⟨g,f⟩ := balanced reg s (delayed_residual close) (e.residual c d)
  exact ⟨g.word hk,f.word hk⟩

/-- The approximations C,D need not intertwine the original presentations. -/
theorem finish_pair (reg : Regular V) (s : Split T V) (P Q : Presentation V W)
    (link : ∀ z, A.f (P.F z) = Q.F (B.f z))
    (act : ∀ z, Q.π (A.f z) = P.π z)
    (close : ∀ z, Cong k (A.f z) (C.f z)) (hk : 2*m+2 ≤ k)
    (e : Apart T k A B) (c : Normal T k C) (d : Normal T k D) :
    ∃ L R : Auto (Doubled T V), Handoff T (m+1) L ∧ Handoff T (m+1) R ∧
      (∀ z, L.f ((live T C).f ((expanded T P).F z)) =
         (expanded T Q).F (R.f ((live T D).f z))) ∧
      (∀ z, (expanded T Q).π (L.f ((live T C).f z)) = (expanded T P).π z) := by
  let G := A.comp C.inv
  let J := B.comp D.inv
  obtain ⟨p,q⟩ := correct_pair reg s close hk e c d
  refine ⟨route T G.inv G,route T G.inv J,p,q,?_,?_⟩
  · intro z
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change A.f (C.g (C.f (P.F z.1.2))) = Q.F (B.f (D.g (D.f z.1.2)))
    rw [C.left,D.left,link]
  · intro z
    change Q.π (A.f (C.g (C.f z.1.2))) = _
    rw [C.left,act]
    rfl

/-- Precision interpolation and arbitrary delayed polynomial approximations,
with exact recovery of the action on the cokernel. -/
theorem delayed_lift {n : Nat} (E : Basis T 1) (B : Basis V n) (P Q : Presentation V W)
    (hk : 2*m+2 ≤ k) (kh : k ≤ h) (A D : Auto V)
    (old : ∀ z, A.f (P.F z) = Q.F (D.f z))
    (act : ∀ z, Q.π (A.f z) = P.π z)
    (back : Elementary T A.g)
    (same : Same k (padded T A) (padded T D))
    {C R₀ : Hom V V} (e : Elementary T C)
    (late : Delayed k C)
    (agree : ∀ z, Cong k (C z) (A.f z))
    (jet : ∀ z, Cong h (C (P.F z)) (Q.F (R₀ z))) :
    let P' := (P.prepend T).prepend T
    let Q' := (Q.prepend T).prepend T
    ∃ L R : Action T V,
      (∀ z, L.f (P'.F z) = Q'.F (R.f z)) ∧ (∀ z, Q'.π (L.f z) = P'.π z) ∧
      (∀ z, Cong h (L.f z) (block T (block T C) z)) ∧
      (∀ z, Cong h (R.f z) (block T (block T R₀) z)) ∧
      ∀ C' D' : Action T V, Normal T k C' → Normal T k D' →
      let S := L.comp C'.inv
      let J := R.comp D'.inv
      Handoff T (m+1) (route T S.inv S) ∧ Handoff T (m+1) (route T S.inv J) := by
  intro P' Q'
  obtain ⟨L,R,l,a,f,g,p⟩ := raisePrecision E B P Q (by omega) kh A D old act back same e agree jet
  have reg := (regularBasis E).directSum ((regularBasis E).directSum (regularBasis B))
  have s : Split T (Board T V) := Split.more (Split.more (split_identity B E))
  have hL : Delayed k (inside L).f :=
    fun z => cong_direct (Cong.refl k z.1)
      ((drop (f z.2) kh).trans (cong_direct (Cong.refl k z.2.1) (late z.2.2)))
  refine ⟨inside L,inside R,fun z => Prod.ext rfl (l z.2),fun z => a z.2,
    fun z => cong_direct (.refl _ _) (f z.2),fun z => cong_direct (.refl _ _) (g z.2),?_⟩
  intro C' D' c d
  exact correct_pair (A:=inside L) (B:=inside R) reg s
    (fun z => (hL z).trans (c.delay z).symm) hk
    (p.normal (regularBasis E) (regularBasis B)) c d

end SFTDimension.Precision
