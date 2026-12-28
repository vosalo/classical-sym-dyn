import SFTDimension.ForkFinal

/-! Simultaneous constraints on the two products of the same chain.
Extra paired invariant subspaces need not belong to a component flag. -/
namespace SFTDimension.Shear
open Signed Signed.Effective
variable {d e : Nat} {A : Mat d d} {B : Mat e e}
    {L M : List (ZMat d d × ZMat e e)} {u : Arrow A B}

theorem OK.concat : OK (L ++ M) u ↔ OK L u ∧ OK M u := by
  constructor
  · intro h
    exact ⟨⟨fun i j => h.1 i (List.mem_append.mpr (.inl j)),
             fun i j => h.2 i (List.mem_append.mpr (.inl j))⟩,
           ⟨fun i j => h.1 i (List.mem_append.mpr (.inr j)),
             fun i j => h.2 i (List.mem_append.mpr (.inr j))⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨fun i j => (List.mem_append.mp j).elim (a.1 i) (b.1 i),
           fun i j => (List.mem_append.mp j).elim (a.2 i) (b.2 i)⟩

def Panel.restrict (s : Panel A B) (h : GoodList (integral A) (integral B) L) : Panel A B where
  flags := s.flags ++ L
  good i j := (List.mem_append.mp j).elim (s.good i) (h i)
  K := s.K
  states := s.states
  key a g := s.key a (OK.concat.mp g).1
  test a g := s.test a (OK.concat.mp g).1
  mem a g := s.mem a (OK.concat.mp g).1
  respects a b f g := s.respects a b (OK.concat.mp f).1 (OK.concat.mp g).1
  same a b f g := s.same a b (OK.concat.mp f).1 (OK.concat.mp g).1
  pre a b u v f g i j k l := s.pre a b u v (OK.concat.mp f).1 (OK.concat.mp g).1
    (OK.concat.mp i).1 (OK.concat.mp j).1 (OK.concat.mp k).1 (OK.concat.mp l).1
  correct a g := s.correct a (OK.concat.mp g).1

private theorem after_power {J : ZMat d d} {K : ZMat e e} {R : ZMat d e}
    (h : (J.mul R).mul K = J.mul R) (g : Good (integral B) K) (n : Nat) :
    (J.mul (R.mul (integral (B.pow n)))).mul K = J.mul (R.mul (integral (B.pow n))) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let T := J.mul (R.mul (integral (B.pow n)))
    change (T.mul (integral B)).mul K = T.mul (integral B)
    have i : T.mul K = T := ih
    rw [←i]
    exact congrArg (fun M => T.mul M) g.2

theorem OK.actual_pair (z : OK L u) (h : GoodList (integral A) (integral B) L)
    (a : Attains A B u.R) :
    ∃ R S k, PairedProduct A B R S k ∧ Across L (integral R) ∧ Back L (integral S) := by
  obtain ⟨_,n,R,p,eq⟩ := a
  obtain ⟨S,m,q⟩ := PairedProduct.enrich p
  have b : ∀ x, u.S (B x) = A (u.S x) := u.se.backward
  have sr : ∀ x, u.S (u.R x) = A.pow (u.k+u.l) x := by
    intro x
    exact congrArg (fun M : ZMat d d => M x) (show u.R.mul u.S = integral (A.pow (u.k+u.l)) by
      rw [←ZMat.iter_integral]; exact ZMat.ext (funext u.se.rs))
  have g : u.S.mul (integral (A.pow m)) = integral (S.thenM (A.pow (u.k+u.l+n))) := by
    apply ZMat.ext; funext y
    change A.pow m (u.S y) = A.pow (u.k+u.l+n) (S y)
    rw [A.pow_add,←sr,←commute b n,eq,q.se.sr,commute b]
  refine ⟨_,_,_,q.padL (u.k+u.l+n),?_,?_⟩
  · have f : u.R.mul (integral (B.pow n)) = integral R := ZMat.ext (funext eq)
    rw [←f]
    exact fun i j => after_power (z.1 i j) (h i j).2 n
  · rw [←g]
    exact fun i j => after_power (z.2 i j) (h i j).1 m

def constrained (A : Mat d d) (B : Mat e e) (L : List (ZMat d d × ZMat e e))
    (h : GoodList (integral A) (integral B) L) : Bool :=
  (menus d A B).any fun s => (s.restrict h).run

theorem constrained_paired (x : Wait A) (y : Wait B) (h : GoodList (integral A) (integral B) L) :
    constrained A B L h = true ↔
    ∃ R S k, PairedProduct A B R S k ∧ Across L (integral R) ∧ Back L (integral S) := by
  rw [constrained,List.any_eq_true]
  constructor
  · rintro ⟨s,_,t⟩
    obtain ⟨u,z,a⟩ := (s.restrict h).run_iff.mp t
    exact (OK.concat.mp z).2.actual_pair h (((s.restrict h).correct _ z).mp a)
  · rintro ⟨R,S,k,p,f,b⟩
    let t : Data A B := ⟨R,S,0,k,by simpa using p.se⟩
    obtain ⟨s,m,c⟩ := menus_cover x y d (Nat.le_refl _) t
    refine ⟨s,m,(s.restrict h).run_iff.mpr ⟨Transport.ofData t,OK.concat.mpr ⟨c,f,b⟩,?_⟩⟩
    exact ((s.restrict h).correct _ _).mpr (Attains.of_product p.forget)

theorem constrained_iff (x : Wait A) (y : Wait B) (h : GoodList (integral A) (integral B) L) :
    constrained A B L h = true ↔
    ∃ R S k, SE A B R S k ∧ Product A B R ∧ Across L (integral R) ∧ Back L (integral S) := by
  constructor
  · intro z
    obtain ⟨R,S,k,p,f,b⟩ := (constrained_paired x y h).mp z
    exact ⟨R,S,k,p.se,p.forget,f,b⟩
  · rintro ⟨R,S,k,p,g,f,b⟩
    let t : Data A B := ⟨R,S,0,k,by simpa using p⟩
    have a : OK L (Transport.ofData t) := ⟨f,b⟩
    exact (constrained_paired x y h).mpr (a.actual_pair h (Attains.of_product g))

#print axioms constrained
#print axioms constrained_paired
#print axioms constrained_iff
end SFTDimension.Shear
