import SFTDimension.ForkSupply
import SFTDimension.ForkPrune

/-! All ordered isomorphisms from systems with full component supply
are realized. The other presentation and transient vertices are unrestricted. -/
namespace SFTDimension.Shear
open Signed Signed.Effective Components BridgeTransport LoopTransfer
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem FullBlocks.of_strong (x : ∀ C : Component A, Primitive C.matrix)
    (h : ∀ C : Component A, Supplied C.matrix) (k : Strong A B) : FullBlocks B := by
  obtain ⟨m⟩ := conjugate_matching (AllSFT.conjugate_iff.mpr k)
  intro n P a p r Q q v
  obtain ⟨U,z,rfl⟩ := a.component p
  have eq : Strong (m.g U).matrix U.matrix := by
    have eq := AllSFT.block_iff.mp (Nonempty.intro (m.localIso (m.g U)))
    rwa [m.right] at eq
  obtain ⟨R,t⟩ := (eq.trans (backProd z U.matrix).strong.symm).product
  obtain ⟨S,j,u⟩ := BridgeProducts.shift_equivalence t
  let w : Data (m.g U).matrix Q := ⟨_,_,j,v.k+v.l,compose_se u v.h⟩
  exact Attains.cancel_left t v.h.forward (supplied (x _) q (h _) w)

theorem fork_all_supplied (x : ∀ C : Component A, Primitive C.matrix)
    (h : ∀ C : Component A, Supplied C.matrix) (v : Data A B) : Attains A B (integral v.P) := by
  let a := prune A
  let b := prune B
  have y := (recurrent_wait_iff A).mpr x
  have p : Wait a.M := a.cofinite.mpr y
  have q : Wait b.M := b.cofinite.mpr (wait_se v.h y)
  let t : Data a.M b.M :=
    ⟨_,_,a.lag+(v.k+v.l),b.lag,compose_se (compose_se a.pair.se.flip v.h) b.pair.se⟩
  exact (rebase (reverse_product a.pair) b.pair.forget v.h.forward).mp
    (FullBlocks.attains p q (FullBlocks.of_strong x h a.chain) t)

theorem fork_all_every_map (x : ∀ C : Component A, Primitive C.matrix)
    (h : ∀ C : Component A, Supplied C.matrix) (u : Iso A B) :
    ∃ F : BlockIso A B, canonical F = u.act := by
  obtain ⟨R,S,k,l,a,z⟩ := present u
  rw [z,realizes_iff_path]
  exact (attain_path (map_rep R a.forward k) a.forward).mp (fork_all_supplied x h ⟨R,S,k,l,a⟩)

theorem fork_all_ordinary_iff (x : ∀ C : Component A, Primitive C.matrix)
    (h : ∀ C : Component A, Supplied C.matrix) :
    (∃ R S n, SE A B R S n) ↔ Strong A B := by
  constructor
  · rintro ⟨R,S,n,a⟩
    obtain ⟨_,_,u,_⟩ := (fork_all_supplied x h ⟨R,S,n,0,a⟩).2
    exact u.strong
  · intro u
    obtain ⟨R,p⟩ := u.product
    obtain ⟨S,n,k⟩ := BridgeProducts.shift_equivalence p
    exact ⟨R,S,n,k⟩

#print axioms fork_all_supplied
#print axioms fork_all_every_map
#print axioms fork_all_ordinary_iff
end SFTDimension.Shear
